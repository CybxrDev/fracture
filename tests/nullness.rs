//! Which nullness findings count as strong.

use fracture::contract::*;
use fracture::scan::ScanResult;
use std::path::Path;
use std::process::Command;

fn scan(name: &str, source: &str) -> Vec<Finding> {
    let work = Path::new(env!("CARGO_TARGET_TMPDIR")).join("nullness").join(name);
    std::fs::create_dir_all(&work).unwrap();
    std::fs::write(work.join("a.c"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json", "--family", "nullness", "a.c"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let r: ScanResult = serde_json::from_slice(&out.stdout).unwrap();
    r.findings
}

const PRELUDE: &str = "
    #include <stdlib.h>
    #include <string.h>
    struct buf { char *data; size_t len; int frozen; };
    struct entry { struct entry *next; char name[8]; int value; };
    static struct entry *table;
    char *buf_ptr(struct buf *b) { if (b->frozen) return NULL; return b->data + 1; }
    size_t buf_len(struct buf *b) { return b->len; }
    struct entry *find(const char *name) {
        struct entry *e;
        for (e = table; e; e = e->next) if (strcmp(e->name, name) == 0) return e;
        return NULL;
    }
";

#[track_caller]
fn check(name: &str, body: &str, strong: bool) {
    let found = scan(name, &format!("{PRELUDE}{body}"));
    assert_eq!(found.len(), 1, "{found:#?}");
    let is = found[0].classification == Classification::StrongCandidate;
    assert_eq!(is, strong, "{:#?}", found[0].factors);
}

#[test]
fn a_search_in_a_string_just_tested_is_not_strong() {
    let tested = "int port(char *s) { if (strncmp(s, \"tcp:\", 4) != 0) return 0; return atoi(strrchr(s, ':') + 1); }";
    check("search_tested", tested, false);
    let untested = "int port(char *s) { return atoi(strrchr(s, ':') + 1); }";
    check("search_untested", untested, true);
    let only_the_pointer = "int port(char *s) { if (!s) return 0; return atoi(strrchr(s, ':') + 1); }";
    check("search_pointer", only_the_pointer, true);
    let one_way = "int port(char *s, int v) { if (v && *s == 'x') v++; return v + atoi(strrchr(s, ':') + 1); }";
    check("search_one_way", one_way, true);
}

#[test]
fn a_pointer_into_an_object_just_tested_is_not_strong() {
    let tested = "int first(struct buf *b) { if (buf_len(b) < 2) return 0; return buf_ptr(b)[0]; }";
    check("buffer_tested", tested, false);
    let another = "int first(struct buf *b, struct buf *c) { if (buf_len(c) < 2) return 0; return buf_ptr(b)[0]; }";
    check("buffer_another", another, true);
}

#[test]
fn testing_a_key_says_nothing_about_the_table() {
    let lookup = "int value(const char *name) { if (strlen(name) > 7) return 0; return find(name)->value; }";
    check("lookup", lookup, true);
}

#[test]
fn a_macro_that_repeats_its_argument_gives_one_finding() {
    let put = "#define PUT(p, v) do { (p)[0] = (v) >> 8; (p)[1] = (v); } while (0)\n\
               void put(struct buf *b, int v) { PUT(buf_ptr(b), v); }";
    check("macro", put, true);
}
