//! Which nullness findings count as strong.

use fracture::contract::*;
use fracture::scan::ScanResult;
use std::path::Path;
use std::process::Command;

fn scan(name: &str, source: &str) -> Vec<Finding> {
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("nullness")
        .join(name);
    std::fs::create_dir_all(&work).unwrap();
    std::fs::write(work.join("a.c"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json", "--family", "nullness", "a.c"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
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
    let only_the_pointer =
        "int port(char *s) { if (!s) return 0; return atoi(strrchr(s, ':') + 1); }";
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
    let lookup =
        "int value(const char *name) { if (strlen(name) > 7) return 0; return find(name)->value; }";
    check("lookup", lookup, true);
}

#[test]
fn a_macro_that_repeats_its_argument_gives_one_finding() {
    let put = "#define PUT(p, v) do { (p)[0] = (v) >> 8; (p)[1] = (v); } while (0)\n\
               void put(struct buf *b, int v) { PUT(buf_ptr(b), v); }";
    check("macro", put, true);
}

#[test]
fn a_null_for_a_size_of_nothing_is_not_an_ordinary_one() {
    let get = |test: &str| {
        format!(
            "void *(*real)(int); void *get(int n) {{ if ({test}) return NULL; return real(n); }}
             void fill(int n) {{ char *p = get(n + 1); p[0] = 'x'; }}"
        )
    };
    check("no_size", &get("n <= 0"), false);
    check("too_much", &get("n > 4096"), true);
    check("not_the_size", &get("rand() == 0"), true);
}

#[test]
fn checking_the_last_of_several_requests_counts() {
    let pool = "struct pool { int left; int bad; char *mem; };
        char *take(struct pool *p) { if (p->left == 0) { p->bad = 1; return NULL; } p->left--; return p->mem++; }";
    let both = |test: &str, second: &str| {
        format!("{pool} int use(struct pool *p, struct pool *q) {{ char *a = take(p); char *b = take({second}); if (!{test}) return 0; return *a + *b; }}")
    };
    check("last_checked", &both("b", "p"), false);
    check("other_pool", &both("b", "q"), true);
    let late = format!("{pool} int use(struct pool *p) {{ char *a = take(p); int n = *a; char *b = take(p); if (!b) return 0; return n + *b; }}");
    check("checked_too_late", &late, true);
}

#[test]
fn an_index_just_tested_is_not_strong() {
    let get = "static struct entry all[9]; struct entry *get(struct buf *b, int i) {
        if (i < 0 || i >= (int)b->len) return NULL; return &all[i]; }";
    let tested = format!("{get} int value(struct buf *b, int i) {{ if (i == -1) return 0; return get(b, i)->value; }}");
    check("index_tested", &tested, false);
    let untested = format!("{get} int value(struct buf *b, int i, int j) {{ if (j == -1) return 0; return get(b, i)->value; }}");
    check("index_untested", &untested, true);
}

#[test]
fn a_search_in_a_copy_counts_as_repeated() {
    let source = include_str!("fixtures/nullness/copied_string.c");
    let known = "the data it points into was tested before";
    let findings = scan("copied_string", source);
    let has = |line: &str| {
        let at = source.lines().position(|l| l.contains(line)).unwrap() as u32;
        // The search is a few lines into the function.
        let near = |f: &&Finding| (at..at + 9).contains(&f.path.last().unwrap().loc.line);
        let f = findings.iter().find(near).expect(line);
        f.factors.iter().any(|x| x.name == known)
    };
    assert!(has("int split_checked"));
    assert!(!has("int split_unchecked"));
    assert!(!has("int split_other"));
}

#[test]
fn a_pointer_that_also_leads_to_one_accepting_null_is_not_strong() {
    let found = scan("coders", include_str!("fixtures/nullness/coders.c"));
    let strong = |holder: &str| {
        let title = format!("`{holder}` passes NULL");
        let mut of = found
            .iter()
            .filter(|f| f.title.starts_with(&title))
            .peekable();
        assert!(of.peek().is_some(), "{holder}");
        of.any(|f| f.classification == Classification::StrongCandidate)
    };
    assert!(!strong("finish"));
    assert!(strong("flush"));
}

#[test]
fn a_guard_that_holds_before_anything_is_set_is_strong() {
    let found = scan(
        "started_null",
        include_str!("fixtures/nullness/started_null.c"),
    );
    let strong = |holder: &str| {
        let title = format!("`{holder}` uses `iov`");
        let f = found.iter().find(|f| f.title.starts_with(&title));
        f.expect(holder).classification == Classification::StrongCandidate
    };
    assert!(strong("join"));
    assert!(!strong("join_memory"));
    assert!(!strong("length_of"));
}

#[test]
fn a_check_nearly_nobody_makes_is_not_strong() {
    let found = scan("habits", include_str!("fixtures/nullness/habits.c"));
    assert_eq!(found.len(), 15, "{found:#?}");
    for f in found {
        let strong = f.classification == Classification::StrongCandidate;
        let habit = f.factors.iter().any(|x| x.name.contains("do the same"));
        assert_eq!(habit, f.violator.contains("trusts"), "{f:#?}");
        assert!(!habit || !strong, "{f:#?}");
        assert!(!f.violator.contains("forgets") || strong, "{f:#?}");
    }
}

/// The findings of a fixture, each under the function it is blamed on.
fn of_fixture(name: &str) -> std::collections::BTreeMap<String, Finding> {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/nullness");
    let source = std::fs::read_to_string(file.join(name)).unwrap();
    let all = scan(name, &source).into_iter();
    all.map(|f| (f.violator.rsplit("::").next().unwrap().to_string(), f))
        .collect()
}

#[test]
fn what_needs_an_allocation_to_fail_ranks_below_what_needs_only_input() {
    let found = of_fixture("needs_failure.c");
    let (add, resize) = (&found["add"], &found["resize"]);
    assert!(add.confidence < resize.confidence, "{:?}", add.factors);
    assert_eq!(add.classification, Classification::StrongCandidate);
}
