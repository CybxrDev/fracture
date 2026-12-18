#!/usr/bin/env python3
"""Summarise one scan result.  show.py RESULT.json FAMILY [WORD...]

Lists the family's best findings with overall and family rank, and marks with * those
whose title, reason, holder or violator mentions one of the words (at most 10).
"""
import collections, json, sys

result, family, words = json.load(open(sys.argv[1])), sys.argv[2], sys.argv[3:]
findings = sorted(result["findings"], key=lambda f: -f["confidence"])
assumptions = {a["id"]: a for a in result["assumptions"]}
counts = collections.Counter(f"{f['family']}/{f['classification']}" for f in findings)
print(len(result["units"]), "files", result["functions"], "functions", len(findings), "findings")
print(" ", ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
rank = hits = 0
for i, f in enumerate(findings, 1):
    if f["family"] != family:
        continue
    rank += 1
    a = assumptions[f["assumption"]]
    text = " ".join([f["title"], f["why"], a["holder"], f["violator"]])
    hit = any(w in text for w in words)
    hits += hit
    if (hit and hits <= 10) or rank <= 8:
        holder = a["holder"].split("/")[-1]
        print("*" if hit else " ", f"#{i} fam#{rank} {f['confidence']:.2f} {f['title'][:170]} | {holder} {a['loc']['line']}")
if words:
    print(f"  {hits} findings mention {' or '.join(words)}")
