"""What bench/run, bench/compare and bench/standing share: the sets, and when a finding is about a known flaw."""
import pathlib, tomllib

BENCH = pathlib.Path(__file__).resolve().parent
# Name of the set, and of the directory under bench/work that holds its scans.
SETS = {"targets": "results", "heldout": "results-heldout", "heldout2": "results-heldout2",
        "heldout3": "results-heldout3", "heldout4": "results-heldout4"}


def targets(name):
    return tomllib.loads((BENCH / f"{name}.toml").read_text())["target"]


def short(function):
    return (function or "").split("::")[-1]


def matches(result, target, need="both"):
    """Findings for the target's flaw as (rank, finding), best first. `need`: "both", "holder" or "provider"."""
    holders = {h["function"] for h in target["expected"].get("holder", [])}
    providers = {p["function"] for p in target["expected"].get("provider", [])}
    assumptions = {a["id"]: a for a in result["assumptions"]}
    guarantees = {g["id"]: g for g in result["guarantees"]}
    ranked = sorted(result["findings"], key=lambda f: -f["confidence"])
    for rank, f in enumerate(ranked, 1):
        if f["family"] != target["family"]:
            continue
        on_path = {short(step["func"]) for step in f["path"]}
        held_by = {short(assumptions[f["assumption"]]["holder"])} | on_path
        provided_by = {short(f["violator"])} | on_path | {short(guarantees[g]["provider"]) for g in f["guarantees"]}
        held, provided = bool(held_by & holders), bool(provided_by & providers)
        if {"both": held and (provided or not providers), "holder": held, "provider": provided}[need]:
            yield rank, f
