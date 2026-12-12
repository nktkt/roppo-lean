#!/usr/bin/env python3
"""Per-law extraction counts. A recognized mode is not a proof of legal meaning.

All clause counts refer to R records, including supplements and appendices.
opaque_items is the subset of opaque R records attached to an item L line.
model_files counts distinct source documents with a hand-written partial model.
"""
import argparse
from collections import Counter
import json

from check_corpus import archive_rows
from lookup import table
from snapshot import PIN, ROOT, require, tsv

DATA = ROOT / "data"
HEADER = ("law_id title text_files main_files recognized opaque opaque_items "
          "table_lines model_files")
FIELDS = HEADER.split()[2:]


def coverage():
    laws = {r["law_id"]: r for r in table("laws")}
    unmatched = {r["path"] for r in table("rules")}
    counts = {key: Counter() for key in laws}
    modes, kinds, roles = Counter(), Counter(), Counter()
    previous = None
    role = ""
    for row in archive_rows(DATA):
        if row.startswith("D\t"):
            _, key, file, _, kind = row[:-1].split("\t")
            require(key in laws and (previous is None or previous < (key, file)),
                    f"unknown law, duplicate or out-of-order file {key}/{file}")
            previous = (key, file)
            role = ""
            current = counts[key]
            current["text_files"] += 1
            kinds[kind] += 1
            if kind in {"article", "main"}:
                current["main_files"] += 1
            path = laws[key]["path"] + "/" + file
            if path in unmatched:
                unmatched.remove(path)
                current["model_files"] += 1
        elif row.startswith("L\t") and previous is not None:
            role = row.split("\t", 2)[1]
            roles[role] += 1
            if role == "table":
                current["table_lines"] += 1
        elif row.startswith("R\t") and role:
            mode = row.split("\t", 2)[1]
            modes[mode] += 1
            if mode == "opaque":
                current["opaque"] += 1
                if role == "item":
                    current["opaque_items"] += 1
            else:
                current["recognized"] += 1
        else:
            raise ValueError("unknown or orphan D/L/R record")
    require(not unmatched, f"missing model documents: {sorted(unmatched)}")
    report = json.loads((DATA / "corpus.json").read_text(encoding="utf-8"))
    require(report["commit"] == PIN, "snapshot mismatch")
    for actual, field, total in [(kinds, "documents", "total_documents"),
                                 (roles, "lines", "total_lines"),
                                 (modes, "modes", "total_clauses")]:
        require(dict(actual) == report[field] and actual.total() == report[total],
                f"corpus.json mismatch for {field}")
    rows, totals = [], Counter()
    for key, law in sorted(laws.items()):
        n = counts[key]
        require(n["text_files"] == int(law["text_files"]) > 0, f"{key}: file count mismatch")
        require(n["main_files"] == int(law["articles"]) + int(law["main"]),
                f"{key}: main file count mismatch")
        rows.append([key, law["title"], *(n[field] for field in FIELDS)])
        totals.update(n)
    require(totals["recognized"] + totals["opaque"] == modes.total()
            and totals["opaque"] == modes["opaque"] and totals["table_lines"] == roles["table"],
            "per-law aggregation mismatch")
    print(f"{len(rows)} laws, {sum(c['model_files'] > 0 for c in counts.values())} with models")
    print(" ".join(f"{field}={totals[field]}" for field in FIELDS))
    return tsv(HEADER, rows).encode("utf-8")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true", help="check without modifying coverage.tsv")
    dest = DATA / "coverage.tsv"
    args = p.parse_args()
    content = coverage()
    if args.check:
        require(dest.read_bytes() == content, "data/coverage.tsv differs from rebuilt counts")
    else:
        dest.write_bytes(content)


if __name__ == "__main__":
    main()
