#!/usr/bin/env python3
"""Pinned, checkout-free import. Only the repository's Git objects are read."""
import argparse
import collections
import csv
import datetime as dt
import io
import json
from pathlib import Path
import re
import subprocess
import tempfile

import quantities

ROOT = Path(__file__).resolve().parents[1]
PIN = "b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d"
UPSTREAM = "https://github.com/lexifina/japan-law.git"
AS_OF = "2026-12-10"
DAY = int(AS_OF.replace("-", ""))
ERAS = {
    # Gregorian dates only. Earlier Japanese lunar dates are out of scope.
    "明治": ("meiji", 1867, 18730101, 19120729),
    "大正": ("taisho", 1911, 19120730, 19261224),
    "昭和": ("showa", 1925, 19261225, 19890107),
    "平成": ("heisei", 1988, 19890108, 20190430),
    "令和": ("reiwa", 2018, 20190501, 99991231),
}
NUM = "[元〇一二三四五六七八九十]+"
DATE = rf"(明治|大正|昭和|平成|令和)({NUM})年({NUM})月({NUM})日"
SUPPLEMENT = re.compile(r"# 附　則(?:　（([^（）]+)）)?")
CLAUSE = re.compile(
    r"(?:第一条　|１　)?この(法律|政令|省令|府令|規則|内閣府令|庁令|命令|勅令)は、"
    rf"(公布の日|{DATE})から施行する。"
)
KINDS = ("act", "cabinet-order", "ministerial-ordinance", "imperial-ordinance",
         "rule", "constitution", "pm-decision", "dajokan-proclamation",
         "dajokan-notice", "regulation")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def numeral(s):
    """Parse 1..99 in Japanese positional or 十 notation. No silent rounding."""
    if s == "元":
        return 1
    chars = "〇一二三四五六七八九"
    if re.fullmatch("[一二三四五六七八九]?十[一二三四五六七八九]?", s):
        a, b = s.split("十")
        return (chars.index(a) if a else 1) * 10 + (chars.index(b) if b else 0)
    require(re.fullmatch("[一二三四五六七八九][〇一二三四五六七八九]?", s), s)
    return int("".join(str(chars.index(c)) for c in s))


def era_date(era, y, m, d):
    key, offset, low, high = ERAS[era]
    require("元" not in (m, d), "元 is only valid for year")
    year, month, day = map(numeral, (y, m, d))
    value = dt.date(offset + year, month, day)
    stamp = int(value.strftime("%Y%m%d"))
    require(low <= stamp <= high, f"{era}{y} is outside the era")
    return key, year, month, day, stamp


def parse_clause(text):
    """Accept only a full file with one unqualified introductory rule."""
    lines = [s for s in text.splitlines() if s]
    if len(lines) == 3 and lines[1] == "（施行期日）":
        del lines[1]
    if len(lines) != 2:
        return None
    header = SUPPLEMENT.fullmatch(lines[0])
    clause = CLAUSE.fullmatch(lines[1])
    if not header or not clause:
        return None
    kind, trigger, *parts = clause.groups()
    if trigger != "公布の日":
        return kind, "fixed", era_date(*parts)
    # For an original provision the proclamation day may not appear in the
    # file. Leave it a parameter. Never substitute the first revision date.
    match = re.match(DATE, header[1] or "")
    return kind, "publication", era_date(*match.groups()) if match else None


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def tree_entries(repo):
    data = git(repo, "ls-tree", "-rz", "-t", PIN, "--", *KINDS)
    for record in data.rstrip(b"\0").split(b"\0"):
        meta, path = record.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        require(mode in {"040000", "100644"}, f"unexpected entry {path}")
        yield path.decode(), kind, oid


def read_blobs(repo, objects):
    """Stream by object ID, without filesystem normalization or checkout."""
    with tempfile.TemporaryFile() as queries:
        for _, oid in objects:
            queries.write(oid.encode() + b"\n")
        queries.seek(0)
        with subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                              stdin=queries, stdout=subprocess.PIPE) as proc:
            for key, oid in objects:
                obj, kind, size = proc.stdout.readline().split()
                require(obj.decode() == oid and kind == b"blob", key)
                content = proc.stdout.read(int(size))
                require(proc.stdout.read(1) == b"\n", key)
                yield key, oid, content.decode("utf-8")
            require(proc.wait() == 0, "git cat-file failed")


def tsv(header, rows):
    out = io.StringIO()
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(header.split())
    writer.writerows(rows)
    return out.getvalue()


def stamp(iso):
    return int(dt.date.fromisoformat(iso).strftime("%Y%m%d"))


def snapshot(repo):
    require(git(repo, "rev-parse", PIN + "^{commit}").decode().strip() == PIN, "wrong commit")
    laws, paths, history = [json.loads(git(repo, "show", PIN + ":data/" + f + ".json"))
                            for f in ("laws", "paths", "revisions")]
    require(history["built"] == AS_OF and set(paths["kinds"]) == set(KINDS), "snapshot mismatch")
    live = {law["law_id"]: law for law in laws if not law.get("ended")}
    folders = {paths["paths"][l["slug"]]: k for k, l in live.items()}
    revisions = {a["law_id"]: a["revisions"] for a in history["acts"]}
    require(len(live) == len(folders) == 8999, "unexpected number of folders")
    require(len(laws) == len(revisions) == len(history["acts"]) == 9004, "duplicate/missing ID")
    require(set(revisions) == {l["law_id"] for l in laws}, "law and revision keys differ")
    trees, articles, supplements = {}, {}, []
    counts = collections.defaultdict(collections.Counter)
    for path, kind, oid in tree_entries(repo):
        if kind == "tree":
            if path in folders:
                trees[path] = oid
            continue
        folder = path.rsplit("/", 1)[0]
        while folder not in folders and "/" in folder:
            folder = folder.rsplit("/", 1)[0]
        require(folder in folders, "unaccounted file " + path)
        key = folders[folder]
        rel = path[len(folder)+1:]
        if rel.startswith("art-") and rel.endswith(".md"):
            group = "article"
            articles[path] = oid
        elif rel.startswith("suppl/") and rel.endswith(".md"):
            group = "supplement"
            supplements.append(((key, rel), oid))
        elif rel.startswith(("appdx/", "main-appdx/")):
            group = "appendix"
        elif rel in ("README.md", "order.txt", "title.md", "main.md"):
            group = rel
            if rel == "main.md":
                articles[path] = oid
        else:
            group = "other"
        counts[key][group] += 1
    require(trees.keys() == folders.keys(), "missing law trees")

    # Read each distinct supplement once. Identical files can occur under
    # different parent laws. Keep all associations, without counting distinct laws twice.
    parsed, skipped = {}, []
    for _, oid, content in read_blobs(repo, [(None, o) for o in sorted({x[1] for x in supplements})]):
        try:
            parsed[oid] = parse_clause(content)
        except ValueError:
            parsed[oid] = None
            skipped.append(oid)
    clauses, dates = [], set()
    for (key, rel), oid in supplements:
        if parsed[oid] is None:
            continue
        kind, mode, value = parsed[oid]
        if value:
            dates.add(value)
        clauses.append([key, rel, oid, kind, mode, value[-1] if value else ""])
    dates = sorted(dates, key=lambda row: row[-1])
    require(len(dates) == len({r[-1] for r in dates}), "ambiguous era conversion")
    date_index = {row[-1]: i // 64 for i, row in enumerate(dates)}
    for row in clauses:
        row.append("dates_" + str(date_index[row[-1]]) if row[-1] else "")
    clauses.sort()
    clause_counts = collections.Counter(row[0] for row in clauses)
    all_days, index, no_current = {}, [], []
    for folder, key in sorted(folders.items(), key=lambda pair: pair[1]):
        require(re.fullmatch("[0-9A-Z]{15}", key), key)
        info = live[key]
        revs = revisions[key]
        c = counts[key]
        require(c["title.md"] == c["README.md"] == 1, folder)
        require(c["article"] or c["main.md"], folder)
        require(len(revs) == info["versions"] and len({r["law_revision_id"] for r in revs}) == len(revs), key)
        days = [stamp(r["in_force"]) for r in revs]
        require(all((d > DAY) == (r["status"] == "UnEnforced") for d, r in zip(days, revs)), key)
        last_day = stamp(info["last_in_force"])
        current = [r for r in revs if r["status"] == "CurrentEnforced"]
        if not current:
            no_current.append(key)
        else:
            require(len(current) == 1 and stamp(current[0]["in_force"]) == last_day, key)
        all_days[key] = (last_day, days)
        index.append([key, info["title"], folder, trees[folder], last_day,
                      int(bool(current)), len(revs), sum(x > DAY for x in days),
                      c["article"], c["main.md"], c["supplement"], c["appendix"],
                      c.total() - c["README.md"] - c["order.txt"], clause_counts[key],
                      f"Part{(len(all_days)-1)//500:02d}"])
    return (index, all_days, clauses, dates, articles,
            dict(commit=PIN, as_of=AS_OF, laws=len(index), ended=len(laws)-len(live),
                 kinds=dict(sorted(collections.Counter(f.split("/")[0] for f in folders).items())),
                 previous_or_current=sum(r[6]-r[7] for r in index), future=sum(r[7] for r in index),
                 missing_current_label=no_current, article_files=sum(r[8] for r in index),
                 unnumbered_main=sum(r[9] for r in index), supplements=len(supplements),
                 appendix_files=sum(r[11] for r in index), matched_supplements=len(clauses),
                 matched_trees=len(clause_counts), distinct_matched_blobs=len({r[2] for r in clauses}),
                 clause_types=dict(collections.Counter(r[4] for r in clauses)),
                 symbolic_publication=sum(r[5]=="" for r in clauses), dates=len(dates),
                 unsupported_date_blobs=sorted(skipped)))


def generated(repo):
    index, dates_by_law, clauses, dates, articles, summary = snapshot(repo)
    folders = {row[2]: row[0] for row in index}
    with (ROOT / "data/rules.tsv").open(encoding="utf-8", newline="") as f:
        paths = [r["path"] for r in csv.DictReader(f, delimiter="\t")]
    require(all(p in articles for p in paths), "a modeled article is absent")
    yield "data/sources.tsv", tsv("path blob", [(p, articles[p]) for p in sorted(set(paths))])
    identities = set()
    candidates = []
    for path, oid, text in read_blobs(repo, sorted(articles.items())):
        folder, name = path.rsplit("/", 1)
        for ln, col, raw, unit, op, bound in quantities.matches(text):
            identities.add((op, bound))
            candidates.append([folders[folder], name, ln, col, raw, unit, op, bound])
    candidates.sort()
    summary.update(numeric_candidates=len(candidates), numeric_pairs=len(identities),
                   numeric_files=len({(r[0], r[1]) for r in candidates}),
                   numeric_laws=len({r[0] for r in candidates}))
    yield "data/thresholds.tsv", tsv("law_id file line column surface unit op bound", candidates)
    yield "RoppoLean/Generated/Bounds.lean", quantities.lean_source(identities)
    yield "data/laws.tsv", tsv(
        "law_id title path tree latest has_current revisions future articles main supplements appendices text_files matched_supplements module", index)
    yield "data/commencement.tsv", tsv(
        "law_id relative_path kind trigger date batch blob",
        ((k, rel, kind, t, d, batch, oid) for k, rel, oid, kind, t, d, batch in clauses))
    yield "data/summary.json", json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    header = "-- Generated by tools/snapshot.py from " + PIN + ".\n"
    imports = []
    for start in range(0, len(index), 500):
        name = f"Part{start//500:02d}"
        imports.append("import RoppoLean.Generated." + name)
        lines = [header + "import RoppoLean.Timeline", "", "namespace RoppoLean.Snapshot",
                 "open RoppoLean.Timeline", "set_option maxRecDepth 8192", ""]
        for row in index[start:start+500]:
            key = row[0]
            last, days = dates_by_law[key]
            lines.extend([f"def dates_{key} : List Nat := {days}",
                          f"theorem latest_{key} : Latest {DAY} dates_{key} {last} :=",
                          f"  checked {DAY} {last} dates_{key} (by decide +kernel)", ""])
        lines.append("end RoppoLean.Snapshot\n")
        yield "RoppoLean/Generated/" + name + ".lean", "\n".join(lines)
    lines = [header + "import RoppoLean.Commencement", "", "namespace RoppoLean.Calendar",
             "open RoppoLean.Commencement", "set_option maxRecDepth 8192", ""]
    for start in range(0, len(dates), 64):
        name = f"dates_{start//64}"
        entries = [f"⟨.{e}, {y}, {m}, {d}, {s}⟩" for e,y,m,d,s in dates[start:start+64]]
        lines.extend([f"def {name} : List DateRow := [", "  " + ",\n  ".join(entries) + "]",
                      f"theorem proof_{name} : ∀ r ∈ {name}, r.correct :=",
                      f"  certified {name} (by decide +kernel)", ""])
    lines.append("end RoppoLean.Calendar\n")
    yield "RoppoLean/Generated/Calendar.lean", "\n".join(lines)
    yield "RoppoLean/Snapshot.lean", header + "\n".join(imports + ["import RoppoLean.Generated.Calendar", "import RoppoLean.Generated.Bounds", ""])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repo", type=Path, help="lexifina/japan-law clone containing the pinned commit")
    p.add_argument("--check", action="store_true", help="compare without writing")
    args = p.parse_args()
    names = set()
    for key, content in generated(args.repo):
        path = ROOT / key
        names.add(path)
        data = content.encode()
        if args.check:
            require(path.is_file() and path.read_bytes() == data, "drift in " + key)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    require(set((ROOT / "RoppoLean/Generated").glob("*.lean")) <= names, "stale Lean modules")
    print("Snapshot", PIN, "verified" if args.check else "generated")


if __name__ == "__main__":
    main()
