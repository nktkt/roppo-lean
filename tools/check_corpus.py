#!/usr/bin/env python3
"""Offline check of the D/L/R stream against the pinned per-law Git tree IDs.

Run without arguments to read data/corpus/block-NNN.tsv.xz, or use --stdin
for the corresponding uncompressed UTF-8 stream in the same order. This
checks the source bytes, structure and span coverage, not legal semantics.
"""
import argparse
from bisect import bisect_left
from collections import Counter
import csv
from dataclasses import dataclass, field
import hashlib
import io
import json
import lzma
from pathlib import Path
import re
import sys

DATA = Path(__file__).resolve().parents[1] / "data"
LAW_COUNT, DOC_COUNT = 8999, 446357
PIN = "b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d"
BLOCK_FIELDS = ["name", "first_id", "last_id", "documents", "lines", "clauses", "sha256"]
EXCLUDED = {"README.md", "order.txt"}
CONTENT = {"article", "paragraph", "item", "text"}
ROLES = CONTENT | {"blank", "heading", "caption", "table", "deleted", "meta"}
# RoppoLean.Norm.Mode plus a marker for untranslated text.
MODES = set(("duty ban permission power right effort deem definition apply "
             "exclusion delegation sanction commencement repeal declaration opaque").split())
OID = re.compile("[0-9a-f]{40}")
LAW_ID = re.compile("[0-9A-Z]{15}")


def natural(value):
    if not value.isascii() or not value.isdecimal():
        raise ValueError(f"expected a natural number, got {value!r}")
    return int(value)


def validate_path(path):
    if ("\\" in path or ":" in path or "\x00" in path or "\r" in path or "\n" in path
            or any(piece in ("", ".", "..") for piece in path.split("/"))):
        raise ValueError(f"unsafe relative path {path!r}")


def classify(path):
    if path.startswith("art-") and path.endswith(".md"):
        return "article"
    if path.startswith("suppl/"):
        return "supplement"
    if path.startswith(("appdx/", "main-appdx/")):
        return "appendix"
    return {"main.md": "main", "preamble.md": "preamble"}.get(path, "other")


@dataclass
class Law:
    tree: str
    size: int
    counts: dict
    excluded: dict = field(default_factory=dict)


def metadata(data):
    """Only law-level counts and the excluded blobs are kept for the whole run."""
    laws = {}
    folders = set()
    with (data / "laws.tsv").open(encoding="utf-8", newline="") as source:
        rows = csv.DictReader(source, delimiter="\t", strict=True)
        count_fields = {"article": "articles", "main": "main",
                        "supplement": "supplements", "appendix": "appendices"}
        fields = {"law_id", "title", "path", "tree", "text_files", *count_fields.values()}
        if not rows.fieldnames or not fields.issubset(rows.fieldnames):
            raise ValueError("laws.tsv missing required columns")
        previous = ""
        for row in rows:
            if None in row or any(not row[k] for k in fields):
                raise ValueError(f"laws.tsv:{rows.line_num}: missing or extra fields")
            key = row["law_id"]
            validate_path(row["path"])
            if (not LAW_ID.fullmatch(key) or key <= previous or row["path"] in folders
                    or not OID.fullmatch(row["tree"])):
                raise ValueError(f"laws.tsv:{rows.line_num}: invalid tree, ID or ordering")
            previous = key
            folders.add(row["path"])
            laws[key] = Law(row["tree"], natural(row["text_files"]),
                            {k: natural(row[v]) for k, v in count_fields.items()})
    if len(laws) != LAW_COUNT or sum(law.size for law in laws.values()) != DOC_COUNT:
        raise ValueError("laws.tsv does not match the pinned law and document counts")

    with (data / "excluded.tsv").open(encoding="utf-8", newline="") as source:
        rows = csv.reader(source, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows, None) != ["law_id", "file", "blob"]:
            raise ValueError("excluded.tsv: invalid header")
        for key, path, oid in rows:
            if (key not in laws or path not in EXCLUDED or path in laws[key].excluded
                    or not OID.fullmatch(oid)):
                raise ValueError(f"excluded.tsv:{rows.line_num}: invalid or duplicate blob")
            laws[key].excluded[path] = oid
    for key, law in laws.items():
        if "README.md" not in law.excluded:
            raise ValueError(f"{key}: missing excluded README.md")
    return laws


def object_id(kind, data):
    digest = hashlib.sha1(f"{kind} {len(data)}\0".encode("ascii"))
    digest.update(data)
    return digest.digest()


def tree_id(files):
    """Git sorts subtrees as names ending in '/' but stores names without it."""
    root = {}
    for path, oid in files.items():
        *parts, leaf = path.encode("utf-8").split(b"/")
        node = root
        for part in parts:
            node = node.setdefault(part, {})
            if not isinstance(node, dict):
                raise ValueError(f"file/directory collision for {path}")
        if leaf in node:
            raise ValueError(f"duplicate or conflicting path {path}")
        node[leaf] = bytes.fromhex(oid)

    def pack(directory):
        entries = []
        for name, child in directory.items():
            if isinstance(child, dict):
                entries.append((name + b"/", b"40000 " + name + b"\0" + pack(child)))
            else:
                entries.append((name, b"100644 " + name + b"\0" + child))
        return object_id("tree", b"".join(entry for _, entry in sorted(entries)))

    return pack(root).hex()


def block_index(data):
    with (data / "blocks.tsv").open(encoding="utf-8", newline="") as source:
        rows = csv.reader(source, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows, None) != BLOCK_FIELDS:
            raise ValueError("blocks.tsv: invalid header")
        blocks = []
        for i, (name, first, last, docs, lines, clauses, digest) in enumerate(rows):
            sizes = tuple(map(natural, (docs, lines, clauses)))
            if (name != f"block-{i:03d}.tsv.xz" or not sizes[0] or sizes[1] < sizes[0]
                    or not LAW_ID.fullmatch(first) or not LAW_ID.fullmatch(last) or first > last
                    or not re.fullmatch(r"[0-9a-f]{64}", digest)):
                raise ValueError(f"blocks.tsv: invalid metadata for block {i}")
            blocks.append((name, first, last, sizes, digest))
    if not blocks:
        raise ValueError("empty blocks.tsv")
    return blocks


def checked_block(source, block):
    """Hash exact decompressed bytes. A block may split a law, never a document."""
    name, first, last, sizes, digest = block
    hash256 = hashlib.sha256()
    counts = {b"D": 0, b"L": 0, b"R": 0}
    seen_first = seen_last = None
    for i in range(sum(sizes)):
        raw = source.readline()
        tag = raw[:1]
        if tag not in counts or (i == 0 and tag != b"D"):
            raise ValueError(f"{name}: truncated block or unexpected row {i+1}")
        counts[tag] += 1
        if tag == b"D":
            key = raw.split(b"\t", 2)[1:2]
            if not key:
                raise ValueError(f"{name}: missing document ID")
            seen_last = key[0].decode("ascii")
            if seen_first is None:
                seen_first = seen_last
        hash256.update(raw)
        yield raw.decode("utf-8")
    if tuple(counts.values()) != sizes:
        raise ValueError(f"{name}: document, line or clause count mismatch")
    if (seen_first, seen_last) != (first, last):
        raise ValueError(f"{name}: first or last law ID mismatch")
    if hash256.hexdigest() != digest:
        raise ValueError(f"{name}: uncompressed SHA-256 mismatch")


def archive_rows(data, stdin=None):
    blocks = block_index(data)
    if stdin is not None:
        for block in blocks:
            yield from checked_block(stdin, block)
        if stdin.read(1):
            raise ValueError("trailing input after last block")
        return
    folder = data / "corpus"
    actual = {p.name for p in folder.glob("*.tsv.xz") if p.is_file()}
    expected = {block[0] for block in blocks}
    if expected != actual:
        raise ValueError(f"missing or extra block files: {sorted(expected ^ actual)}")
    for block in blocks:
        with lzma.open(folder / block[0], "rb") as raw, io.BufferedReader(raw) as source:
            yield from checked_block(source, block)
            if source.read(1):
                raise ValueError(f"{block[0]}: trailing rows")


def check_report(expected, stats):
    actual = {"commit": PIN, "format": 1, **stats,
              "total_documents": stats["documents"].total(),
              "total_lines": stats["lines"].total(),
              "total_clauses": stats["modes"].total()}
    if not isinstance(expected, dict) or actual.keys() != expected.keys():
        raise ValueError("corpus.json: missing or unexpected fields")
    for key, value in actual.items():
        if json.dumps(expected[key], sort_keys=True) != json.dumps(value, sort_keys=True):
            raise ValueError(f"corpus.json: mismatch in {key}")


def verify(rows, laws, report=None):
    """Stream one document's source and one law's file IDs at a time."""
    order = iter(laws)
    totals = Counter()
    stats = {k: Counter() for k in ("documents", "lines", "modes", "flags", "features",
                                    "clauses_by_kind", "opaque_by_kind", "document_status",
                                    "main_status")}
    tagged = opaque = False
    law_id = path = role = ""
    files, counts = {}, Counter()
    source = bytearray()
    spans = []
    line_no = line_len = row_no = 0

    def finish_document():
        if not line_no:
            raise ValueError("document contains no L rows")
        if object_id("blob", source).hex() != files[path]:
            raise ValueError("source blob mismatch")
        status = ("structure_only", "tagged", "opaque_only", "mixed")[tagged + 2 * opaque]
        stats["document_status"][status] += 1
        if kind in ("article", "main"):
            stats["main_status"][status] += 1

    def finish_law():
        law = laws[law_id]
        if len(files) != law.size or "title.md" not in files:
            raise ValueError(f"expected title and {law.size} documents, got {len(files)}")
        for kind, expected in law.counts.items():
            if counts[kind] != expected:
                raise ValueError(f"expected {expected} {kind} documents, got {counts[kind]}")
        files.update(law.excluded)
        if tree_id(files) != law.tree:
            raise ValueError("reconstructed directory differs from laws.tsv")
        totals["laws"] += 1

    try:
        for row_no, line in enumerate(rows, 1):
            if not line.endswith("\n") or "\r" in line or "\x00" in line:
                raise ValueError("expected LF-terminated text without CR or NUL")
            line = line[:-1]
            if line.startswith("R\t"):
                if not line_no:
                    raise ValueError("orphan R row")
                _, mode, start, end, actor, guard, exception, effect, flags = line.split("\t")
                if mode not in MODES or not effect.strip():
                    raise ValueError("unknown rule mode or missing effect")
                lo, hi = natural(start), natural(end)
                if not lo < hi <= line_len:
                    raise ValueError(f"span [{lo},{hi}) outside L row of length {line_len}")
                # Producers normally emit source order. Accept disjoint spans in any order.
                if not spans or lo >= spans[-1][1]:
                    spans.append((lo, hi))
                else:
                    at = bisect_left(spans, (lo,))
                    if (at and spans[at - 1][1] > lo) or spans[at][0] < hi:
                        raise ValueError("overlapping R spans")
                    spans.insert(at, (lo, hi))
                totals["R"] += 1
                stats["modes"][mode] += 1
                stats["clauses_by_kind"][kind] += 1
                if flags:
                    stats["flags"].update(flags.split(","))
                if guard:
                    stats["features"]["condition"] += 1
                if actor:
                    stats["features"]["topic"] += 1
                if exception:
                    stats["features"]["exception"] += 1
                if mode == "opaque":
                    opaque = True
                    stats["opaque_by_kind"][kind] += 1
                    totals["opaque"] += 1
                else:
                    tagged = True
                continue

            if role in CONTENT and not spans:
                raise ValueError(f"unmodeled {role} line")
            spans.clear()
            if line.startswith("L\t"):
                if not path:
                    raise ValueError("orphan L row")
                _, role, parent, raw = line.split("\t", 3)
                if role not in ROLES or (role == "blank") != (raw == ""):
                    raise ValueError("invalid L role or blank line")
                if natural(parent) > line_no:
                    raise ValueError("parent must be zero or a previous L row in this document")
                line_no += 1
                line_len = len(raw)
                source.extend(raw.encode("utf-8"))
                source.append(10)
                stats["lines"][role] += 1
                totals["L"] += 1
                continue

            if not line.startswith("D\t"):
                raise ValueError("unknown record type")
            if path:
                finish_document()
            _, key, file, oid, kind = line.split("\t")
            if key != law_id or not law_id:
                if law_id:
                    finish_law()
                expected = next(order, None)
                if key != expected:
                    raise ValueError(f"expected law {expected}, got {key!r}")
                law_id, path = key, ""
                files, counts = {}, Counter()
            validate_path(file)
            if file in EXCLUDED or file <= path:
                raise ValueError(f"duplicate, excluded or unsorted document {file}")
            if not OID.fullmatch(oid) or kind != classify(file):
                raise ValueError(f"invalid document blob or kind for {file}")
            path = file
            files[path] = oid
            counts[kind] += 1
            stats["documents"][kind] += 1
            tagged = opaque = False
            totals["D"] += 1
            role, line_no = "", 0
            source.clear()

        if role in CONTENT and not spans:
            raise ValueError(f"unmodeled {role} line")
        if not path:
            raise ValueError("no documents")
        finish_document()
        finish_law()
        missing = next(order, None)
        if missing is not None:
            raise ValueError(f"missing law {missing}")
        if totals["D"] != DOC_COUNT or totals["laws"] != LAW_COUNT:
            raise ValueError("incorrect corpus totals")
        if report is not None:
            check_report(report, stats)
        return totals
    except ValueError as err:
        raise ValueError(f"stream row {row_no}, {law_id}/{path}:{line_no}: {err}") from err


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stdin", action="store_true", help="read uncompressed TSV from stdin")
    args = parser.parse_args()
    try:
        laws = metadata(DATA)
        report = json.loads((DATA / "corpus.json").read_text(encoding="utf-8"))
        if not isinstance(report, dict):
            raise ValueError("corpus.json: expected an object")
        rows = archive_rows(DATA, sys.stdin.buffer if args.stdin else None)
        totals = verify(rows, laws, report)
    except (ValueError, OSError, EOFError, lzma.LZMAError, csv.Error) as err:
        raise SystemExit(f"corpus check failed: {err}") from err
    print("corpus OK", *(f"{k}={totals[k]}" for k in ("laws", "D", "L", "R", "opaque")))


if __name__ == "__main__":
    main()
