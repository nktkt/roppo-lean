#!/usr/bin/env python3
"""Convert all source blobs into versioned UTF-8 D/L/R shards.

No checkout or execution of upstream files. The decoder is in RoppoLean/Corpus.lean.
Use --check to compare the logical output, independently of liblzma details.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
import lzma
from pathlib import Path
import subprocess

from clauses import kind_for, structure
from snapshot import PIN, ROOT, KINDS, require, tsv

DATA = ROOT / "data"
TARGET_BYTES = 14_000_000


def groups(repo):
    with (DATA / "laws.tsv").open(encoding="utf-8", newline="") as f:
        folders = {r["path"]: r["law_id"] for r in csv.DictReader(f, delimiter="\t")}
    output = subprocess.check_output(["git","-C",str(repo),"ls-tree","-rlz",PIN,"--",*KINDS])
    excluded = []
    docs = []
    for record in output.rstrip(b"\0").split(b"\0"):
        meta, path = record.decode().split("\t", 1)
        mode, kind, oid, size = meta.split()
        require((mode, kind)==("100644","blob"), path)
        folder = path.rsplit("/",1)[0]
        while folder not in folders and "/" in folder:
            folder = folder.rsplit("/",1)[0]
        key = folders[folder]
        name = path[len(folder)+1:]
        if name in ("README.md","order.txt"):
            excluded.append((key, name, oid))
        else:
            docs.append((key, name, oid, int(size)))
    require(len(docs)==446357 and len(excluded)==9152, "unexpected number of source files")
    batches = []
    batch, volume = [], 0
    for record in sorted(docs):
        if batch and volume+record[-1] > TARGET_BYTES:
            batches.append(batch)
            batch, volume = [], 0
        batch.append(record)
        volume += record[-1]
    if batch:
        batches.append(batch)
    return batches, tsv("law_id file blob", sorted(excluded))


def source_rows(repo, batch):
    # Feed Git the IDs on disk so a slow consumer cannot block the producer.
    from tempfile import TemporaryFile
    with TemporaryFile() as f:
        f.write("".join(x[2]+"\n" for x in batch).encode("ascii"))
        f.seek(0)
        with subprocess.Popen(["git","-C",str(repo),"cat-file","--batch"],
                              stdin=f,stdout=subprocess.PIPE) as proc:
            try:
                for key, path, oid, size in batch:
                    header = proc.stdout.readline().decode().split()
                    require(header == [oid, "blob", str(size)], path)
                    text = proc.stdout.read(size).decode("utf-8")
                    require(proc.stdout.read(1) == b"\n" and text.endswith("\n"), path)
                    require(not any(c in text for c in ("\r", "\t", "\0")), path)
                    yield key, path, oid, text
            finally:
                proc.stdout.close()
            require(proc.wait()==0,"git read failed")


def compile_block(task):
    repo, i, batch, check = task
    name = f"block-{i:03d}.tsv.xz"
    stats = defaultdict(Counter)
    out = bytearray()
    for key, path, oid, raw in source_rows(repo,batch):
        kind = kind_for(path)
        out.extend(f"D\t{key}\t{path}\t{oid}\t{kind}\n".encode())
        stats["documents"][kind]+=1
        tagged = unknown = False
        for l in structure(kind,path,raw):
            out.extend(f"L\t{l.role}\t{l.parent}\t{l.raw}\n".encode())
            stats["lines"][l.role]+=1
            for c in l.claims:
                row = c.row()
                require(bool(c.effect.strip()) and row.count("\t")==8, key+path)
                out.extend(row.encode())
                stats["modes"][c.mode]+=1
                stats["flags"].update(c.flags)
                stats["clauses_by_kind"][kind]+=1
                if c.guard:
                    stats["features"]["condition"]+=1
                if c.exception:
                    stats["features"]["exception"]+=1
                if c.actor:
                    stats["features"]["topic"]+=1
                if c.mode=="opaque":
                    unknown=True
                    stats["opaque_by_kind"][kind]+=1
                else:
                    tagged=True
        key2 = ("mixed" if unknown else "tagged") if tagged else ("opaque_only" if unknown else "structure_only")
        stats["document_status"][key2]+=1
        if kind in ("main","article"):
            stats["main_status"][key2]+=1
    checksum = sha256(out).hexdigest()
    dest = DATA / "corpus" / name
    if check:
        with lzma.open(dest,"rb") as f:
            require(sha256(f.read()).hexdigest()==checksum, "content drift "+name)
    else:
        compressed = lzma.compress(out, format=lzma.FORMAT_XZ, preset=2)
        tmp = dest.with_suffix(".tmp")
        tmp.write_bytes(compressed)
        tmp.replace(dest)
    info = (name,batch[0][0],batch[-1][0],len(batch),stats["lines"].total(),
            stats["modes"].total(),checksum)
    return info, dict(stats)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repo",type=Path)
    ap.add_argument("--check",action="store_true")
    ap.add_argument("--jobs",type=int,default=4)
    args = ap.parse_args()
    if not args.check:
        (DATA/"corpus").mkdir(exist_ok=True)
    batches, excluded = groups(args.repo)
    counts = defaultdict(Counter)
    index = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        tasks = ((args.repo,i,b,args.check) for i,b in enumerate(batches))
        for summary, stats in pool.map(compile_block,tasks):
            print(summary[0], "of",len(batches), *summary[3:6],flush=True)
            index.append(summary)
            for field,c in stats.items():
                counts[field].update(c)
    require({f.name for f in (DATA/"corpus").glob("*.tsv.xz")}=={row[0] for row in index},
            "shard set does not match")
    report = {"commit": PIN, "format": 1, **counts,
              "total_documents":counts["documents"].total(),
              "total_lines":counts["lines"].total(),"total_clauses":counts["modes"].total()}
    files = {"excluded.tsv":excluded, "blocks.tsv":tsv("name first_id last_id documents lines clauses sha256",index),
             "corpus.json":json.dumps(report,ensure_ascii=False,sort_keys=True,indent=2)+"\n"}
    for name, text in files.items():
        if args.check:
            require((DATA/name).read_bytes()==text.encode(),"drift "+name)
        else:
            (DATA/name).write_bytes(text.encode())
    print("Validated" if args.check else "Generated",report["total_documents"],"source documents")


if __name__ == "__main__":
    main()
