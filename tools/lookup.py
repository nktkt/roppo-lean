#!/usr/bin/env python3
"""Search the pinned corpus and report the exact scope of proofs (no network)."""
import argparse
import csv
from pathlib import Path
import re

from snapshot import PIN, ROOT, AS_OF
from quantities import OPS


def table(name):
    with (ROOT / "data" / (name + ".tsv")).open(encoding="utf-8", newline="") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def find(query):
    rows = list(table("laws"))
    exact = [r for r in rows if query in (r["law_id"], r["path"], r["title"])]
    return exact or [r for r in rows if query in r["title"]]


def article_name(s):
    if not re.fullmatch(r"[1-9][0-9]*(?:-[1-9][0-9]*)*", s):
        raise argparse.ArgumentTypeError("条番号には 34 または 57-2 の形式を指定してください")
    number, *sub = s.split("-")
    return "art-" + "-".join([number.zfill(3), *sub]) + ".md"


def main():
    p = argparse.ArgumentParser(description="法令名、e-Gov ID、パスから証明と対象外の範囲を調べます。")
    p.add_argument("query")
    p.add_argument("--article", type=article_name, help="単一条ファイルの番号。例 57-2")
    p.add_argument("--supplements", action="store_true", help="一致した附則の起点を表示")
    args = p.parse_args()
    laws = find(args.query)
    if len(laws) != 1:
        if not laws:
            p.error("一致する法令がありません")
        print(f"{len(laws)} 件。先頭20件を表示します。詳細は法令IDで指定してください。")
        for r in laws[:20]:
            print(r["law_id"], r["title"])
        return
    law = laws[0]
    key, directory = law["law_id"], law["path"]
    print(law["title"], key, "https://laws.e-gov.go.jp/law/" + key)
    print(f"https://github.com/lexifina/japan-law/tree/{PIN}/{directory}")
    print(AS_OF, "以前の最新収録施行日", law["latest"], f"RoppoLean.Snapshot.latest_{key}")
    if law["has_current"] != "1":
        print("注意  CurrentEnforced ラベルなし。現行性は未確認。")
    count = next(r for r in table("coverage") if r["law_id"] == key)
    print(f"法令全体の規範候補 {count['recognized']} 件。未分類 {count['opaque']} 件"
          f"（うち列挙項目 {count['opaque_items']} 件）。表は {count['table_lines']} 行。")
    matched = [r for r in table("rules") if r["path"].startswith(directory + "/")
               and (not args.article or r["path"] == directory + "/" + args.article)]
    print(f"条文ごとに記述した部分モデル {len(matched)} 条。条全体の証明済み認定は行いません。")
    for r in matched:
        print(r["path"].split("/")[-1], r["scope_ja"])
        print("  RoppoLean." + r["module"], r["theorems"])
        print(f"  https://github.com/lexifina/japan-law/blob/{PIN}/" + r["path"])
    numeric = [r for r in table("thresholds") if r["law_id"] == key and
               (not args.article or r["file"] == args.article)]
    print("比較表現の自動抽出候補", len(numeric), "件。文脈と適用条件は未確認。")
    if args.article:
        operators = {v: k for k, v in OPS.items()}
        for r in numeric:
            print(" ", r["file"], r["line"]+"行", r["column"]+"列",
                  r["surface"]+r["unit"]+operators[r["op"]],
                  "RoppoLean.Bounds." + r["op"]+"_"+r["bound"])
    print("法令フォルダ全体で定型に一致した附則", law["matched_supplements"], "件")
    if args.supplements:
        for r in table("commencement"):
            if r["law_id"] == key:
                print(" ", r["relative_path"], r["trigger"], r["date"] or "公布日を別途指定",
                      "RoppoLean.Calendar.proof_"+r["batch"] if r["batch"] else "RoppoLean.Commencement.publication_iff")


if __name__ == "__main__":
    main()
