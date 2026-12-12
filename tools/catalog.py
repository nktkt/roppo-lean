"""Build a human-readable index linking the pinned article and Lean declaration."""
import argparse
import collections
from pathlib import Path
import re
from lookup import table
from snapshot import ROOT, PIN


def build():
    laws = {l["path"]:l for l in table("laws")}
    rules = collections.defaultdict(list)
    for r in table("rules"):
        rules[r["path"].rsplit("/", 1)[0]].append(r)
    lines = ["# 条文と定理の対応", "",
             "左端は固定した原文、右端は Lean の定理です。各行は条文の一部を扱います。"
             "複数の条文から導かれる定理は関係する各行に掲載しました。", "",
             "適用場面、外部で認定する事実、モデルの対象外とした条件は、各定理の近くにあるコメントと定義で確認できます。"
             "法令名には e-Gov のリンクを付けました。リンク先の最新版は固定した原文と異なる場合があります。", ""]
    order = sorted(rules, key=lambda k: (not k.startswith("constitution/"), k))
    for directory in order:
        law = laws[directory]
        lines += [f"## [{law['title']}](https://laws.e-gov.go.jp/law/{law['law_id']})", "",
                  "| 原文 | 形式化した部分 | 対応する定理 |", "| --- | --- | --- |"]
        for rule in sorted(rules[directory], key=lambda r: list(map(int,re.findall("[0-9]+", r["path"])))):
            label = "第" + "条の".join(str(int(x)) for x in re.findall("[0-9]+", Path(rule["path"]).stem))
            if "条" not in label:
                label += "条"
            url = f"https://github.com/lexifina/japan-law/blob/{PIN}/" + rule["path"]
            path = "RoppoLean/Rules/" + rule["module"] + ".lean"
            source = (ROOT/path).read_text(encoding="utf-8").splitlines()
            links = []
            for thm in rule["theorems"].split(","):
                pos = next(i for i, s in enumerate(source, 1)
                           if re.match(r"theorem " + re.escape(thm) + r"(?:\s|:|$)", s))
                links.append(f"[{thm}]({path}#L{pos})")
            lines.append(f"| [{label}]({url}) | {rule['scope_ja']} | " + " · ".join(links) + " |")
        lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--check", action="store_true")
    target = ROOT / "ARTICLES.md"
    output = build().encode()
    if args.parse_args().check:
        if target.read_bytes() != output:
            raise SystemExit("Run python3 tools/catalog.py to update ARTICLES.md")
    else:
        target.write_bytes(output)
