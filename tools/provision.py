#!/usr/bin/env python3
"""Read original lines and rule candidates from the local D/L/R corpus."""
import argparse
from itertools import chain
import lzma
import re
import sys

from lookup import article_name, find, table
from snapshot import PIN, ROOT


MODES = {
    "duty": "義務", "ban": "禁止", "permission": "許可", "power": "権限",
    "right": "権利", "effort": "努力義務", "deem": "みなし・推定", "definition": "定義",
    "apply": "適用・準用", "exclusion": "適用除外", "delegation": "委任",
    "sanction": "制裁", "commencement": "施行", "repeal": "廃止",
    "declaration": "宣言", "opaque": "未分類・評価対象外",
}
ROLES = {
    "blank": "空行", "heading": "見出し", "caption": "標題", "article": "条",
    "paragraph": "項", "item": "号等", "table": "表", "deleted": "削除",
    "text": "本文", "meta": "付記",
}


def relative_file(name):
    """Only a key in the D record. The argument never becomes a filesystem path."""
    if ("\\" in name or ":" in name or any(ord(c) < 32 for c in name)
            or any(piece in ("", ".", "..") for piece in name.split("/"))):
        raise argparse.ArgumentTypeError("法令内の相対パスを指定してください。例 suppl/original.md")
    return name


def records(law_id, file=None):
    """Yield LF-terminated bytes, preserving all whitespace and trailing empty fields."""
    key = law_id.encode("utf-8")
    target = file.encode("utf-8") if file is not None else None
    for block in table("blocks"):
        if not block["first_id"] <= law_id <= block["last_id"]:
            continue
        name = block["name"]
        if not re.fullmatch(r"block-[0-9]+\.tsv\.xz", name):
            raise ValueError(f"不正なブロック名 {name!r}")
        with lzma.open(ROOT / "data" / "corpus" / name, "rb") as source:
            selected = False
            for row in source:
                if row.startswith(b"D\t"):
                    _, current, path, _, _ = row.split(b"\t")
                    if current > key:
                        return
                    selected = current == key and (target is None or path == target)
                if selected:
                    yield row


def formula(text, empty):
    """Use Corpus.atomKey, and form disjunctions of conjunctions."""
    def atom(value):
        return ":" + value if value == "scope" or value.startswith(":") else value

    if not text:
        return empty
    terms = [" ∧ ".join(atom(s) for s in term.split("∧")) for term in text.split("∥")]
    if len(terms) == 1:
        return terms[0]
    return " ∨ ".join(f"({t})" if "∧" in t else t for t in terms)


def pretty(law, rows):
    print(law["title"], law["law_id"], "https://laws.e-gov.go.jp/law/" + law["law_id"])
    print("原文と自動抽出した規範候補。各候補の scope（適用範囲）は別途確認が必要です。")
    print("行番号は1始まり。原文中の範囲は Unicode 文字単位で0始まり、末尾を含みません。")
    line, raw = 0, ""
    for row in rows:
        fields = row.decode("utf-8").removesuffix("\n").split("\t")
        if fields[0] == "D":
            _, _, path, oid, kind = fields
            line, raw = 0, ""
            print(f"\n{path}  [{kind}]  Git blob {oid}")
            print(f"https://github.com/lexifina/japan-law/blob/{PIN}/{law['path']}/{path}")
        elif fields[0] == "L":
            _, role, parent, raw = fields
            line += 1
            ancestor = f" ← {parent}行" if parent != "0" else ""
            print(f"  {line}行  {ROLES[role]}{ancestor}  {raw}")
        elif fields[0] == "R":
            _, mode, start, end, actor, guard, exception, effect, flags = fields
            lo, hi = int(start), int(end)
            if not 0 <= lo < hi <= len(raw):
                raise ValueError(f"{line}行の原文範囲が不正です")
            print(f"    [{lo},{hi}) {MODES[mode]} ({mode})  {raw[lo:hi]}")
            print(f"      主体・主題候補  {actor or '未特定'}    効果  {effect}")
            condition, exc = formula(guard, "⊤"), formula(exception, "⊥")
            if mode == "opaque":
                print(f"      条件欄  {condition}    例外欄  {exc}    規範への変換を保留")
            else:
                print(f"      適用条件  scope ∧ ({condition}) ∧ ¬({exc})")
            if flags:
                print(f"      注記  {flags}")
        else:
            raise ValueError("不明なレコード種別")


# String literals in Lean have distinct escapes from JSON for some control characters.
ESCAPES = {n: f"\\x{n:02x}" for n in range(32)}
ESCAPES.update({ord('"'): '\\"', ord('\\'): '\\\\', 9: '\\t', 10: '\\n', 13: '\\r'})


def lean(rows):
    print("import RoppoLean.Corpus\nimport RoppoLean.Lists\n")
    print("def selectedProvisions : Except String (Array RoppoLean.Corpus.Document) :=")
    sys.stdout.write('  RoppoLean.Corpus.parse "')
    for row in rows:
        sys.stdout.write(row.decode("utf-8").translate(ESCAPES))
    print('''"

open RoppoLean.Corpus RoppoLean.Theory

-- TSV が読めない場合に空の仕様にすり替えない。
#guard (match selectedProvisions with | .ok ds => !ds.isEmpty | .error _ => false)

def selectedSpecification (m : Model) : Prop :=
  ∃ ds, selectedProvisions = .ok ds ∧ ∀ d ∈ ds.toList, Satisfies (entries d) m

-- 充足または不充足が確定した資料について、矛盾のない事実の補完は判定を変えない。
theorem selected_sound {ds : Array Document} (parsed : selectedProvisions = .ok ds)
    {d : Document} (member : d ∈ ds.toList) {v : Evidence} {m : Model} {b : Bool}
    (result : assess d v = some b) (complete : Completes v m) :
    (selectedSpecification m → b = true) := by
  rintro ⟨xs, hx, hs⟩
  rw [parsed] at hx
  cases hx
  exact (assess_sound result complete).mp (hs d member)

def selectedLists := selectedProvisions.map (fun ds =>
  ds.toList.map (fun d => (d.lawId, d.file, RoppoLean.Lists.index d)))

#eval selectedProvisions.map (fun ds => ds.toList.flatMap entries)
#eval selectedLists
''')


def main():
    p = argparse.ArgumentParser(description="法令名・e-Gov ID・ディレクトリで原文と規範候補を検索します。")
    p.add_argument("query", help="例 民法、129AC0000000089、act/1896/089")
    target = p.add_mutually_exclusive_group()
    target.add_argument("--article", type=article_name, help="条番号。例 5、3-2")
    target.add_argument("--file", type=relative_file, help="法令内の資料名。例 suppl/original.md")
    output = p.add_mutually_exclusive_group()
    output.add_argument("--tsv", action="store_true", help="D/L/R レコードのバイト列をそのまま出力")
    output.add_argument("--lean", action="store_true", help="対象資料に対応する Lean の仕様と定理を出力")
    args = p.parse_args()
    try:
        laws = find(args.query)
        if not laws:
            p.error("一致する法令がありません")
        if len(laws) != 1:
            choices = "\n".join(f"{r['law_id']} {r['title']}" for r in laws[:20])
            p.error(f"{len(laws)} 件一致しました。法令IDを指定してください（先頭20件まで）。\n{choices}")
        law = laws[0]
        file = args.article or args.file
        rows = records(law["law_id"], file)
        first = next(rows, None)
        if first is None:
            p.error(f"該当する収録資料がありません。{law['title']} {file or ''}")
        rows = chain([first], rows)
        if args.tsv:
            sys.stdout.buffer.writelines(rows)
        elif args.lean:
            lean(rows)
        else:
            pretty(law, rows)
    except BrokenPipeError:
        try:
            sys.stdout.close()
        except BrokenPipeError:
            pass
    except (OSError, EOFError, lzma.LZMAError, ValueError, KeyError) as e:
        p.error(f"収録データを読み込めませんでした。{e}")


if __name__ == "__main__":
    main()
