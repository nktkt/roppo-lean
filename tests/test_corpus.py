"""Offline regression tests for candidate extraction and published D/L/R records."""
import ast
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import clauses
import provision
from lookup import find, table


def article(text):
    return clauses.structure("article", "art-001.md", text + "\n")


class CandidateExtraction(unittest.TestCase):
    def test_structure_and_parentage(self):
        text = ("## 第一章　総則\n\n（定義）\n第一条の二　次の各号による。\n"
                "- 一　親\n  - イ　子\n- 二　兄弟\n２　その他\n| 表 |\n第三条　削除")
        lines = article(text)
        self.assertEqual("\n".join(l.raw for l in lines), text)
        self.assertEqual([(l.role, l.parent) for l in lines], [
            ("heading", 0), ("blank", 0), ("caption", 0), ("article", 0),
            ("item", 4), ("item", 5), ("item", 4), ("paragraph", 0),
            ("table", 8), ("deleted", 0)])
        self.assertTrue(all(not l.claims for l in lines if l.role not in clauses.BLOCKS))
        self.assertEqual(clauses.structure("other", "title.md", "題名\n")[0].role, "meta")

    def test_mode_specificity_and_authority(self):
        cases = [
            ("改善に努めなければならない", "", "effort"),
            ("報告しなければならない", "", "duty"),
            ("譲渡してはならない", "", "ban"),
            ("申請することができる", "住民", "permission"),
            ("命令することができる", "都道府県知事", "power"),
            ("給付を受ける権利を有する", "", "right"),
            ("到達したものとみなす", "", "deem"),
            ("市町村をいう", "", "definition"),
            ("前条を準用する", "", "apply"),
            ("前項を適用しない", "", "exclusion"),
            ("政令で定める", "", "delegation"),
            ("罰金に処する", "", "sanction"),
            ("公布の日から施行する", "", "commencement"),
            ("事業を施行する", "", "opaque"),
            ("廃止する", "", "repeal"),
            ("同様とする", "", "declaration"),
        ]
        for text, actor, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(clauses.mode_for(text, actor), expected)

    def test_condition_and_subject_in_either_order(self):
        for phrase in ("申請者は、到着したときは、", "到着したときは、申請者は、"):
            c, = article("第一条　" + phrase + "届け出なければならない。")[0].claims
            self.assertEqual((c.actor, c.guard, c.effect, c.mode),
                             ("申請者", "到着したとき", "届け出なければならない", "duty"))

    def test_exception_applies_only_to_previous_claim(self):
        a, b, c = article("第一条　申請することができる。届け出なければならない。"
                          "ただし、緊急の場合は、この限りでない。")[0].claims
        self.assertEqual(a.exception, "")
        self.assertEqual(b.exception, "緊急の場合")
        self.assertEqual((c.mode, c.guard), ("exclusion", b.exception))
        self.assertIn("previous", c.flags)
        self.assertIn("exception", b.flags)

    def test_independent_proviso_requires_review(self):
        a, b = article("閲覧することができる。ただし、氏名を記録しなければならない。")[0].claims
        self.assertEqual(a.exception, "")
        self.assertIn("review-proviso", a.flags)
        self.assertEqual(b.mode, "duty")
        self.assertIn("proviso", b.flags)

    def test_coordination_and_reserved_operators(self):
        self.assertEqual(clauses.conditional("甲のとき、かつ、乙の場合"), "甲のとき∧乙の場合")
        self.assertEqual(clauses.conditional("甲のとき、又は乙のとき"), "甲のとき∥乙のとき")
        for s in ("甲のとき、又は乙の場合、かつ丙のとき", "「甲のとき、又は乙のとき」のとき"):
            self.assertEqual(clauses.conditional(s), s)
        self.assertEqual(clauses.conditional("甲∧乙∥丙のとき"), "甲〈AND記号〉乙〈平行記号〉丙のとき")
        self.assertEqual(provision.formula("scope∧甲∥:乙", "⊤"), "(:scope ∧ 甲) ∨ ::乙")

    def test_enumeration_preserves_nested_ambiguity(self):
        for quantifier, op, flag in (("いずれかに", "∥", "any-of"), ("すべてに", "∧", "all-of")):
            condition = f"次の各号の{quantifier}該当するとき"
            text = f"第一条　{condition}は、申請することができる。\n- 一　甲。\n- 二　乙。"
            c, = article(text)[0].claims
            self.assertIn(flag, c.flags)
            self.assertEqual(c.guard, "甲" + op + "乙")
            nested, = article(text + "\n  - イ　内訳。")[0].claims
            self.assertNotIn(flag, nested.flags)
            self.assertEqual(nested.guard, condition)

    def test_nested_punctuation_and_unicode_offsets(self):
        raw = "第一条　𠮷は、「甲（例。乙は、丙。）をいう。」とする。次条を準用する。"
        a, b = article(raw)[0].claims
        self.assertEqual((a.actor, a.effect), ("𠮷", "「甲（例。乙は、丙。）をいう。」とする"))
        self.assertEqual(raw[a.start:a.end], "𠮷は、「甲（例。乙は、丙。）をいう。」とする。")
        self.assertEqual(a.end, b.start)
        self.assertEqual(raw[b.start:b.end], "次条を準用する。")
        self.assertIn("reference", b.flags)

    def test_malformed_or_long_text_is_not_a_rule(self):
        for text in ("「違反してはならない。", "甲』をいう。", "（甲」）とする。"):
            claims = article(text)[0].claims
            self.assertTrue(claims)
            for claim in claims:
                self.assertEqual(claim.mode, "opaque")
                self.assertIn("unbalanced", claim.flags)
        c, = article("甲" * 8193 + "とする。")[0].claims
        self.assertEqual(c.mode, "opaque")
        self.assertIn("unresolved", c.flags)


class PublishedCorpus(unittest.TestCase):
    def cli(self, *args, success=True):
        proc = subprocess.run([sys.executable, "-B", str(ROOT / "tools/provision.py"), *args],
                              capture_output=True, cwd=ROOT)
        if success:
            self.assertEqual(proc.returncode, 0, proc.stderr.decode())
        else:
            self.assertNotEqual(proc.returncode, 0)
            self.assertEqual(proc.stdout, b"")
        return proc.stdout

    def test_real_source_and_candidate_roundtrip(self):
        for number, blob in (("5", "e46cdd54fe0122bfbe974f33cf1b6efe3593781f"),
                             ("715", "74cdc4ae2b6621df48c68c519e4384788ce0e382")):
            with self.subTest(article=number):
                args = ("民法", "--article", number)
                raw = self.cli(*args, "--tsv")
                name = f"art-{number.zfill(3)}.md"
                header = f"D\t129AC0000000089\t{name}\t{blob}\tarticle\n"
                self.assertTrue(raw.startswith(header.encode()))
                rows = [s.split("\t") for s in raw.decode().split("\n") if s]
                source = "".join(r[3] + "\n" for r in rows if r[0] == "L")
                body = source.encode()
                self.assertEqual(hashlib.sha1(f"blob {len(body)}\0".encode() + body).hexdigest(), blob)
                encoded = [header]
                for line in clauses.structure("article", name, source):
                    encoded.append(f"L\t{line.role}\t{line.parent}\t{line.raw}\n")
                    encoded.extend(c.row() for c in line.claims)
                self.assertEqual("".join(encoded).encode(), raw)
                duty, exception, *_ = [r for r in rows if r[0] == "R"]
                self.assertEqual((duty[1], exception[1]), ("duty", "exclusion"))
                self.assertEqual(duty[6], exception[5])
                if number == "5":
                    self.assertEqual(duty[5], "未成年者が法律行為をするに")
                    self.assertIn("義務を免れる", duty[6])
                else:
                    self.assertEqual(duty[6].count("∥"), 1)
                    self.assertIn("相当の注意", duty[6])
                lean = self.cli(*args, "--lean").decode()
                self.assertTrue(lean.startswith("import RoppoLean.Corpus\n"))
                match = re.search(r'^  RoppoLean\.Corpus\.parse (".*")$', lean, re.M)
                self.assertIsNotNone(match)
                self.assertEqual(ast.literal_eval(match[1]).encode(), raw)

    def test_pretty_and_supplement_by_path(self):
        text = self.cli("129AC0000000089", "--article", "715").decode()
        self.assertIn("ある事業のために他人を使用する者", text)
        self.assertIn("scope ∧", text)
        self.assertIn(" ∨ ", text)
        raw = self.cli("act/1947/049", "--file", "suppl/original.md", "--tsv")
        self.assertTrue(raw.startswith(b"D\t322AC0000000049\tsuppl/original.md\t"))
        self.assertEqual(raw.count(b"\nD\t"), 0)

    def test_law_across_shards(self):
        blocks = list(table("blocks"))
        key = next(a["last_id"] for a, b in zip(blocks, blocks[1:])
                   if a["last_id"] == b["first_id"])
        docs = [r.split(b"\t") for r in provision.records(key) if r.startswith(b"D\t")]
        self.assertEqual({r[1] for r in docs}, {key.encode()})
        paths = [r[2] for r in docs]
        self.assertEqual(paths, sorted(set(paths)))
        self.assertEqual(len(paths), int(find(key)[0]["text_files"]))

    def test_machine_output_is_empty_on_error(self):
        for args in [("民法", "--file", "../laws.tsv"), ("民法", "--file", "/etc/hosts"),
                     ("民法", "--article", "0"), ("民法", "--article", "999999"), ("法",)]:
            with self.subTest(args=args):
                self.cli(*args, "--tsv", success=False)


if __name__ == "__main__":
    unittest.main()
