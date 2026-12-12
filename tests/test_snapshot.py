import collections
import json
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from lookup import article_name, find, table
from quantities import integer, interval, matches
from snapshot import era_date, parse_clause, ROOT


class Extraction(unittest.TestCase):
    def test_explicit(self):
        s = "# 附　則　（平成一三年六月八日法律第四一号）\n\n（施行期日）\n\n第一条　この法律は、平成十四年四月一日から施行する。"
        self.assertEqual(parse_clause(s), ("法律", "fixed", ("heisei", 14, 4, 1, 20020401)))

    def test_publication(self):
        body = "この法律は、公布の日から施行する。"
        self.assertEqual(parse_clause("# 附　則\n" + body), ("法律", "publication", None))
        self.assertEqual(parse_clause("# 附　則　（令和元年五月二日法律第一号）\n" + body)[2][-1], 20190502)

    def test_do_not_drop_exceptions(self):
        basic = "# 附　則\nこの法律は、公布の日から施行する。"
        for more in ["ただし、例外とする。", "\n２　例外とする。", "\n- 一　別の日"]:
            self.assertIsNone(parse_clause(basic + more))
        self.assertIsNone(parse_clause(basic.replace("公布の日", "政令で定める日")))
        self.assertIsNone(parse_clause(basic.replace("附　則", "前　文")))

    def test_calendar(self):
        self.assertEqual(era_date("令和", "六", "二", "二十九")[-1], 20240229)
        for date in [("平成", "三一", "五", "一"), ("令和", "元", "四", "三十"),
                     ("令和", "五", "二", "二十九"), ("明治", "五", "一", "一")]:
            self.assertRaises(ValueError, era_date, *date)

    def test_quantities(self):
        self.assertEqual(integer("二億三千五百四十一万六千十"), 235416010)
        self.assertEqual(integer("千二百三十四"), 1234)
        self.assertEqual(integer("三〇〇"), 300)
        for bad in ["二百百", "万", "十億五兆", "一二十", ""]:
            self.assertRaises(ValueError, integer, bad)
        self.assertEqual(list(matches("一・五人以上 五年六月以下 一万円を超えない")), [])
        self.assertEqual(list(matches("条件\n満十八歳以上"))[0], (2, 2, "十八", "歳", "ge", 18))
        self.assertEqual(interval("lt", 0), (0, 0))
        self.assertEqual(interval("gt", 6), (7, None))

    def test_files(self):
        self.assertEqual(article_name("57-2"), "art-057-2.md")
        self.assertEqual(article_name("1003"), "art-1003.md")
        self.assertEqual(find("民法")[0]["law_id"], "129AC0000000089")


class Integrity(unittest.TestCase):
    def test_census(self):
        stats = json.loads((ROOT / "data/summary.json").read_text(encoding="utf-8"))
        laws = list(table("laws"))
        self.assertEqual(len(laws), 8999)
        self.assertEqual(len({r["law_id"] for r in laws}), stats["laws"])
        self.assertEqual(len({r["path"] for r in laws}), stats["laws"])
        self.assertEqual(sum(int(r["articles"]) for r in laws), stats["article_files"])
        self.assertEqual([r["law_id"] for r in laws if r["has_current"]=="0"],
                         ["424CO0000000016"])
        self.assertEqual(sum(int(r["future"]) for r in laws), 1321)
        batches = {}
        for law in laws:
            name = law["module"]
            if name not in batches:
                src = (ROOT / "RoppoLean/Generated" / (name+".lean")).read_text(encoding="utf-8")
                batches[name] = dict(re.findall(r"theorem latest_(\w+) : Latest 20261210 dates_\1 (\d+)", src))
            self.assertEqual(batches[name].pop(law["law_id"]), law["latest"])
        self.assertFalse(any(batches.values()))

    def test_links(self):
        summary = json.loads((ROOT / "data/summary.json").read_text(encoding="utf-8"))
        counts = collections.Counter()
        calendar = (ROOT / "RoppoLean/Generated/Calendar.lean").read_text(encoding="utf-8")
        groups = {name: set(re.findall(r"(\d{8})⟩", rows)) for name, rows in
                  re.findall(r"def (dates_\d+) : List DateRow := \[(.*?)\]", calendar, re.S)}
        for row in table("commencement"):
            counts[row["law_id"]] += 1
            if row["date"]:
                self.assertIn(row["date"], groups[row["batch"]])
            else:
                self.assertEqual(row["trigger"], "publication")
                self.assertFalse(row["batch"])
        laws = {r["law_id"]: int(r["matched_supplements"]) for r in table("laws")}
        self.assertEqual(dict(counts), {k:v for k,v in laws.items() if v})
        self.assertEqual(counts.total(), summary["matched_supplements"])
        bounds = (ROOT / "RoppoLean/Generated/Bounds.lean").read_text(encoding="utf-8")
        keys = set(re.findall(r"theorem (\w+) ", bounds))
        seen = set()
        for i, x in enumerate(table("thresholds"), 1):
            self.assertIn(x["law_id"], laws)
            self.assertEqual(integer(x["surface"]), int(x["bound"]))
            seen.add(x["op"]+"_"+x["bound"])
        self.assertEqual(seen, keys)
        self.assertEqual(i, summary["numeric_candidates"])

    def test_rule_index(self):
        rules = list(table("rules"))
        paths = {r["path"] for r in table("laws")}
        self.assertEqual(len({r["path"] for r in rules}), len(rules))
        self.assertTrue(all(r["path"].rsplit("/",1)[0] in paths for r in rules))
        self.assertEqual(len(rules), 192)
        self.assertEqual({r["path"] for r in rules if r["path"].startswith("constitution/")},
                         {f"constitution/1946/art-{i:03d}.md" for i in range(1,104)})
        sources = list(table("sources"))
        self.assertEqual({r["path"] for r in rules}, {r["path"] for r in sources})
        self.assertTrue(all(re.fullmatch("[a-f0-9]{40}", r["blob"]) for r in sources))
        names = {r["module"] for r in rules}
        self.assertEqual(names, {p.stem for p in (ROOT/"RoppoLean/Rules").glob("*.lean")})
        for name in names:
            source = (ROOT/"RoppoLean/Rules"/(name+".lean")).read_text(encoding="utf-8")
            for kind, column in [("theorem","theorems"), ("def","definitions")]:
                actual = set(re.findall(r"^"+kind+r" ([\w.]+)", source, re.M))
                listed = {x for r in rules if r["module"]==name for x in r[column].split(",")}
                self.assertEqual(actual, listed, name)

    def test_no_shortcuts(self):
        for path in (ROOT/"RoppoLean").rglob("*.lean"):
            self.assertNotRegex(path.read_text(encoding="utf-8"),
                                r"\b(?:sorry|admit|axiom|native_decide)\b", str(path))
