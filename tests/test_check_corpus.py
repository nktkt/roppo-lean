"""Small, offline fixtures for the corpus audit. One law crosses a shard boundary."""
import hashlib
import io
import lzma
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import check_corpus as check


class CorpusCheck(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.data = Path(tmp.name)
        (self.data / "corpus").mkdir()
        key = "321CONSTITUTION"
        article, title = "甲乙", "題名"
        files = {path: check.object_id("blob", (raw + "\n").encode()).hex()
                 for path, raw in (("art-001.md", article), ("title.md", title), ("README.md", "R"))}
        self.laws = {key: check.Law(check.tree_id(files), 2, {"article": 1},
                                   {"README.md": files["README.md"]})}
        self.parts = [
            (f"D\t{key}\tart-001.md\t{files['art-001.md']}\tarticle\n"
             "L\tarticle\t0\t甲乙\n"
             "R\tduty\t0\t1\t人\t条件\t例外\t甲\tcase,exception\n"
             "R\topaque\t1\t2\t\t\t\t乙\tunresolved\n").encode(),
            (f"D\t{key}\ttitle.md\t{files['title.md']}\tother\nL\tmeta\t0\t題名\n").encode(),
        ]
        self.header = "\t".join(check.BLOCK_FIELDS) + "\n"
        self.manifest = []
        for i, part in enumerate(self.parts):
            name = f"block-{i:03d}.tsv.xz"
            (self.data / "corpus" / name).write_bytes(lzma.compress(part, preset=0))
            self.manifest.append([name, key, key, "1", "1", "2" if i == 0 else "0",
                                  hashlib.sha256(part).hexdigest()])
        self.save_manifest()
        self.report = {
            "commit": check.PIN, "format": 1,
            "documents": {"article": 1, "other": 1}, "lines": {"article": 1, "meta": 1},
            "modes": {"duty": 1, "opaque": 1}, "clauses_by_kind": {"article": 2},
            "features": {"topic": 1, "condition": 1, "exception": 1},
            "flags": {"case": 1, "exception": 1, "unresolved": 1},
            "document_status": {"mixed": 1, "structure_only": 1},
            "main_status": {"mixed": 1}, "opaque_by_kind": {"article": 1},
            "total_documents": 2, "total_lines": 2, "total_clauses": 2,
        }

    def save_manifest(self):
        text = self.header + "".join("\t".join(fields) + "\n" for fields in self.manifest)
        (self.data / "blocks.tsv").write_text(text, encoding="utf-8")

    def run_check(self, stdin=None, report=None):
        with patch.multiple(check, LAW_COUNT=1, DOC_COUNT=2):
            return check.verify(check.archive_rows(self.data, stdin), self.laws,
                                self.report if report is None else report)

    def test_archive_and_stdin(self):
        self.assertEqual(self.run_check(), self.run_check(io.BytesIO(b"".join(self.parts))))
        with self.assertRaisesRegex(ValueError, "trailing"):
            self.run_check(io.BytesIO(b"".join(self.parts) + b"x"))

    def test_changed_block_metadata(self):
        for field, value, message in [(1, "111AC0000000001", "law ID"), (2, "999AC0000000001", "law ID"),
                                       (6, "a" * 64, "SHA-256")]:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, message):
                self.manifest[0][field], old = value, self.manifest[0][field]
                self.save_manifest()
                self.manifest[0][field] = old
                self.run_check()
        self.manifest[0][4:6] = ["2", "1"]  # Keep total row count unchanged.
        self.save_manifest()
        with self.assertRaisesRegex(ValueError, "count mismatch"):
            self.run_check()

    def test_missing_last_block(self):
        (self.data / "corpus" / self.manifest[-1][0]).unlink()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.run_check()

    def test_semantic_change_with_unchanged_source(self):
        forged = b"".join(self.parts).replace(b"duty", b"ban")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.run_check(io.BytesIO(forged))

    def test_recomputed_summary(self):
        for field in self.report:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, field):
                self.run_check(report={**self.report, field: None})

    def test_malformed_line(self):
        good = b"".join(self.parts).decode()
        for before, after in [("opaque\t1", "opaque\t0"), ("article\t0", "article\t1"),
                              ("art-001", "../art-001"), ("甲乙", "甲丙")]:
            with self.subTest(before=before), patch.multiple(check, LAW_COUNT=1, DOC_COUNT=2):
                with self.assertRaises(ValueError):
                    check.verify(io.StringIO(good.replace(before, after)), self.laws)


if __name__ == "__main__":
    unittest.main()
