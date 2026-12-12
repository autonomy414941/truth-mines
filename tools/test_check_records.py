import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_records import problems, question_problems  # noqa: E402

SCRIPT = Path(__file__).resolve().parent / "check_records.py"


class QuestionTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.file = self.root / "Questions.lean"

    def test_accepts_open_questions_with_search_keys(self) -> None:
        self.file.write_text(
            '@[open_question, search_keys "source"]\n'
            "def Q : Prop := True\n\n"
            '@[open_question, search_keys "another source"]\n'
            "abbrev R : Prop := True\n",
            encoding="utf-8",
        )
        self.assertEqual(question_problems(self.file), [])

    def test_reports_open_questions_without_search_keys(self) -> None:
        self.file.write_text(
            "@[open_question]\ndef Q : Prop := True\n\n"
            "@[open_question]\nabbrev R : Prop := True\n",
            encoding="utf-8",
        )
        found = question_problems(self.file)
        self.assertEqual(len(found), 2)
        self.assertIn("open question Q has no search_keys", found[0])
        self.assertIn("open question R has no search_keys", found[1])

    def test_problems_scans_truth_mines_recursively(self) -> None:
        self.assertEqual(problems(self.root), [])

        nested = self.root / "TruthMines" / "Sample" / "Questions.lean"
        nested.parent.mkdir(parents=True)
        nested.write_text("@[open_question]\ndef MissingKey : Prop := True\n", encoding="utf-8")

        (found,) = problems(self.root)
        self.assertIn("MissingKey", found)
        self.assertIn("Questions.lean", found)

        nested.write_text(
            '@[open_question, search_keys "known source"]\ndef MissingKey : Prop := True\n',
            encoding="utf-8",
        )
        self.assertEqual(problems(self.root), [])

    def test_cli_exit_code_reflects_open_question_completeness(self) -> None:
        nested = self.root / "TruthMines" / "Sample" / "Questions.lean"
        nested.parent.mkdir(parents=True)
        nested.write_text(
            '@[open_question, search_keys "known source"]\ndef Q : Prop := True\n',
            encoding="utf-8",
        )
        ok = subprocess.run(
            [sys.executable, "-E", "-B", str(SCRIPT)],
            cwd=self.root,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        nested.write_text("@[open_question]\ndef Q : Prop := True\n", encoding="utf-8")
        bad = subprocess.run(
            [sys.executable, "-E", "-B", str(SCRIPT)],
            cwd=self.root,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
        self.assertIn("open question Q has no search_keys", bad.stdout)


if __name__ == "__main__":
    unittest.main()
