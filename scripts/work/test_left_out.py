#!/usr/bin/env python3
"""Tests of the check of the points left out: `python3 scripts/work/test_left_out.py`."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import state_rubi_rules as generator  # noqa: E402

RULE = """
def rule1 : CRule where
  id := "integration.r1"; legacyId := some "rubi:s:1"
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := [{cut}]
  priority := 1

/-- The heads. -/
def rule1.heads : List OSR.HeadSem := []

def rule1_more : CRule where
  id := "integration.r1_more"; legacyId := some "rubi:s:1"
  conditions := []
  priority := 2
"""
CUT = ("app2", "mul", ("var", "c"), ("var", "x"))


class LeftOut(unittest.TestCase):
    def differences(self, text: str, **tables) -> list[str]:
        return generator.left_out_differences(
            generator.stated_left_out([text]), {"rubi:s:1": tables} if tables else {})

    def test_same_cut(self):
        text = RULE.format(cut=generator.lean_expr(CUT))
        self.assertEqual(self.differences(text, off_cut_complex=[CUT]), [])

    def test_changed_cut_is_reported(self):
        text = RULE.format(cut='(.app2 .mul (.var "d") (.var "x"))')
        self.assertEqual(len(self.differences(text, off_cut_complex=[CUT])), 1)

    def test_cut_missing_in_the_table_is_reported(self):
        text = RULE.format(cut=generator.lean_expr(CUT))
        self.assertEqual(len(self.differences(text)), 1)

    def test_cut_over_the_other_domain_is_reported(self):
        text = RULE.format(cut=generator.lean_expr(CUT))
        self.assertEqual(len(self.differences(text, off_cut_real=[CUT])), 2)

    def test_excluded_points_missing_in_the_file_are_reported(self):
        text = RULE.format(cut=generator.lean_expr(CUT))
        self.assertEqual(len(self.differences(text, off_cut_complex=[CUT], excluded=[CUT])), 1)

    def test_rule_not_stated_is_reported(self):
        self.assertEqual(len(self.differences("", off_cut_complex=[CUT])), 1)


if __name__ == "__main__":
    unittest.main()
