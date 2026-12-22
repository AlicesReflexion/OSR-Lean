"""Proofs that need more than a new condition in the definition of the rule.

`EDITS`: the text to replace in a theorem, for counterexamples that stay valid but whose proof
listed the conditions one by one.  `BEFORE`: theorems about a rule without the new conditions that
other proofs use; they now speak about the rule's `Before` copy, which has the old conditions.
"""
from __future__ import annotations

import re

R = "OSR.Rubi."
HOLDS = "Cond.Holds, Defined, eval"
EDITS = {
    R + "S1_1_1_1.rule15_counterexample_real": [
        ("(by simp [rule15]) (-1)", f"(by simp [rule15, {HOLDS}, Interp.real]) (-1)")],
    R + "S1_1_1_1.rule15_counterexample_complex": [
        ("(by simp [rule15]) (-1)", f"(by simp [rule15, {HOLDS}, Interp.complex]) (-1)")],
    R + "S2_3.fails": [
        ("  obtain ⟨env,_,bad,src,_⟩ := (Toolkit.witnesses I E h1 he).1\n",
         "  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0\n"
         "  have base : E ≠ 1 := by\n"
         "    rintro rfl\n"
         "    simp [h1.2] at he\n"
         "  let env := Toolkit.lp49ExpSplitBoundary_sample E 1 0\n"
         "  have bad : ¬ Toolkit.g2.Holds I env := by\n"
         "    simpa [env,Cond.Holds,Toolkit.lp49ExpSplitBoundary_sample,Defined,eval,he.1,he.2] using Toolkit.noninteger I\n"
         "  have src : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env \"x\" z) Toolkit.Statements.lp49ExpSplit_input := by\n"
         "    filter_upwards with z\n"
         "    simp [env,Toolkit.lp49ExpSplitBoundary_sample,Defined,eval,h1.1,h1.2,zero]\n"),
        ("(by simp [rule83]) 0 src",
         f"(by simp [rule83,env,Toolkit.lp49ExpSplitBoundary_sample,{HOLDS},base]) 0 src")],
    R + "S3_5.fails": [
        ("  have dom :", "  have base : F ≠ 1 := by\n    rintro rfl\n    simp [h1.2] at logF\n  have dom :"),
        ("(by simp [rule41]) 0 dom",
         f"(by simp [rule41,Toolkit.lp49LogSwapBoundary_sample,{HOLDS},base]) 0 dom")],
    R + "S4_7_4.rule24_source_counterexample_real": [("rfl | rfl <;>", "rfl | rfl | rfl | rfl <;>")],
    R + "S4_7_4.rule25_source_counterexample_real": [("rfl | rfl <;>", "rfl | rfl | rfl | rfl <;>")],
    R + "S5_3_7.rule19_counterexample_real": [
        ("    subst c\n", ""),
        ("    norm_num [Cond.Holds", "    rcases hc with rfl | rfl | rfl <;> norm_num [Cond.Holds")],
}
BEFORE = {
    R + "S1_1_2_6.active": "rule7",
    R + "S6_1_12.r35_nonzeroB_real": "rule37",
    R + "S6_1_12.r36_nonzeroB_real": "rule38",
    R + "S6_1_12.r43_nonzeroB_real": "rule47",
    R + "S6_1_12.r44_nonzeroB_real": "rule48",
    R + "S6_1_12.r67_nonzeroB_real": "rule75",
    R + "S6_1_12.r68_nonzeroB_real": "rule76",
}


def edit(name: str, text: str) -> str:
    for old, new in EDITS.get(name, ()):
        if text.count(old) != 1:
            raise SystemExit(f"{name}: the text to repair is not there once: {old!r}")
        text = text.replace(old, new)
    return text


def before(name: str, text: str, conditions: str) -> str:
    """The theorem about the copy, with the copy in front of it."""
    rule = BEFORE[name]
    out = re.sub(rf"(?<![\w.]){rule}(?!\w)", rule + "Before", text)
    out = re.sub(rf"\[{rule}Before,", f"[{rule}Before, {rule},", out)
    return (f"/-- `{rule}` without the conditions `v ≠ 0` that its pattern implies. -/\n"
            f"def {rule}Before : CRule := {{ {rule} with conditions := {conditions} }}\n\n") + out
