module

public import OSR.Rubi.C4.S4_1_3_1.ProofsLocallyConstantFactor
public import OSR.Toolkit.NoCommonDomain

@[expose] public section

/-! # Rubi section 4.1.3.1: rules whose two sides have no common real domain -/

namespace OSR.Rubi.S4_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rule30_no_common_real_domain : rule30.NoCommonRealDomain rule30.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have hA : w "A" = env "A" := by rw [hw "A" (by simp [rule30])]; simp [rule30]
  have hB : w "B" = env "B" := by rw [hw "B" (by simp [rule30])]; simp [rule30]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule30])]; simp [rule30]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rule30])]; simp [rule30]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rule30])]; simp [rule30]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rule30])]; simp [rule30]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rule30])]; simp [rule30]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule30])]; simp [rule30]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rule30] at hF hR hI
  simp only [DefinedF, evalF, hA, hB, hb, hc, hd, he, hf, hx, List.lookup, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR hI
  simp [Interp.real, Interp.withExt] at hF hR hI
  grind

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rule32_no_common_real_domain : rule32.NoCommonRealDomain rule32.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have hA : w "A" = env "A" := by rw [hw "A" (by simp [rule32])]; simp [rule32]
  have hB : w "B" = env "B" := by rw [hw "B" (by simp [rule32])]; simp [rule32]
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule32])]; simp [rule32]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule32])]; simp [rule32]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rule32])]; simp [rule32]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rule32])]; simp [rule32]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rule32])]; simp [rule32]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rule32])]; simp [rule32]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule32])]; simp [rule32]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rule32] at hF hR hI
  simp only [DefinedF, evalF, hA, hB, ha, hb, hc, hd, he, hf, hx, List.lookup, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR hI
  simp [Interp.real, Interp.withExt] at hF hR hI
  grind

end OSR.Rubi.S4_1_3_1
