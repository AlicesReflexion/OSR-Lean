module

public import OSR.Rubi.C4.S4_1_2_1.ProofsLocallyConstantFactor
public import OSR.Toolkit.NoCommonDomain

@[expose] public section

/-! # Rubi section 4.1.2.1: rules whose two sides have no common real domain -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rule78_no_common_real_domain : rule78.NoCommonRealDomain rule78.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule78])]; simp [rule78]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rule78])]; simp [rule78]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rule78])]; simp [rule78]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rule78])]; simp [rule78]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rule78])]; simp [rule78]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule78])]; simp [rule78]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rule78] at hF hR hI
  simp only [DefinedF, evalF, hb, hc, hd, he, hf, hx, List.lookup, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR hI
  simp [Interp.real, Interp.withExt] at hF hR hI
  grind

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rule82_no_common_real_domain : rule82.NoCommonRealDomain rule82.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule82])]; simp [rule82]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule82])]; simp [rule82]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rule82])]; simp [rule82]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rule82])]; simp [rule82]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rule82])]; simp [rule82]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rule82])]; simp [rule82]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule82])]; simp [rule82]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rule82] at hF hR hI
  simp only [DefinedF, evalF, ha, hb, hc, hd, he, hf, hx, List.lookup, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR hI
  simp [Interp.real, Interp.withExt] at hF hR hI
  grind

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rule87_no_common_real_domain : rule87.NoCommonRealDomain rule87.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule87])]; simp [rule87]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule87])]; simp [rule87]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rule87])]; simp [rule87]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rule87])]; simp [rule87]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rule87])]; simp [rule87]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule87])]; simp [rule87]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rule87] at hF hR hI
  simp only [DefinedF, evalF, ha, hb, hd, he, hf, hx, List.lookup, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR hI
  simp [Interp.real, Interp.withExt] at hF hR hI
  grind

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rule89_no_common_real_domain : rule89.NoCommonRealDomain rule89.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule89])]; simp [rule89]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule89])]; simp [rule89]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rule89])]; simp [rule89]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rule89])]; simp [rule89]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rule89])]; simp [rule89]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rule89])]; simp [rule89]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule89])]; simp [rule89]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rule89] at hF hR hI
  simp only [DefinedF, evalF, ha, hb, hc, hd, he, hf, hx, List.lookup, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR hI
  simp [Interp.real, Interp.withExt] at hF hR hI
  grind

end OSR.Rubi.S4_1_2_1
