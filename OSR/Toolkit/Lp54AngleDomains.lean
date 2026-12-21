module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C5.S5_3_2.Stated
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def lp54AngleDomains_Active {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g ∈ r.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

def lp54AngleDomains_sample {K : Type} [OfNat K 2] [One K] [Zero K] (s : String) : K :=
  if s="c" then 2 else if s="a" ∨ s="u" then 1 else 0

def weighted (s : String) : ℝ :=
  if s="n" then -1 else if s="p" then 2 else if s="a" ∨ s="c" then 1 else 0

theorem lp54AngleDomains_iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

theorem realSamples (r : CRule) (hr : r=Rubi.S5_3_6.rule78 ∨ r=Rubi.S5_3_7.rule12 ∨ r=Rubi.S7_3_6.rule88 ∨ r=Rubi.S7_3_7.rule12) :
    lp54AngleDomains_Active .real r := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using lp54AngleDomains_iv (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using lp54AngleDomains_iv 0
  rcases hr with h|h|h|h <;> subst r <;> refine ⟨lp54AngleDomains_sample, ?_, ?_, ?_⟩ <;>
    first | (filter_upwards with z; norm_num [Rubi.S5_3_6.rule78,Rubi.S5_3_7.rule12,Rubi.S7_3_6.rule88,Rubi.S7_3_7.rule12,Defined,eval,lp54AngleDomains_sample,Interp.real,neg,zero])
          | norm_num [Rubi.S5_3_6.rule78,Rubi.S5_3_7.rule12,Rubi.S7_3_6.rule88,Rubi.S7_3_7.rule12,Defined,eval,lp54AngleDomains_sample,Interp.real,neg,zero]

theorem cotExp_active : lp54AngleDomains_Active .real Rubi.S5_3_6.rule78 := realSamples _ (by simp)

theorem cotPower_active : lp54AngleDomains_Active .real Rubi.S5_3_7.rule12 := realSamples _ (by simp)

theorem cothExp_active : lp54AngleDomains_Active .real Rubi.S7_3_6.rule88 := realSamples _ (by simp)

theorem cothPower_active : lp54AngleDomains_Active .real Rubi.S7_3_7.rule12 := realSamples _ (by simp)

theorem cotWeighted_active : lp54AngleDomains_Active .real Rubi.S5_3_2.rule16 := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using lp54AngleDomains_iv (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using lp54AngleDomains_iv 0
  have two : intValue? (2:ℝ)=some 2 := by simpa using lp54AngleDomains_iv 2
  refine ⟨weighted,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_2.rule16,weighted,Cond.Holds,Defined,eval,Interp.real,two,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with z hz
    norm_num [Rubi.S5_3_2.rule16,weighted,Defined,eval,Interp.real,neg,zero,two,hz]
  · norm_num [Rubi.S5_3_2.rule16,weighted,eval,Interp.real,neg,zero,two]

noncomputable def _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (z : ℝ) : ℝ := if z = 0 then Real.pi/2 else Real.arctan z⁻¹

noncomputable def _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual (y c : ℝ) : Option ℝ :=
  if c=0 then none else some (Real.arctan (y/c))

/-- Classify the native real argument rewrite on all nonzero input denominators. -/
theorem native_domain_iff (c : ℝ) :
    (∀ y : ℝ, y≠0 → _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual y c = some (_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (c/y))) ↔ c≠0 := by
  constructor
  · intro all hc
    subst c
    have := all 1 one_ne_zero
    simp [_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual] at this
  · intro hc y hy
    simp [_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual,_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot,hc,div_ne_zero hc hy,inv_div]

theorem native_zero_boundary :
    _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (0/1) = Real.pi/2 ∧ _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual 1 0 = none := by simp [_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot,_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual]

theorem native_chart (a b c y : ℝ) (hc : c ≠ 0) (hy : a+b*y ≠ 0) :
    _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (c/(a+b*y)) = Real.arctan (a/c+b*y/c) := by
  simp [_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot,div_ne_zero hc hy, inv_div, add_div]

end

end OSR.Toolkit
