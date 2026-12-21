module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp50HyperAngleExp
public import OSR.Toolkit.LocalSimp.Lp50HyperRefutations
public import OSR.Toolkit.Lp40HyperIdentities
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section7

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_6

section
attribute [local simp] _root_.OSR.Toolkit.lp50HyperAngleExp_iN2 _root_.OSR.Toolkit.lp50HyperAngleExp_iN1 _root_.OSR.Toolkit.lp50HyperAngleExp_i2 _root_.OSR.Toolkit.lp50HyperAngleExp_i1 _root_.OSR.Toolkit.lp50HyperAngleExp_i0
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem splitValue {a c d n t : ℝ} (p k : ℤ)
    (he : n*2⁻¹=(k:ℝ)) (ee:d= -a^2*c) (lo:-1<a*t) (hi:a*t<1) :
    (c+d*t^2)^p*Real.exp (n*Real.artanh (a*t)) =
    c^p*((1+ -(a*t))^(p-k)*(1+a*t)^(p+k)) := by
  have P : 0<1+a*t := by linarith
  have M : 0<1-a*t := by linarith
  have Q : c+d*t^2=c*((1-a*t)*(1+a*t)) := by rw [ee];ring
  rw [Toolkit.evenExpArtanh he lo hi,Q,mul_zpow,mul_zpow]
  rw [←sub_eq_add_neg,zpow_sub₀ M.ne',zpow_add₀ P.ne']
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.notNegHalf _root_.OSR.Toolkit.notNegHalfDiv _root_.OSR.Toolkit.notHalf _root_.OSR.Toolkit.notHalfDiv _root_.OSR.Toolkit.lp50HyperRefutations_iN2 _root_.OSR.Toolkit.lp50HyperRefutations_iN1 _root_.OSR.Toolkit.lp50HyperRefutations_i2 _root_.OSR.Toolkit.lp50HyperRefutations_i1 _root_.OSR.Toolkit.lp50HyperRefutations_i0
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def oddAt (k:String) : ℝ := if k="c" ∨ k="n" then 1 else 0

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem _root_.OSR.Rubi.Section7.ArtanhExp.real : Toolkit.ArtanhExp Interp.real PowerExt.real where
  int u q h := by
    obtain ⟨h1, h2, -, -, h5⟩ := Toolkit.artanh_parts h
    exact ⟨Or.inl h1, Or.inl h2, h5 q⟩
  odd u q h := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.artanh_parts h
    refine ⟨Or.inl h1, Or.inl h2, ⟨(intValue?_eq _ _).2 (by norm_num), h3.le⟩,
      (Real.sqrt_pos.2 h3).ne', ?_⟩
    show Real.exp ((2 * q + 1) * _) = (1 + u) ^ (q + 1) * ((1 + -u) ^ q * √(1 + -(u ^ 2)))⁻¹
    rw [show 2 * q + 1 = 2 * (q + 2⁻¹) by ring, h5, h4, Real.sqrt_mul h1.le, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, show q + 1 = (q + 2⁻¹) + 1 / 2 by ring, Real.rpow_add h1 (q + 2⁻¹),
      show q + (2 : ℝ)⁻¹ = q + 1 / 2 by norm_num, Real.rpow_add h2]
    have := (Real.rpow_pos_of_pos h1 (1 / 2)).ne'
    field_simp
  split c u p q h hd := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.artanh_parts h
    have h6 := PowerAlg.real.mul_base (1 + -(u ^ 2)) c p (Or.inr h3) (by rw [mul_comm]; exact hd)
    have hc : PowerExt.real.powDefined c p := by
      rcases hd with hd | ⟨hd, k, hk⟩
      · exact Or.inl ((pos_iff_pos_of_mul_pos hd).2 h3)
      · exact Or.inr ⟨left_ne_zero_of_mul hd, k, hk⟩
    refine ⟨Or.inl h2, Or.inl h1, hc, ?_⟩
    rw [mul_comm c, (h6 hc).2]
    show (1 + -(u ^ 2)) ^ p * c ^ p * Real.exp _ =
      c ^ p * ((1 + -u) ^ (p + -q) * (1 + u) ^ (p + q))
    rw [h5, h4, Real.mul_rpow h1.le h2.le, Real.rpow_add h1, Real.rpow_add h2, Real.rpow_neg h2.le]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem lt_r (u v : ℝ) : Interp.real.lt u v ↔ u < v := Iff.rfl

theorem mul_pw {c w p : ℝ} (hc : (∃ k : ℤ, p = k) ∨ 0 < c) (hw : 0 < w) :
    (c * w) ^ p = c ^ p * w ^ p := by
  rcases hc with ⟨k, rfl⟩ | hc
  · simp only [Real.rpow_intCast, mul_zpow]
  · exact Real.mul_rpow hc.le hw.le

end

end OSR.Rubi.S7_3_6
