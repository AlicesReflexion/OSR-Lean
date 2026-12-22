module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Lemmas
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Syntax
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

def factor23 : Expr → Expr
  | .app2 .mul k _ => k
  | k => k

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rule65_nondegenerate : CRule where
  id := "integration.rubi_2_3_r54_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.pow (.var "G") (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.pow (.var "d") (.int (-1))))) (.var "h"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x"))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))))]
  independent := ["F", "G", "H", "a", "b", "c", "d", "e", "f", "g", "h", "r", "s", "t", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "p")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G")))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0)]
  priority := 3680
  description := "RUBI 2.3 #54"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:54" "2 Exponentials/2.3 Miscellaneous exponentials.m#54"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

theorem rule65_nondegenerate_real : rule65_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule65_nondegenerate.conditions rule65_nondegenerate.body rule65_nondegenerate.result rule65_nondegenerate.integrals
  refine antiderivRec_lin1_def (I := Interp.real) _ (rule65_nondegenerate.integrals[0]!.2) (factor23 rule65_nondegenerate.result) (by decide) ?_
  intro env hc t hF
  have gd := hc (.ne (.var "d") (.int 0)) (by simp [rule65_nondegenerate])
  simp [Cond.Holds, Defined, eval] at gd
  have gp := hc (.int (.var "p")) (by simp [rule65_nondegenerate])
  simp [Cond.Holds, Defined, eval] at gp
  obtain ⟨p,hp⟩ := gp
  have i0 : Interp.real.toInt? (0:ℝ) = some 0 := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hiG : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "h"*(env "f"+env "g"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rule65_nondegenerate, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.1.1
    exact ⟨k, (Interp.real.toInt?_eq _ _).mp hk⟩
  have hiF : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e"*(env "c"+env "d"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rule65_nondegenerate, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.2.1
    exact ⟨k, (Interp.real.toInt?_eq _ _).mp hk⟩
  have he : env "e" = 0 := (mul_eq_zero.mp (Toolkit.affine_flat Toolkit.one_le_norm_intCast_real hiF)).resolve_right gd
  have hh := Toolkit.affine_flat Toolkit.one_le_norm_intCast_real hiG
  have eg (w : ℝ) : env "h"*(env "f"+env "g"*w) = env "h"*env "f" := by
    linear_combination w*hh
  have coeff : (env "f" + -(env "c" * env "g" * (env "d")⁻¹)) * env "h" =
      env "h"*env "f" := by linear_combination -(env "c"/env "d")*hh
  obtain ⟨j,hj⟩ := hiG.self_of_nhds
  rw [eg] at hj
  have hj' := (Interp.real.toInt?_eq _ _).mpr hj
  have hd := hF.self_of_nhds
  trigSimp [rule65_nondegenerate, Defined, eval, he, hp, i0, im1, eg, hj'] at hd
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule65_nondegenerate, Defined, eval, factor23, im1, coeff, hj']
    tauto
  · filter_upwards [hF] with w hw
    trigSimp [rule65_nondegenerate, Defined, eval, he, hp, i0, im1, eg, hj', add_comm (env "a") (env "b")] at hw ⊢
    tauto
  · trigSimp [rule65_nondegenerate, eval, factor23, he, hp, i0, im1, eg, hj', coeff, add_comm (env "a") (env "b")]
    ring

theorem rule65_nondegenerate_complex : rule65_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule65_nondegenerate.conditions rule65_nondegenerate.body rule65_nondegenerate.result rule65_nondegenerate.integrals
  refine antiderivRec_lin1_def (I := Interp.complex) _ (rule65_nondegenerate.integrals[0]!.2) (factor23 rule65_nondegenerate.result) (by decide) ?_
  intro env hc t hF
  have gd := hc (.ne (.var "d") (.int 0)) (by simp [rule65_nondegenerate])
  simp [Cond.Holds, Defined, eval] at gd
  have gp := hc (.int (.var "p")) (by simp [rule65_nondegenerate])
  simp [Cond.Holds, Defined, eval] at gp
  obtain ⟨p,hp⟩ := gp
  have i0 : Interp.complex.toInt? (0:ℂ) = some 0 := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have im1 : Interp.complex.toInt? (-1:ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have hiG : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "h"*(env "f"+env "g"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rule65_nondegenerate, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.1.1
    exact ⟨k, (Interp.complex.toInt?_eq _ _).mp hk⟩
  have hiF : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e"*(env "c"+env "d"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rule65_nondegenerate, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.2.1
    exact ⟨k, (Interp.complex.toInt?_eq _ _).mp hk⟩
  have he : env "e" = 0 := (mul_eq_zero.mp (Toolkit.affine_flat Toolkit.one_le_norm_intCast_complex hiF)).resolve_right gd
  have hh := Toolkit.affine_flat Toolkit.one_le_norm_intCast_complex hiG
  have eg (w : ℂ) : env "h"*(env "f"+env "g"*w) = env "h"*env "f" := by
    linear_combination w*hh
  have coeff : (env "f" + -(env "c" * env "g" * (env "d")⁻¹)) * env "h" =
      env "h"*env "f" := by linear_combination -(env "c"/env "d")*hh
  obtain ⟨j,hj⟩ := hiG.self_of_nhds
  rw [eg] at hj
  have hj' := (Interp.complex.toInt?_eq _ _).mpr hj
  have hd := hF.self_of_nhds
  trigSimp [rule65_nondegenerate, Defined, eval, he, hp, i0, im1, eg, hj'] at hd
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule65_nondegenerate, Defined, eval, factor23, im1, coeff, hj']
    tauto
  · filter_upwards [hF] with w hw
    trigSimp [rule65_nondegenerate, Defined, eval, he, hp, i0, im1, eg, hj', add_comm (env "a") (env "b")] at hw ⊢
    tauto
  · trigSimp [rule65_nondegenerate, eval, factor23, he, hp, i0, im1, eg, hj', coeff, add_comm (env "a") (env "b")]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S2_3.rule36 _root_.OSR.Rubi.S2_3.rule37
  _root_.OSR.Rubi.S2_3.rule12_listRule11
  _root_.OSR.Rubi.S2_3.rule27_listRule23 _root_.OSR.Rubi.S2_3.rule28_listRule24 _root_.OSR.Rubi.S2_3.rule30
  _root_.OSR.Rubi.S2_3.rule39 _root_.OSR.Rubi.S2_3.rule41 _root_.OSR.Rubi.S2_3.rule65
  _root_.OSR.Rubi.S2_3.rule83
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #54: `G^(h (f + g x))` is absorbed when `d e p ln F + g h ln G = 0`. -/
theorem rubi23r54Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t →
      (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
        (I.lnDefined F ∧ ∀ p, P.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    AntiderivRecHoldsF I P "x" rule65_nondegenerate.conditions
      rule65_nondegenerate.body
      rule65_nondegenerate.result rule65_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule65_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "H" = H, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "p" = p, env "r" = r, env
    "s" = s, env "t" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hLF, hLG⟩, hr⟩, ⟨k, hk⟩, hd⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hG, hH⟩, hF, hA⟩ := hF
  obtain ⟨-, hY, hZ, -⟩ := (laws F).1 hLF
  have e1 (s : 𝕜) : P.pow F (-s) = (P.pow F s)⁻¹ := by simpa using hZ s (-1)
  have e2 (y : 𝕜) (hy : y ≠ 0) : b + a * y⁻¹ = (a + b * y) * y⁻¹ := by
    field_simp
    ring
  have hB (x : 𝕜) (h : P.powDefined (a + b * P.pow F (e * (c + d * x))) k) :
      P.powDefined (b + a * P.pow F (-(e * (c + d * x)))) k := by
    rw [e1, e2 _ (hY _)]
    exact K.int_defined _ k (mul_ne_zero (K.ne_zero _ _ h) (inv_ne_zero (hY _)))
  refine ⟨⟨hH, hF.mono fun x h => (laws F).2 _ h, hA.mono hB⟩, fun Φ h1 => ⟨⟨Or.inl hd, ?_⟩, ?_⟩⟩
  · rcases rigid G (fun v => h * (f + g * v)) t (by fun_prop) hG with h2 | h2
    · exact h2.2 _
    · have h3 : h * g = 0 := ((Toolkit.hasDerivAt_linear_of f g t).const_mul h).unique
        ((hasDerivAt_const t _).congr_of_eventuallyEq h2)
      have h4 : (f + -(c * g * d⁻¹)) * h = h * (f + g * t) := by
        linear_combination (-(c * d⁻¹) - t) * h3
      exact h4 ▸ hG.self_of_nhds
  · refine (h1.const_mul _).congr_deriv ?_
    have h5 : h * (f + g * t) = (f + -(c * g * d⁻¹)) * h + g * h * (c + d * t) * d⁻¹ := by
      field_simp
      ring
    have h6 : g * h * (c + d * t) * d⁻¹ * I.ln G = -(e * (c + d * t)) * k * I.ln F := by
      field_simp
      linear_combination (c + d * t) * hr
    rw [h5, ((laws F).1 hLF).2.2.2 G hLG _ _ _ h6, hZ, K.pow_int, K.pow_int, e1, e2 _ (hY _),
      mul_zpow]
    ring

theorem rule65_nondegenerate_fractional_real : rule65_nondegenerate.HoldsF .real :=
  rubi23r54Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_rigid real_laws

theorem rule65_nondegenerate_fractional_complex : rule65_nondegenerate.HoldsF .complex :=
  rubi23r54Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_rigid
    complex_laws

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #50: rewriting as the same integral. -/
theorem rubi23r50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions
      rule57.body rule57.result
      rule57.integrals := by
  intro env hcs t hF
  simp [rule57, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule57_fractional_real : rule57.HoldsF .real :=
  rubi23r50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule57_fractional_complex : rule57.HoldsF .complex :=
  rubi23r50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #55: rewriting as the same integral. -/
theorem rubi23r55_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule66.conditions
      rule66.body rule66.result
      rule66.integrals := by
  intro env hcs t hF
  simp [rule66, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "H" = H, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "p" = p, env
    "r" = r, env "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule66_fractional_real : rule66.HoldsF .real :=
  rubi23r55_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule66_fractional_complex : rule66.HoldsF .complex :=
  rubi23r55_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #62: rewriting as the same integral. -/
theorem rubi23r62_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule77.conditions
      rule77.body rule77.result
      rule77.integrals := by
  intro env _ t hF
  simp [rule77, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "g" = g, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule77_fractional_real : rule77.HoldsF .real :=
  rubi23r62_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule77_fractional_complex : rule77.HoldsF .complex :=
  rubi23r62_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule51_fractional_real : rule51.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule51_fractional_complex : rule51.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule60_fractional_real : rule60.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule60_fractional_complex : rule60.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule69_fractional_real : rule69.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule69_fractional_complex : rule69.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S2_3.rule65_complex : OSR.Rubi.S2_3.rule65.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S2_3.rule65_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule65, OSR.Rubi.S2_3.rule65_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule65_nondegenerate_complex

theorem OSR.Rubi.S2_3.rule65_fractional_complex : OSR.Rubi.S2_3.rule65.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_3.rule65_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule65, OSR.Rubi.S2_3.rule65_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule65_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_3.rule65_fractional_real : OSR.Rubi.S2_3.rule65.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_3.rule65_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule65, OSR.Rubi.S2_3.rule65_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule65_nondegenerate_fractional_real

theorem OSR.Rubi.S2_3.rule65_real : OSR.Rubi.S2_3.rule65.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S2_3.rule65_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule65, OSR.Rubi.S2_3.rule65_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule65_nondegenerate_real
