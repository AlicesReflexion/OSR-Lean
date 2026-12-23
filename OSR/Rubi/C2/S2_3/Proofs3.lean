module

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
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.WeakerConditions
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

theorem OSR.Rubi.S2_3.rule65_fractional_complex : OSR.Rubi.S2_3.rule65.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_3.rule65_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule65, OSR.Rubi.S2_3.rule65_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule65_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_3.rule65_fractional_real : OSR.Rubi.S2_3.rule65.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_3.rule65_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule65, OSR.Rubi.S2_3.rule65_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule65_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 2.3 #99, with b^2 - 4 a c ≥ 0. -/
def rule72_nondegenerate : CRule where
  id := "integration.rubi_2_3_r99_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "a", "b", "F", "u0", "u1", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 203380
  description := "RUBI 2.3 #99"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:99" "2 Exponentials/2.3 Miscellaneous exponentials.m#99"

theorem rule72_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule72_nondegenerate.conditions rule72_nondegenerate.body rule72_nondegenerate.result rule72_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule72_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hg2⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H10 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, ⟨(L.root_of_nonneg _ Hg2), H8⟩, hn4⟩, hp1.1, ⟨(L.root_of_nonneg _ Hg2), H8⟩,
      hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg2), (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩,
      (L.root_of_nonneg _ Hg2), (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg2)
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule72_nondegenerate_fractional_real : rule72_nondegenerate.HoldsF .real := rule72_nondegenerate_linear Laws.real

theorem rule72_nondegenerate_fractional_complex : rule72_nondegenerate.HoldsF .complex := rule72_nondegenerate_linear Laws.complex

/-- RUBI 2.3 #100, with b^2 - 4 a c ≥ 0. -/
def rule73_nondegenerate : CRule where
  id := "integration.rubi_2_3_r100_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:100"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "F", "u0", "u1", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 203381
  description := "RUBI 2.3 #100"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:100" "2 Exponentials/2.3 Miscellaneous exponentials.m#100"

theorem rule73_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule73_nondegenerate.conditions rule73_nondegenerate.body rule73_nondegenerate.result rule73_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule73_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "F" = F, env "u0" = u0, env "u1" = u1,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hg2⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H11 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, H8⟩, ⟨(L.root_of_nonneg _ Hg2), H8⟩, hn4⟩, ⟨hp1.1, H8⟩,
      ⟨(L.root_of_nonneg _ Hg2), H8⟩, hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg2),
      (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩, (L.root_of_nonneg _ Hg2),
      (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg2)
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule73_nondegenerate_fractional_real : rule73_nondegenerate.HoldsF .real := rule73_nondegenerate_linear Laws.real

theorem rule73_nondegenerate_fractional_complex : rule73_nondegenerate.HoldsF .complex := rule73_nondegenerate_linear Laws.complex

/-- RUBI 2.3 #101, with b^2 - 4 a c ≥ 0. -/
def rule74_nondegenerate : CRule where
  id := "integration.rubi_2_3_r101_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "i")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "i")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "h", "i", "F", "u0", "u1", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 203382
  description := "RUBI 2.3 #101"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:101" "2 Exponentials/2.3 Miscellaneous exponentials.m#101"

theorem rule74_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule74_nondegenerate.conditions rule74_nondegenerate.body rule74_nondegenerate.result rule74_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule74_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "h" = h, env "i" = i, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, Hg2⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H13 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, ⟨(L.root_of_nonneg _ Hg2), H10⟩, hn4⟩, hp1.1, ⟨(L.root_of_nonneg _ Hg2), H10⟩,
      hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg2), (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩,
      (L.root_of_nonneg _ Hg2), (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg2)
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule74_nondegenerate_fractional_real : rule74_nondegenerate.HoldsF .real := rule74_nondegenerate_linear Laws.real

theorem rule74_nondegenerate_fractional_complex : rule74_nondegenerate.HoldsF .complex := rule74_nondegenerate_linear Laws.complex

theorem rule76_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule76.conditions rule76.body rule76.result rule76.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule76, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "F" = F, env "v0" = v0, env "v1" = v1, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := F) (e := -1 * (v0 + v1 * x)) (r := (P.pow F (v0 + v1
      * x))⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := F) (e := 2 * (v0 + v1 * x)) (r := P.pow F (v0 + v1 * x) ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H9 ⊢
  have hx1 : P.pow F (v0 + v1 * x) ≠ 0 := (L.pow_ne H7)
  have hn1 : P.pow F (v0 + v1 * x) ^ 2 * b + P.pow F (v0 + v1 * x) * a + c ≠ 0 := fun h => H9 (by
    rw [show a + b * P.pow F (v0 + v1 * x) + c * (P.pow F (v0 + v1 * x))⁻¹ = (P.pow F (v0 + v1
        * x) ^ 2 * b + P.pow F (v0 + v1 * x) * a + c) * (1 / P.pow F (v0 + v1
        * x)) by (generalize P.pow F (v0 + v1 * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn2 : c + a * P.pow F (v0 + v1 * x) + b * P.pow F (v0 + v1
      * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨H6, H7⟩, ⟨H7, hp2.1⟩, hn2⟩, ?_⟩
  generalize P.pow F (v0 + v1 * x) = X1 at *
  generalize I.ext.fn "u" [x] = X2 at *
  generalize eD1 : c + a * X1 + b * X1 ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule76_v2fractional_real : CRule.HoldsFX rule76.heads rule76 .real :=
  ⟨by simp [Supported, rule76.heads], fun E _ => rule76_linear (Laws.realWith E)⟩

theorem rule76_v2fractional_complex : CRule.HoldsFX rule76.heads rule76 .complex :=
  ⟨by simp [Supported, rule76.heads], fun E _ => rule76_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule70_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  refine L.reduction_exp (derivative% rule70) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule70, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "n" = n,
      env "b" = b, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := a * P.pow x n + b * P.pow F (e * (c + d
      * x))) (e := p + 1) (r := P.pow (a * P.pow x n + b * P.pow F (e * (c + d * x))) p * (a
      * P.pow x n + b * P.pow F (e * (c + d * x)))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a * P.pow x n + b * P.pow F (e * (c + d
      * x))) (e := p + 1 + -1) (r := P.pow (a * P.pow x n + b * P.pow F (e * (c + d
      * x))) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2]
  have hn1 : d * e ≠ 0 := by
    rw [show d * e = d * e by ring]
    exact mul_ne_zero (H3) (H2)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * e) (d * e) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H8))
  have hn3 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn4 : b * d * e * (p + 1) * I.ln F ≠ 0 := by
    rw [show b * d * e * (p + 1) * I.ln F = b * d * e * I.ln F * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H3)) (H2)) (hn2)) (hn3)
  have hn5 : b * d * e * I.ln F ≠ 0 := by
    rw [show b * d * e * I.ln F = b * d * e * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H3)) (H2)) (hn2)
  refine ⟨⟨hp2.1, ⟨H10, H9⟩, H12⟩, ⟨⟨⟨⟨⟨H10, H9⟩, hp3.1⟩, hb1, hn4⟩, hb1, hn5⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow F (e * (c + d * x)) = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule70_fractional_real : rule70.HoldsF .real := rule70_reduction Laws.real (.real .none)

theorem rule70_fractional_complex : rule70.HoldsF .complex := rule70_reduction Laws.complex
    (.complex .none)

theorem rule71_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule71.conditions rule71.body rule71.result rule71.integrals := by
  refine L.reduction_exp (derivative% rule71) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule71, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "m" = m, env "F" = F, env "e" = e, env "c" = c, env "d" = d, env "a" = a,
      env "n" = n, env "b" = b, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift₂ (v := x) (e := m + n + -1 * 1) (r := P.pow x m * P.pow x n
      * x⁻¹) 1 1 (-1) H10 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x n + b * P.pow F (e * (c + d
      * x))) (e := p + 1) (r := P.pow (a * P.pow x n + b * P.pow F (e * (c + d * x))) p * (a
      * P.pow x n + b * P.pow F (e * (c + d * x)))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x n + b * P.pow F (e * (c + d
      * x))) (e := p + 1 + -1) (r := P.pow (a * P.pow x n + b * P.pow F (e * (c + d
      * x))) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : d * e ≠ 0 := by
    rw [show d * e = d * e by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * e) (d * e) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.2) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H9))
  have hn3 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn4 : b * d * e * (p + 1) * I.ln F ≠ 0 := by
    rw [show b * d * e * (p + 1) * I.ln F = b * d * e * I.ln F * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H7) (H4)) (H3)) (hn2)) (hn3)
  have hn5 : b * d * e * I.ln F ≠ 0 := by
    rw [show b * d * e * I.ln F = b * d * e * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H7) (H4)) (H3)) (hn2)
  refine ⟨⟨⟨hp3.1, ⟨H12, H11⟩, H14⟩, hp4.1, ⟨H12, H11⟩, hp5.1⟩, ⟨⟨⟨⟨⟨H10, ⟨H12, H11⟩, hp5.1⟩, hb1,
      hn4⟩, hb1, hn5⟩, hb1, hn4⟩, ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun h => absurd h (by decide),
      ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow F (e * (c + d * x)) = X3 at *
  generalize P.pow (a * X2 + b * X3) p = X4 at *
  generalize I.ln F = X5 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule71_fractional_real : rule71.HoldsF .real := rule71_reduction Laws.real (.real .none)

theorem rule71_fractional_complex : rule71.HoldsF .complex := rule71_reduction Laws.complex
    (.complex .none)

end

end OSR.Rubi.S2_3
