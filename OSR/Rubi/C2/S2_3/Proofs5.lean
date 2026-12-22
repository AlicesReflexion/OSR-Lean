module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Exponential
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #88: rewriting as the same integral. -/
theorem rubi23r88_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule110.conditions
      rule110.body rule110.result
      rule110.integrals := by
  intro env hcs t hF
  simp [rule110, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule110_fractional_real : rule110.HoldsF .real :=
  rubi23r88_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule110_fractional_complex : rule110.HoldsF .complex :=
  rubi23r88_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #89: rewriting as the same integral. -/
theorem rubi23r89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule111.conditions
      rule111.body rule111.result
      rule111.integrals := by
  intro env hcs t hF
  simp [rule111, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule111_fractional_real : rule111.HoldsF .real :=
  rubi23r89_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule111_fractional_complex : rule111.HoldsF .complex :=
  rubi23r89_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 2.3 #6: closed form. -/
theorem rubi23r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" listRule6.conditions
      listRule6.body listRule6.result := by
  intro env hcs t hF
  simp [listRule6, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ⟨hlf1, he2⟩, hn1⟩ := hcs
  have hv1 : e = -(-(f * h * (n + 1))) := by linear_combination he1
  subst hv1
  clear he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.ln (d * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.ln (d * v)) hd1.self_of_nhds
    (chain (f := fun v => d * v) (lc.ln _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.ln (d * t)) (n + 1) = P.pow (I.ln (d * t)) n * (I.ln (d * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 hp1
  generalize P.pow (I.ln (d * t)) (n + 1) = W1 at *
  generalize P.pow F (c * (a + b * t)) = W2 at *
  generalize P.pow (I.ln (d * t)) n = W3 at *
  generalize I.ln (d * t) = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem listRule6_fractional_real : listRule6.HoldsF .real :=
  rubi23r6_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real

/-- 2.3 #7: closed form. -/
theorem rubi23r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" listRule7.conditions
      listRule7.body listRule7.result := by
  intro env hcs t hF
  simp [listRule7, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ⟨hlf1, he2⟩, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.ln (d * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.ln (d * v)) hd2.self_of_nhds
    (chain (f := fun v => d * v) (lc.ln _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.ln (d * t)) (n + 1) = P.pow (I.ln (d * t)) n * (I.ln (d * t)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 hp1 hp2
  generalize P.pow (I.ln (d * t)) (n + 1) = W1 at *
  generalize P.pow F (c * (a + b * t)) = W2 at *
  generalize P.pow (I.ln (d * t)) n = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize I.ln (d * t) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem listRule7_fractional_real : listRule7.HoldsF .real :=
  rubi23r7_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

end OSR.Rubi.S2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule61_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule61.conditions listRule61.body listRule61.result listRule61.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule61, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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

theorem listRule61_v2fractional_real : CRule.HoldsFX listRule61.heads listRule61 .real :=
  ⟨by simp [Supported, listRule61.heads], fun E _ => listRule61_linear (Laws.realWith E)⟩

theorem listRule61_v2fractional_complex : CRule.HoldsFX listRule61.heads listRule61 .complex :=
  ⟨by simp [Supported, listRule61.heads], fun E _ => listRule61_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S2_3
