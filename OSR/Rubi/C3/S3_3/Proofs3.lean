module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3.Lemmas
public import OSR.Rubi.C3.S3_3.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_3

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_3_r46 with non-degeneracy conditions (numerically checked) -/
def rule56_nondegenerate : CRule where
  id := "integration.rubi_3_3_r46_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:46"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "l") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "l") (.int (-1))))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "j") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "i")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.var "x")) (.pow (.var "l") (.int (-1))))) (.var "m"))))))))]
  substs := [("I1", (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "r"]
  conditions := [.int (.var "r"),
    .ne (.var "l") (.int 0)]
  priority := 19391
  description := "RUBI 3.3 #46"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:46" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#46"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Linearity: `A (f + g L)/x = f (A/x) + g (L A/x)`. -/
theorem splitLogLog_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule54.conditions rule54.body rule54.result
      rule54.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule54, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp only [rule54, Defined] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    · filter_upwards [hF] with w hw
      simp only [rule54, Defined] at hw ⊢
      exact ⟨⟨hw.1.2.2.2, hw.1.1⟩, hw.2⟩
  · exact Eventually.of_forall fun _ => by simp [rule54, Defined]
  · simp only [rule54, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule54.integrals.map (·.1)) Φ "x" w)
        rule54.result) = fun w => env "f" * Φ "I1" w + env "g" * Φ "I2" w := by
      funext w
      simp [rule54, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule54, eval]
    ring

theorem rule54_real : rule54.Holds .real := splitLogLog_holds Interp.real

theorem rule54_complex : rule54.Holds .complex := splitLogLog_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.IntegrationNum1

/-- RUBI rule56_nondegenerate: `x ↦ k + l x`, up to identities on 2 subterms. -/
theorem rubi33r46Nondeg_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule56_nondegenerate.conditions rule56_nondegenerate.body rule56_nondegenerate.result rule56_nondegenerate.integrals
      rule56_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rule56_nondegenerate.conditions, k.Holds I env) → env "l" ≠ 0 :=
    fun env hcs => by simpa [Cond.Holds, Defined, eval] using hcs (.ne (.var "l") (.int 0)) (by simp [rule56_nondegenerate])
  exact Toolkit.antiderivSubst_affine_of (I := I) rule56_nondegenerate.body (rule56_nondegenerate.integrals.head!.2) (c := "k") (d := "l")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rule56_nondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))), ("y2", (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))))] ((.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "y1") (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.var "y2") (.var "m")))))))) := by rfl
      have e2 : Expr.subst [("x", Toolkit.affineSub "k" "l")] (rule56_nondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x")))) (.pow (.var "l") (.int (-1)))))), ("y2", (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "j") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "i")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x")))) (.pow (.var "l") (.int (-1))))))] ((.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "y1") (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.var "y2") (.var "m")))))))) := by rfl
      rw [e1, e2]
      apply Toolkit.subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil))
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [Defined, eval, hm1, hd])

theorem rule56_nondegenerate_real : rule56_nondegenerate.Holds .real := rubi33r46Nondeg_holds Interp.real

theorem rule56_nondegenerate_complex : rule56_nondegenerate.Holds .complex := rubi33r46Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #47: rewriting as the same integral. -/
theorem rubi33r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions
      rule57.body rule57.result
      rule57.integrals := by
  intro env _ t hF
  simp [rule57, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule57_fractional_real : rule57.HoldsF .real :=
  rubi33r47_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule57_fractional_complex : rule57.HoldsF .complex :=
  rubi33r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #46: rewriting as another integral. -/
theorem rubi33r46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" rule56_nondegenerate.conditions
      rule56_nondegenerate.body rule56_nondegenerate.result
      rule56_nondegenerate.integrals rule56_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule56_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined x r :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹) n :=
    ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n
      have hw := hbb.self_of_nhds
      rw [show d + e * t = (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hsa1 : (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ = d + e * t := by
    field_simp
    grind
  have hu3 : ∀ᶠ x in 𝓝 (k + l * t), I.lnDefined (c * P.pow
    ((d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹) n) :=
    ((K.hasDerivAt_comp' (f := fun x => (d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹)
      (by
        show P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n
        rw [hsa1]
        exact hbb.self_of_nhds) ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (c * P.pow ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n)
      rw [hsa1]
      exact hbc.self_of_nhds))
  have hu4 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹) m :=
    ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m
      have hw := hbd.self_of_nhds
      rw [show i + j * t = (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hsa2 : (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ = i + j * t := by
    field_simp
    grind
  have hu5 : ∀ᶠ x in 𝓝 (k + l * t), I.lnDefined (h * P.pow
    ((i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹) m) :=
    ((K.hasDerivAt_comp' (f := fun x => (i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹)
      (by
        show P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m
        rw [hsa2]
        exact hbd.self_of_nhds) ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (h * P.pow ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m)
      rw [hsa2]
      exact hbe.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => k + l * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ = d + e * t := by
    field_simp
    grind
  have ha2 : (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ = i + j * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hba hbb hbc hbd hbe h1
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (h * P.pow (i + j * t) m) = ln2 at *
  generalize P.pow (k + l * t) r = W1 at *
  generalize P.pow (d + e * t) n = W2 at *
  generalize P.pow (i + j * t) m = W3 at *
  generalize hz1 : k + l * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : i + j * t = z4 at *
  field_simp

theorem rule56_nondegenerate_fractional_real : rule56_nondegenerate.HoldsF .real :=
  rubi33r46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule52_fractional_real : rule52.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule52_fractional_complex : rule52.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule55_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  refine L.reduction (derivative% rule55) rfl (by decide) fun env hc x hF => ?_
  simp only [rule55, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "r" = r, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "n" = n, env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16, H17⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : x ^ (k2 + 1) = x ^ k2
      * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H12) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := x) (e := (k2 : 𝕜) + 1) (r := x ^ k2
      * x) (k2 + 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := x) (e := (k2 : 𝕜) + 1 + -1) (r := x ^ k2) k2 ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  have hp4 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x) n)) ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  have hz2 : (a + b * I.ln (c * P.pow (d + e * x) n)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H15) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b
      * I.ln (c * P.pow (d + e * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H15))
      (by push_cast; ring) (hz2)
  have hp8 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H15))
      (by push_cast; ring) (hz2)
  simp only [hp6.2, hp7.2, hp8.2]
  have hn1 : (k2 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨hp2.1, ⟨H13, H14⟩, hp6.1⟩, (L.pow.ne_zero _ _ H16)⟩, ⟨⟨hp2.1, ⟨H13, H14⟩, hp8.1⟩, H16,
      H17⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨⟨hp2.1, ⟨H13, H14⟩, hp6.1⟩, H16, H17⟩, hn2⟩, hn2⟩, hn2⟩,
      fun _ => FnDeriv.ln lc H14 rfl, fun _ => FnDeriv.ln lc H17 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H13)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H16)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H16)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize (a + b * X4) ^ k1 = X5 at *
  generalize I.ln (h₀ * X2) = X6 at *
  generalize eD1 : a + b * X4 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  generalize eD4 : (k2 : 𝕜) + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads], fun E _ =>
    rule55_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule55.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule55_reduction (Laws.offLog E) (LogCalc.offLog E)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule56_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule56_nondegenerate.x rule56_nondegenerate.conditions
        rule56_nondegenerate.body rule56_nondegenerate.result rule56_nondegenerate.integrals
        rule56_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [Dom, val, CondVal] at h0
  refine ⟨fun _ => ((env "l"))⁻¹, fun v => (env "k") + (env "l") * v, fun v hF => ?_⟩
  simp only [rule56_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e1 : ((env "d") * (env "l") + -((env "e") * (env "k"))) * ((env "l"))⁻¹ + (env "e") *
      ((env "k") + (env "l") * v) * ((env "l"))⁻¹ = (env "d") + (env "e") * v := by
    field_simp; ring
  have e2 : ((env "i") * (env "l") + -((env "j") * (env "k"))) * ((env "l"))⁻¹ + (env "j") *
      ((env "k") + (env "l") * v) * ((env "l"))⁻¹ = (env "i") + (env "j") * v := by
    field_simp; ring
  rw [e1, e2]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "l" (by decide) (by decide)]; exact h0,
    hE "l" (by decide) (by decide)⟩, by
        tauto, (env "l"), by simpa using (hasStrictDerivAt_id v).const_mul (env "l"), h0, ?_⟩
  field_simp

theorem rule56_nondegenerate_fractional_complex : rule56_nondegenerate.HoldsF .complex :=
    rule56_nondegenerate_subst Laws.complex

end

end OSR.Rubi.S3_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S3_3.rule56_complex : OSR.Rubi.S3_3.rule56.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S3_3.rule56_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_3.rule56, OSR.Rubi.S3_3.rule56_nondegenerate]) (by simp)
    OSR.Rubi.S3_3.rule56_nondegenerate_complex

theorem OSR.Rubi.S3_3.rule56_fractional_real : OSR.Rubi.S3_3.rule56.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S3_3.rule56_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_3.rule56, OSR.Rubi.S3_3.rule56_nondegenerate]) (by simp)
    OSR.Rubi.S3_3.rule56_nondegenerate_fractional_real

theorem OSR.Rubi.S3_3.rule56_real : OSR.Rubi.S3_3.rule56.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_3.rule56_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_3.rule56, OSR.Rubi.S3_3.rule56_nondegenerate]) (by simp)
    OSR.Rubi.S3_3.rule56_nondegenerate_real
