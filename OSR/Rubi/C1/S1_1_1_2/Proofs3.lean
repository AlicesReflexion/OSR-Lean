module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_2

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem listRule23_source_real : listRule23_source.Holds .real := by
  apply Toolkit.substitution_chain_rule listRule23_source.body (listRule23_source.integrals[0]!).2 (listRule23_source.substs[0]!).2 (Toolkit.lp37Algebra_coefficient listRule23_source.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show listRule23_source.conditions[0]! ∈ listRule23_source.conditions by simp [listRule23_source])
  have g1 := guards _ (show listRule23_source.conditions[1]! ∈ listRule23_source.conditions by simp [listRule23_source])
  normalise [listRule23_source,Toolkit.lp37Algebra_coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 g1 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let A := a+b*t
  let C := c+d*t
  let u := Real.sqrt A
  have posA : 0<A := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.1.self_of_nhds))
  have posC : 0<C := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have pb : 0<b := g1
  have su : u^2=A := Real.sq_sqrt posA.le
  let P (y : ℝ) := b*c + -(a*d) + d*y^2
  have rep : P u = b*C := by dsimp [P,C]; rw [su]; dsimp [A]; ring
  have p := Toolkit.openPositive (f:=P) (t:=u) (by dsimp [P]; fun_prop) (rep ▸ mul_pos pb posC)
  have du := (Toolkit.hasDerivAt_real_linear a b t).sqrt posA.ne'
  have sqb := (Real.sqrt_pos.mpr pb).ne'
  have squ := (Real.sqrt_pos.mpr posA).ne'
  have sqc := (Real.sqrt_pos.mpr posC).ne'
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨pb.le,sqb⟩
  · exact source.1.1
  · exact ⟨p.mono (fun _ hw => hw.le),p.mono (fun _ hw => (Real.sqrt_pos.mpr hw).ne')⟩
  · refine ⟨_,du,?_⟩
    change _ = 2*(√b)⁻¹ * (√(b*c+ -(a*d)+d*u^2))⁻¹ * (b/(2*u))
    change _ = 2*(√b)⁻¹ * (√(P u))⁻¹ * (b/(2*u))
    rw [rep,Real.sqrt_mul pb.le]
    change (√C)⁻¹*u⁻¹ = _
    field_simp [show u≠0 from squ,sqb,sqc]
    clear * - pb
    nlinarith [Real.sq_sqrt pb.le]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem listRule22_source_real : listRule22_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have g := guards _ (show listRule22_source.conditions[0]! ∈ listRule22_source.conditions by simp [listRule22_source])
  normalise [listRule22_source, Cond.Holds, Defined, eval, Interp.real] at g
  normalise [listRule22_source, Defined, eval, Interp.real, i1, i2] at hw ⊢
  have factor : env "a"*env "c" + -(env "b"*(env "a" + -env "c")*w) + -(env "b"^2*w^2) =
      (env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    have d : env "d" = -env "b" := by linarith
    rw [d]; ring
  rw [factor, Real.sqrt_mul hw.1.1]
  exact ⟨⟨by linarith [mul_nonneg hw.1.1 hw.1.2], mul_ne_zero hw.2.1 hw.2.2⟩, by simp⟩

end

section
open Filter Topology

theorem arcosh_derivative (a b t : ℝ) (ha : 0 < a) (hu : a < b*t) :
    HasDerivAt (fun z : ℝ => Real.arcosh (b*z/a) / b)
      (1 / (Real.sqrt (a+b*t) * Real.sqrt (-a+b*t))) t := by
  have hb : b ≠ 0 := by intro h; simp [h] at hu; linarith
  have ha0 : a ≠ 0 := ne_of_gt ha
  have h1 : 1 < b*t/a := (lt_div_iff₀ ha).2 (by linarith)
  have hp : 0 < a + b*t := by linarith
  have hq : 0 < -a + b*t := by linarith
  have hr : 0 < (b*t/a)^2 - 1 := by nlinarith
  have hU : 0 < Real.sqrt (a+b*t) := Real.sqrt_pos.2 hp
  have hV : 0 < Real.sqrt (-a+b*t) := Real.sqrt_pos.2 hq
  have hW : 0 < Real.sqrt ((b*t/a)^2-1) := Real.sqrt_pos.2 hr
  have hsq : (a * Real.sqrt ((b*t/a)^2-1))^2 =
      (Real.sqrt (a+b*t) * Real.sqrt (-a+b*t))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
    field_simp; ring
  have hrad : a * Real.sqrt ((b*t/a)^2-1) = Real.sqrt (a+b*t) * Real.sqrt (-a+b*t) := by
    nlinarith [mul_pos ha hW, mul_pos hU hV]
  have hlin : HasDerivAt (fun z : ℝ => b*z/a) (b/a) t := by
    simpa using ((hasDerivAt_id t).const_mul b).div_const a
  have hval : (Real.sqrt ((b*t/a)^2-1))⁻¹ * (b/a) / b =
      1 / (Real.sqrt (a+b*t) * Real.sqrt (-a+b*t)) := by
    rw [← hrad]
    field_simp [ha0, hb, ne_of_gt hW]
  have h := ((Real.hasDerivAt_arcosh h1).comp t hlin).div_const b
  convert h using 1
  · funext z
    rfl
  · exact hval.symm

end

section
open Filter Topology
open OSR OSR.Calculus

theorem listRule21_real : listRule21.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" listRule21.conditions listRule21.body listRule21.result
  intro env hc t hF
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hD (w : ℝ) : Defined Interp.real (Function.update env "x" w) listRule21.body ↔
      0 ≤ env "a" + env "b" * w ∧ 0 ≤ env "c" + env "d" * w ∧
      Real.sqrt (env "a" + env "b" * w) * Real.sqrt (env "c" + env "d" * w) ≠ 0 := by
    simp [listRule21, Toolkit.Statements.Helpers.integrationAcosh_sqrt, Toolkit.Statements.Helpers.integrationAcosh_inv, Toolkit.Statements.Helpers.integrationAcosh_add, Toolkit.Statements.Helpers.integrationAcosh_mul, Toolkit.Statements.Helpers.integrationAcosh_x, Toolkit.Statements.Helpers.integrationAcosh_v, Defined, eval, Interp.real, h2, hm1, Function.update]
    tauto
  have ha : 0 < env "a" := by
    have h := hc (.gt (Toolkit.Statements.Helpers.integrationAcosh_v "a") (.int 0)) (by simp [listRule21])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.Statements.Helpers.integrationAcosh_v] using h
  have hac : env "c" = -env "a" := by
    have h := hc (.eq (Toolkit.Statements.Helpers.integrationAcosh_add (Toolkit.Statements.Helpers.integrationAcosh_v "a") (Toolkit.Statements.Helpers.integrationAcosh_v "c")) (.int 0)) (by simp [listRule21, Toolkit.Statements.Helpers.integrationAcosh_add, Toolkit.Statements.Helpers.integrationAcosh_v])
    simp [Cond.Holds, Defined, eval] at h
    linarith
  have hbd : env "d" = env "b" := by
    have h := hc (.eq (Toolkit.Statements.Helpers.integrationAcosh_add (Toolkit.Statements.Helpers.integrationAcosh_v "b") (Toolkit.Statements.Helpers.integrationAcosh_mul (.int (-1)) (Toolkit.Statements.Helpers.integrationAcosh_v "d"))) (.int 0)) (by simp [listRule21, Toolkit.Statements.Helpers.integrationAcosh_add, Toolkit.Statements.Helpers.integrationAcosh_mul, Toolkit.Statements.Helpers.integrationAcosh_v])
    simp [Cond.Holds, Defined, eval] at h
    linarith
  have hFpos (w : ℝ) (hFw : Defined Interp.real (Function.update env "x" w) listRule21.body) :
      env "a" < env "b" * w := by
    have hw := (hD w).1 hFw
    have hne : Real.sqrt (env "c" + env "d" * w) ≠ 0 := (mul_ne_zero_iff.mp hw.2.2).2
    have hp : 0 < env "c" + env "d" * w := by
      by_contra hn
      have hz : env "c" + env "d" * w = 0 := le_antisymm (not_lt.mp hn) hw.2.1
      simp [hz] at hne
    rw [hac, hbd] at hp
    linarith
  have hu : env "a" < env "b" * t := hFpos t hF.self_of_nhds
  have hb : env "b" ≠ 0 := by intro h; simp [h] at hu; linarith
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have hw' := hFpos w hw
    have harg : 1 ≤ env "b" * w / env "a" := le_of_lt ((lt_div_iff₀ ha).2 (by linarith))
    simp [listRule21, Toolkit.Statements.Helpers.integrationAcosh_sqrt, Toolkit.Statements.Helpers.integrationAcosh_inv, Toolkit.Statements.Helpers.integrationAcosh_add, Toolkit.Statements.Helpers.integrationAcosh_mul, Toolkit.Statements.Helpers.integrationAcosh_x, Toolkit.Statements.Helpers.integrationAcosh_v, Defined, eval, Interp.real, hm1, Function.update, ha.ne', hb]
    simpa [div_eq_mul_inv] using harg
  · have h := arcosh_derivative (env "a") (env "b") t ha hu
    simpa [listRule21, Toolkit.Statements.Helpers.integrationAcosh_sqrt, Toolkit.Statements.Helpers.integrationAcosh_inv, Toolkit.Statements.Helpers.integrationAcosh_add, Toolkit.Statements.Helpers.integrationAcosh_mul, Toolkit.Statements.Helpers.integrationAcosh_x, Toolkit.Statements.Helpers.integrationAcosh_v, eval, Interp.real, h2, hm1, Function.update, hac, hbd, div_eq_mul_inv] using h

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #11: raising `m` by 1. -/
theorem rubi1112r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule11.conditions
      listRule11.body listRule11.result
      listRule11.integrals := by
  intro env hcs t hF
  simp [listRule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, hl1, -, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem listRule11_fractional_real : listRule11.HoldsF .real :=
  rubi1112r11_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem listRule11_fractional_complex : listRule11.HoldsF .complex :=
  rubi1112r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.1.1.2 #12: rewriting as the same integral. -/
theorem rubi1112r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule12.conditions
      listRule12.body listRule12.result
      listRule12.integrals := by
  intro env hcs t hF
  simp [listRule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule12_fractional_real : listRule12.HoldsF .real :=
  rubi1112r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule12_fractional_complex : listRule12.HoldsF .complex :=
  rubi1112r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #13: rewriting as the same integral. -/
theorem rubi1112r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule13.conditions
      listRule13.body listRule13.result
      listRule13.integrals := by
  intro env hcs t hF
  simp [listRule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule13_fractional_real : listRule13.HoldsF .real :=
  rubi1112r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule13_fractional_complex : listRule13.HoldsF .complex :=
  rubi1112r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.1.2 #14: raising `m` by 1. -/
theorem rubi1112r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule14.conditions
      listRule14.body listRule14.result
      listRule14.integrals := by
  intro env hcs t hF
  simp [listRule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem listRule14_fractional_real : listRule14.HoldsF .real :=
  rubi1112r14_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule14_fractional_complex : listRule14.HoldsF .complex :=
  rubi1112r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1112r10` with the condition `b ≠ 0`. -/
def listRule10_nondegenerate : CRule :=
  { listRule10 with
    id := listRule10.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .nint (.var "n"),
    .gt (.var "n") (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #10: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi1112r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule10_nondegenerate.conditions
      listRule10_nondegenerate.body
        listRule10_nondegenerate.result
      listRule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule10_nondegenerate, listRule10, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, hl1, -, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem listRule10_nondegenerate_fractional_real : listRule10_nondegenerate.HoldsF .real
  :=
  rubi1112r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem listRule10_nondegenerate_fractional_complex : listRule10_nondegenerate.HoldsF
  .complex :=
  rubi1112r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

end OSR.Rubi.S1_1_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_2.listRule10_fractional_complex : OSR.Rubi.S1_1_1_2.listRule10.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_2.listRule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_2.listRule10, OSR.Rubi.S1_1_1_2.listRule10_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_2.listRule10_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_2.listRule10_fractional_real : OSR.Rubi.S1_1_1_2.listRule10.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_2.listRule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_2.listRule10, OSR.Rubi.S1_1_1_2.listRule10_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_2.listRule10_nondegenerate_fractional_real
