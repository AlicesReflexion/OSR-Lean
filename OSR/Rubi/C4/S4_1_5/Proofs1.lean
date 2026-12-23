module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2_1_2.Proofs6
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_5.Stated
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_5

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
       all_goals first | (apply _root_.OSR.Rubi.S6_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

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
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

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
       all_goals first | (apply _root_.OSR.Rubi.S1_2_1_2.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_5_r4 with non-degeneracy conditions (numerically checked) -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_4_1_5_r4_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19676
  description := "RUBI 4.1.5 #4"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:4" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#4"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := by
  apply chain rule4_nondegenerate.body (rule4_nondegenerate.integrals[0]!).2 (rule4_nondegenerate.substs[0]!).2
    (coefficient rule4_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rule4_nondegenerate.conditions[1]! ∈ rule4_nondegenerate.conditions by simp [rule4_nondegenerate])
  rnorm [rule4_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2, im] at g1
  have ht := hF.self_of_nhds
  rnorm [rule4_nondegenerate, coefficient, Defined, eval, Interp.real, im, i2] at ht ⊢
  let z := env "c"+env "d"*t
  let U := env "a"*Real.cos z+env "b"*Real.sin z
  let V := env "b"*Real.cos z+ -(env "a"*Real.sin z)
  have iden : env "a"^2+env "b"^2+ -V^2 = U^2 := by
    dsimp [U,V]
    linear_combination (env "a"^2+env "b"^2)*(-Real.sin_sq_add_cos_sq z)
  have hU : U ≠ 0 := ht
  have nz : env "a"^2+env "b"^2+ -V^2 ≠ 0 := by rw [iden]; exact pow_ne_zero _ hU
  have near : ∀ᶠ w in 𝓝 V, env "a"^2+env "b"^2+ -w^2 ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne nz
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have dV := (((Real.hasDerivAt_cos z).comp t dz).const_mul (env "b")).add
    ((((Real.hasDerivAt_sin z).comp t dz).const_mul (env "a")).neg)
  refine ⟨g1, near, _, dV, ?_⟩
  change U⁻¹ = -((env "d")⁻¹*(env "a"^2+env "b"^2+ -V^2)⁻¹*_)
  rw [iden]
  have slope : (env "b"*(-Real.sin z*(env "d"*1))+ -(env "a"*(Real.cos z*(env "d"*1)))) = -(U*env "d") := by dsimp [U]; ring
  rw [slope]
  field_simp [hU,g1]

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := by
  apply chain rule4_nondegenerate.body (rule4_nondegenerate.integrals[0]!).2 (rule4_nondegenerate.substs[0]!).2
    (coefficient rule4_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rule4_nondegenerate.conditions[1]! ∈ rule4_nondegenerate.conditions by simp [rule4_nondegenerate])
  rnorm [rule4_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, i2, im] at g1
  have ht := hF.self_of_nhds
  rnorm [rule4_nondegenerate, coefficient, Defined, eval, Interp.complex, im, i2] at ht ⊢
  let z := env "c"+env "d"*t
  let U := env "a"*Complex.cos z+env "b"*Complex.sin z
  let V := env "b"*Complex.cos z+ -(env "a"*Complex.sin z)
  have iden : env "a"^2+env "b"^2+ -V^2 = U^2 := by
    dsimp [U,V]
    linear_combination (env "a"^2+env "b"^2)*(-Complex.sin_sq_add_cos_sq z)
  have hU : U ≠ 0 := ht
  have nz : env "a"^2+env "b"^2+ -V^2 ≠ 0 := by rw [iden]; exact pow_ne_zero _ hU
  have near : ∀ᶠ w in 𝓝 V, env "a"^2+env "b"^2+ -w^2 ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne nz
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have dV := (((Complex.hasDerivAt_cos z).comp t dz).const_mul (env "b")).add
    ((((Complex.hasDerivAt_sin z).comp t dz).const_mul (env "a")).neg)
  refine ⟨g1, near, _, dV, ?_⟩
  change U⁻¹ = -((env "d")⁻¹*(env "a"^2+env "b"^2+ -V^2)⁻¹*_)
  rw [iden]
  have slope : (env "b"*(-Complex.sin z*(env "d"*1))+ -(env "a"*(Complex.cos z*(env "d"*1)))) = -(U*env "d") := by dsimp [U]; ring
  rw [slope]
  field_simp [hU,g1]

end

section
open OSR OSR.Calculus OSR.FinalSubst Filter Topology
open OSR.IntegrationNum1
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Not the exported rule: an adjusted form of `rule17_nondegenerate` used for other variants. -/
def rule17_nondegenerate_proposal : CRule := { Toolkit.rubi415r17Nondeg with body := (.app2 .mul (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) }

/-- Not the exported rule: an adjusted form of `rule18_nondegenerate` used for other variants. -/
def rule18_nondegenerate_proposal : CRule := { Toolkit.rubi415r18Nondeg with body := (.app2 .mul (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) }

/-- The chart expression agrees with the original integrand when the chart exists.
X and C are respectively sin/cos or cos/sin. -/
theorem chart_value {X C T a b : ℝ} {m n j : ℤ} (hc : C≠0) (xt : X=T*C)
    (trig : 1+T^2=(C^2)⁻¹) (parity : m+n=2*j) :
    X^m*(a*C+b*X)^n = T^m*(a+b*T)^n*((1+T^2)^j)⁻¹ := by
  rw [xt,show a*C+b*(T*C)=(a+b*T)*C by ring, mul_zpow, mul_zpow, trig, inv_zpow, inv_inv]
  have cp : C^m*C^n=(C^2)^j := by rw [←zpow_add₀ hc,parity,zpow_mul]; norm_num
  linear_combination T^m*(a+b*T)^n*cp

theorem rubi415r17Nondeg_real : rule17_nondegenerate_proposal.Holds .real := by
  apply chain rule17_nondegenerate_proposal.body (rule17_nondegenerate_proposal.integrals[0]!).2 (rule17_nondegenerate_proposal.substs[0]!).2
    (coefficient rule17_nondegenerate_proposal.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rule17_nondegenerate_proposal.conditions[1]! ∈ rule17_nondegenerate_proposal.conditions by simp [rule17_nondegenerate_proposal,Toolkit.rubi415r17Nondeg])
  rnorm [rule17_nondegenerate_proposal,Toolkit.rubi415r17Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g4 := hc _ (show rule17_nondegenerate_proposal.conditions[4]! ∈ rule17_nondegenerate_proposal.conditions by simp [rule17_nondegenerate_proposal,Toolkit.rubi415r17Nondeg])
  rnorm [rule17_nondegenerate_proposal,Toolkit.rubi415r17Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g4
  obtain ⟨j,hj⟩ := g1
  have ej := (intValue?_eq _ _).mp hj
  have j1 : intValue? ((env "m"+env "n"+2)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast; linear_combination ej)
  let z := env "c"+env "d"*t
  let T := Real.tan z
  have ht := hF.self_of_nhds
  rnorm [rule17_nondegenerate_proposal,Toolkit.rubi415r17Nondeg,Defined,eval,Interp.real,im,i2,hj] at ht
  have pole : Real.cos z ≠ 0 := by tauto
  obtain ⟨m,hm,dm⟩ := (show ∃ m, intValue? (env "m")=some m ∧ (m<0 → T≠0) by tauto)
  obtain ⟨n,hn,dn⟩ := (show ∃ n, intValue? (env "n")=some n ∧ (n<0 → env "a"+env "b"*T≠0) by tauto)
  have nT : m<0 → ∀ᶠ w in 𝓝 T, w≠0 := fun h => continuousAt_id.eventually_ne (dm h)
  have nB : n<0 → ∀ᶠ w in 𝓝 T, env "a"+env "b"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dn h)
  have nz (u : ℝ) : 1+u^2 ≠ 0 := by positivity
  have nearPole : ∀ᶠ w in 𝓝 t, Real.cos (env "c"+env "d"*w)≠0 :=
    (Real.continuous_cos.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).eventually_ne pole
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hT : HasDerivAt Real.tan (1+T^2) z := by
    apply (Real.hasDerivAt_tan pole).congr_deriv
    dsimp [T]; rw [Real.tan_eq_sin_div_cos, Toolkit.proj _ _ pole (Real.sin_sq_add_cos_sq z)]; ring
  have du := hT.comp t dz
  rnorm [rule17_nondegenerate_proposal,Toolkit.rubi415r17Nondeg,coefficient,Defined,eval,Interp.real,im,i2,hm,hn,hj,j1]
  refine ⟨g4, nearPole, ⟨⟨nT,nB⟩,fun _ => Filter.Eventually.of_forall nz,
    Filter.Eventually.of_forall (fun u => zpow_ne_zero _ (nz u))⟩, _, du, ?_⟩
  dsimp [T,z]
  generalize Real.tan (env "c"+env "d"*t) = y
  rw [zpow_add_one₀ (nz y)]
  field_simp [g4,nz y,zpow_ne_zero j (nz y)]

theorem rubi415r18Nondeg_real : rule18_nondegenerate_proposal.Holds .real := by
  apply chain rule18_nondegenerate_proposal.body (rule18_nondegenerate_proposal.integrals[0]!).2 (rule18_nondegenerate_proposal.substs[0]!).2
    (coefficient rule18_nondegenerate_proposal.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rule18_nondegenerate_proposal.conditions[1]! ∈ rule18_nondegenerate_proposal.conditions by simp [rule18_nondegenerate_proposal,Toolkit.rubi415r18Nondeg])
  rnorm [rule18_nondegenerate_proposal,Toolkit.rubi415r18Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g4 := hc _ (show rule18_nondegenerate_proposal.conditions[4]! ∈ rule18_nondegenerate_proposal.conditions by simp [rule18_nondegenerate_proposal,Toolkit.rubi415r18Nondeg])
  rnorm [rule18_nondegenerate_proposal,Toolkit.rubi415r18Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g4
  obtain ⟨j,hj⟩ := g1
  have ej := (intValue?_eq _ _).mp hj
  have j1 : intValue? ((env "m"+env "n"+2)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast; linear_combination ej)
  let z := env "c"+env "d"*t
  let T := Real.cot z
  have ht := hF.self_of_nhds
  rnorm [rule18_nondegenerate_proposal,Toolkit.rubi415r18Nondeg,Defined,eval,Interp.real,im,i2,hj] at ht
  have pole : Real.sin z ≠ 0 := by tauto
  obtain ⟨m,hm,dm⟩ := (show ∃ m, intValue? (env "m")=some m ∧ (m<0 → T≠0) by tauto)
  obtain ⟨n,hn,dn⟩ := (show ∃ n, intValue? (env "n")=some n ∧ (n<0 → env "b"+env "a"*T≠0) by tauto)
  have nT : m<0 → ∀ᶠ w in 𝓝 T, w≠0 := fun h => continuousAt_id.eventually_ne (dm h)
  have nB : n<0 → ∀ᶠ w in 𝓝 T, env "b"+env "a"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dn h)
  have nz (u : ℝ) : 1+u^2 ≠ 0 := by positivity
  have nearPole : ∀ᶠ w in 𝓝 t, Real.sin (env "c"+env "d"*w)≠0 :=
    (Real.continuous_sin.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).eventually_ne pole
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hT : HasDerivAt Real.cot (-(1+T^2)) z := by
    have H := (OSR.SymDeriv.Calc.real.cot z pole).hasDerivAt
    apply H.congr_deriv
    dsimp [T]; rw [Real.cot_eq_cos_div_sin, Toolkit.proj _ _ pole (by linarith only [Real.sin_sq_add_cos_sq z])]
    norm_num [Interp.real]
  have du := hT.comp t dz
  rnorm [rule18_nondegenerate_proposal,Toolkit.rubi415r18Nondeg,coefficient,Defined,eval,Interp.real,im,i2,hm,hn,hj,j1]
  refine ⟨g4, nearPole, ⟨⟨nT,nB⟩,fun _ => Filter.Eventually.of_forall nz,
    Filter.Eventually.of_forall (fun u => zpow_ne_zero _ (nz u))⟩, _, du, ?_⟩
  dsimp [T,z]
  generalize Real.cot (env "c"+env "d"*t) = y
  rw [zpow_add_one₀ (nz y)]
  field_simp [g4,nz y,zpow_ne_zero j (nz y)]

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- `S4_1_5.rule17_nondegenerate`, stated through its shared definition. -/
def rule17_nondegenerate : CRule := Toolkit.rubi415r17Nondeg

/-- counterexample: The tangent substitution has a pole at π/2 although the original input can be defined there. Express the source in its tangent chart. -/
theorem rule17_nondegenerate_counterexample_real : ¬rule17_nondegenerate.Holds .real := by
  show ¬Toolkit.rubi415r17Nondeg.Holds .real
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  apply S4_1.bad_argument (env:=(S4_1.envPole false)) (t:=Real.pi/2) rfl (i:=Toolkit.rubi415r17Nondeg.integrals[0]!) (g:=Toolkit.rubi415r17Nondeg.substs[0]!.2)
  · intro k hk
    simp only [Toolkit.rubi415r17Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds, Defined, eval, Interp.real, S4_1.envPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [Toolkit.rubi415r17Nondeg, Defined, eval, Interp.real, S4_1.envPole, im, i2, i0]
  · simp [Toolkit.rubi415r17Nondeg]
  · rfl
  · rnorm [Toolkit.rubi415r17Nondeg, Defined, eval, Interp.real, S4_1.envPole, im, i2, i0]

/-- `S4_1_5.rule18_nondegenerate`, stated through its shared definition. -/
def rule18_nondegenerate : CRule := Toolkit.rubi415r18Nondeg

/-- counterexample: The cotangent substitution has a pole at zero although the original input can be defined there. Express the source in its cotangent chart. -/
theorem rule18_nondegenerate_counterexample_real : ¬rule18_nondegenerate.Holds .real := by
  show ¬Toolkit.rubi415r18Nondeg.Holds .real
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  apply S4_1.bad_argument (env:=(S4_1.envPole false)) (t:=0) rfl (i:=Toolkit.rubi415r18Nondeg.integrals[0]!) (g:=Toolkit.rubi415r18Nondeg.substs[0]!.2)
  · intro k hk
    simp only [Toolkit.rubi415r18Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds, Defined, eval, Interp.real, S4_1.envPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [Toolkit.rubi415r18Nondeg, Defined, eval, Interp.real, S4_1.envPole, im, i2, i0]
  · simp [Toolkit.rubi415r18Nondeg]
  · rfl
  · rnorm [Toolkit.rubi415r18Nondeg, Defined, eval, Interp.real, S4_1.envPole, im, i2, i0]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def rule1_nondegenerate : CRule :=
  { rule1 with
    id := rule1.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem tanFactor (a b z : ℝ) (hc : Real.cos z≠0) :
    a*Real.cos z+b*Real.sin z = Real.cos z*(a+b*Real.tan z) := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- The native complex chart with a nonzero cosine and mutually opposite integer orders.
The phase need only have a value at the derivative point. -/
theorem r415c16_complex_native_at (a b : ℂ) (z Φ : ℂ → ℂ) (t : ℂ) (n : ℤ)
    (hc : Complex.cos (z t)≠0)
    (d : HasDerivAt Φ ((a+b*Complex.tan (z t))^n) t) :
    HasDerivAt Φ ((Complex.cos (z t))^(-n)*(a*Complex.cos (z t)+b*Complex.sin (z t))^n) t := by
  have eq : a*Complex.cos (z t)+b*Complex.sin (z t)=Complex.cos (z t)*(a+b*Complex.tan (z t)) := by
    change _=Complex.cos (z t)*(a+b*(Complex.sin (z t)/Complex.cos (z t)))
    field_simp
  rw [eq,mul_zpow,zpow_neg,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hc),one_mul]
  exact d

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule16_nondegenerate : CRule := { rule16 with id := rule16.id ++ "_nondegenerate",conditions := [(.eq (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.var "n")), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))] ++ [(.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.eq (.var "d") (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.ne (.app1 .cos (.var "c")) (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ne (.app1 .cos (.var "c")) (.int 0))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rule16_nondegenerate_real : rule16_nondegenerate.Holds .real := by
  intro env gs t source
  have g := gs _ (show rule16.conditions[0]! ∈ rule16_nondegenerate.conditions by simp [rule16,rule16_nondegenerate])
  norm_num [rule16,rule16_nondegenerate,Cond.Holds,Defined,eval,Interp.real] at g
  have g0 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.eq (.var "d") (.int 0)))) ∈ rule16_nondegenerate.conditions by simp [rule16,rule16_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.ne (.app1 .cos (.var "c")) (.int 0)))) ∈ rule16_nondegenerate.conditions by simp [rule16,rule16_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g1
  have g2 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0)))) ∈ rule16_nondegenerate.conditions by simp [rule16,rule16_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g2
  have g3 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ne (.app1 .cos (.var "c")) (.int 0)))) ∈ rule16_nondegenerate.conditions by simp [rule16,rule16_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g3

  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rule16_nondegenerate,rule16,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule16_nondegenerate,rule16,Defined,eval,Interp.real,hn] at H
  have em := (intValue?_eq _ _).1 hm
  have en := (intValue?_eq _ _).1 hn
  have mn : m = -n := by apply Int.cast_inj (α := ℝ) |>.mp; push_cast;linarith
  rw [en] at g0 g1 g2 g3
  norm_cast at g0 g1 g2 g3
  subst m
  have pc (z:ℝ)
      (hs:Defined Interp.real (Function.update env "x" z) rule16.body) :
      Real.cos (env "c"+env "d"*z)≠0 := by
    norm_num [rule16,Defined,eval,Interp.real,hn,hm] at hs
    by_cases h : env "d"=0
    · by_cases hc : Real.cos (env "c")≠0
      · simpa [h] using hc
      · simp [h] at *
        by_contra!
        by_cases k : 0<n
        · grind
        · have nb : env "b"=0 := by grind
          have neg : n<0 := by grind
          grind
    · by_cases k : 0<n
      · grind
      · have hb : env "b"=0 := by grind
        have nn : n<0 := by grind
        intro hz
        simp [hz,hb,nn] at hs
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule16_nondegenerate,rule16,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have hc := pc z hz
    have eq := tanFactor (env "a") (env "b") _ hc
    norm_num [rule16_nondegenerate,rule16,Defined,eval,Interp.real,hn,hm,hc] at hz ⊢
    intro neg h
    exact hz neg (by rw [eq,h,mul_zero])
  · filter_upwards with z
    simp [rule16_nondegenerate,rule16,Defined]
  · have d := slopes _ (show rule16.integrals[0]! ∈ rule16_nondegenerate.integrals by simp [rule16,rule16_nondegenerate])
    norm_num [rule16_nondegenerate,rule16,eval,Interp.real,recEnv,hn,hm] at d ⊢
    have hc := pc t source.self_of_nhds
    have eq := tanFactor (env "a") (env "b") _ hc
    rw [eq,mul_zpow,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hc),one_mul]
    exact d

theorem r415c16Nondeg_real_applies : ∃ env t, Toolkit.lp50ElementaryApplicability_AdmitsNonzero Interp.real rule16_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rule16_nondegenerate,rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [rule16_nondegenerate,rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [rule16_nondegenerate,rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := by
  apply antideriv_open Calc.complex rule1.body rule1.result
  intro env guards t source
  have g := guards _ (show rule1.conditions[0]! ∈ rule1_nondegenerate.conditions by simp [rule1,rule1_nondegenerate])
  have hb := guards (.ne (.var "b") (.int 0)) (by simp [rule1_nondegenerate])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rule1_nondegenerate])
  have hn := guards (.ne (.var "n") (.int 0)) (by simp [rule1_nondegenerate])
  have h := source.self_of_nhds
  normalise [rule1,Defined,Cond.Holds,eval,Interp.complex] at g hb hd hn h
  obtain ⟨k,hk,_⟩ := h
  have hcast := (intValue?_eq _ _).1 hk
  have hm : intValue? (env "n" + -1 : ℂ) = some (k-1) := (intValue?_eq _ _).2 (by simp [hcast]; ring)
  let θ := env "c" + env "d"*t
  let B := env "a"*Complex.cos θ + env "b"*Complex.sin θ
  have circle := Complex.sin_sq_add_cos_sq θ
  have nz : B ≠ 0 := by
    intro hz
    unfold B at hz
    apply hb
    grobner
  refine ⟨?_,?_,?_⟩
  · normalise [rule1,Ok,Expr.varList,Defined,eval,Interp.complex,hk, hb,hd,hn,B,θ] at nz ⊢
    tauto
  · normalise [rule1,Defined,eval,Interp.complex,hk,hb,hd,hn,B,θ] at nz ⊢
    tauto
  · normalise [rule1,eval,d,Interp.complex,hk,hm,B,θ]
    change B^k = _
    have pw : B^(k-1) = B^k * B⁻¹ := by rw [zpow_sub₀ nz, zpow_one, div_eq_mul_inv]
    simp only [B,θ] at pw nz
    rw [pw]
    generalize hs : Complex.sin (env "c" + env "d"*t) = S at * 
    generalize hc : Complex.cos (env "c" + env "d"*t) = C at *
    generalize hq : env "a"*C + env "b"*S = Q at *
    field_simp [nz,hb,hd,hn]
    grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rule5_nondegenerate : CRule :=
  { rule5 with
    id := rule5.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] ++ [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0)] }

theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rule5_nondegenerate])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rule5_nondegenerate])
  normalise [Cond.Holds, Defined, eval, Interp.complex] at ha hd
  let θ (v : ℂ) := env "c" + env "d"*v
  let B (v : ℂ) := env "a"*Complex.cos (θ v) + env "b"*Complex.sin (θ v)
  have nonzero : ∀ᶠ v in 𝓝 t, B v ≠ 0 := by
    filter_upwards [source] with v hv
    normalise [rule5_nondegenerate, rule5, Defined, eval, Interp.complex, B, θ] at hv ⊢
    exact hv
  refine ⟨?_, ?_⟩
  · filter_upwards [nonzero] with v hv
    normalise [rule5_nondegenerate, rule5, Defined, eval, Interp.complex, B, θ] at hv ⊢
    exact ⟨⟨ha,hd⟩,hv⟩
  · have arg : HasDerivAt θ (env "d") t := by unfold θ; simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c"))
    have ds := (Complex.hasDerivAt_sin (θ t)).comp t arg
    have dc := (Complex.hasDerivAt_cos (θ t)).comp t arg
    have denom := (((dc.const_mul (env "a")).add (ds.const_mul (env "b"))).const_mul (env "a"*env "d"))
    have nz := nonzero.self_of_nhds
    have nd : env "a"*env "d"*B t ≠ 0 := mul_ne_zero (mul_ne_zero ha hd) nz
    have deriv := ds.div denom nd
    normalise [rule5_nondegenerate,rule5,Defined,eval,Interp.complex]
    simp only [Function.comp_def, div_eq_mul_inv] at deriv
    convert deriv using 1
    · funext v
      simp [θ, mul_inv_rev]
    change ((B t)^2)⁻¹ = _
    have circle := Complex.sin_sq_add_cos_sq (θ t)
    simp only [B, Pi.add_apply] at nz nd ⊢
    generalize hs : Complex.sin (θ t) = S at nz nd circle ⊢
    generalize hc : Complex.cos (θ t) = C at nz nd circle ⊢
    generalize hq : env "a"*C+env "b"*S = Q at nz nd ⊢
    field_simp [ha,hd,nz,nd]
    grobner

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rule5_nondegenerate])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rule5_nondegenerate])
  normalise [Cond.Holds, Defined, eval, Interp.real] at ha hd
  let θ (v : ℝ) := env "c" + env "d"*v
  let B (v : ℝ) := env "a"*Real.cos (θ v) + env "b"*Real.sin (θ v)
  have nonzero : ∀ᶠ v in 𝓝 t, B v ≠ 0 := by
    filter_upwards [source] with v hv
    normalise [rule5_nondegenerate, rule5, Defined, eval, Interp.real, B, θ] at hv ⊢
    exact hv
  refine ⟨?_, ?_⟩
  · filter_upwards [nonzero] with v hv
    normalise [rule5_nondegenerate, rule5, Defined, eval, Interp.real, B, θ] at hv ⊢
    exact ⟨⟨ha,hd⟩,hv⟩
  · have arg : HasDerivAt θ (env "d") t := by unfold θ; simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c"))
    have ds := (Real.hasDerivAt_sin (θ t)).comp t arg
    have dc := (Real.hasDerivAt_cos (θ t)).comp t arg
    have denom := (((dc.const_mul (env "a")).add (ds.const_mul (env "b"))).const_mul (env "a"*env "d"))
    have nz := nonzero.self_of_nhds
    have nd : env "a"*env "d"*B t ≠ 0 := mul_ne_zero (mul_ne_zero ha hd) nz
    have deriv := ds.div denom nd
    normalise [rule5_nondegenerate,rule5,Defined,eval,Interp.real]
    simp only [Function.comp_def, div_eq_mul_inv] at deriv
    convert deriv using 1
    · funext v
      simp [θ, mul_inv_rev]
    change ((B t)^2)⁻¹ = _
    have circle := Real.sin_sq_add_cos_sq (θ t)
    simp only [B, Pi.add_apply] at nz nd ⊢
    generalize hs : Real.sin (θ t) = S at nz nd circle ⊢
    generalize hc : Real.cos (θ t) = C at nz nd circle ⊢
    generalize hq : env "a"*C+env "b"*S = Q at nz nd ⊢
    field_simp [ha,hd,nz,nd]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_5_r23 with non-degeneracy conditions (numerically checked) -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_4_1_5_r23_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.var "b") (.var "I1"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13541
  description := "RUBI 4.1.5 #23"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:23" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#23"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  refine antiderivRec_open2 Calc.real rule23_nondegenerate.body (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rule23_nondegenerate.integrals[0]!).2 (rule23_nondegenerate.integrals[1]!).2 (.var "b") (.pow (.var "a") (.int 2)) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + (-1*1)) + -1) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? (((n:ℝ) + (-1*1)) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + (-1*2)) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rule23_nondegenerate.conditions[0]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rule23_nondegenerate.conditions[1]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : n < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rule23_nondegenerate.conditions[2]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rule23_nondegenerate, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule23_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ (n + (-2)) := by grind -ring
  have power0_1 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-1)) = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show (n + (-1)) = (n + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) (n + (-2)) 1 dom0)
  have power0_2 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show n = (n + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) (n + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_5_r24 with non-degeneracy conditions (numerically checked) -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_4_1_5_r24_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.var "a") (.var "I1"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13027
  description := "RUBI 4.1.5 #24"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:24" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#24"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real := by
  refine antiderivRec_open2 Calc.real rule24_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rule24_nondegenerate.integrals[0]!).2 (rule24_nondegenerate.integrals[1]!).2 (.var "a") (.pow (.var "b") (.int 2)) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + (-1*1)) + -1) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? (((n:ℝ) + (-1*1)) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + (-1*2)) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rule24_nondegenerate.conditions[0]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rule24_nondegenerate.conditions[1]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : n < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rule24_nondegenerate.conditions[2]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rule24_nondegenerate, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule24_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ (n + (-2)) := by grind -ring
  have power0_1 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-1)) = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show (n + (-1)) = (n + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) (n + (-2)) 1 dom0)
  have power0_2 : ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^n = ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) * ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^exponent)
      (show n = (n + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t))))) (n + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize ((env "a" * (Real.cos (env "c" + (env "d" * t)))) + (env "b" * (Real.sin (env "c" + (env "d" * t)))))^(n + (-2)) = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_5_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_4_1_5_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 2))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13025
  description := "RUBI 4.1.5 #6"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:6" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#6"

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rule6_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3_0 : env "d" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule6_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → ((env "a" * Real.cos ((env "c" + (env "d" * w)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * w))))) ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em2] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule6_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m + 2)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule6_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule6_nondegenerate.result) =
            fun w => ((((env "b" * Real.cos ((env "c" + (env "d" * w)))) +
            (((-1) * env "a") * Real.sin ((env "c" + (env "d" * w))))) *
            (((env "a" * Real.cos ((env "c" + (env "d" * w)))) +
            (env "b" * Real.sin ((env "c" + (env "d" * w)))))) ^ (m + 1)) *
            (((env "d" * (env "n" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((env "n" + 2) * (((env "n" + 1) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule6_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule6_nondegenerate.body =
        (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m) := by
      simp [rule6_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Real.sin ((env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "a"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "d" * (env "n" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
      generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"^2 + env "b"^2) * hP
    · have hdm : ((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Real.sin ((env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ m =
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Real.sin ((env "c" + (env "d" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m + 1) =
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Real.sin ((env "c" + (env "d" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m + 2) =
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Real.sin ((env "c" + (env "d" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1, e2]
      generalize (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
      generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      linear_combination (C*env "a"^3*env "d"*P*((m : ℤ) : ℝ) + C*env "a"^3*env "d"*P +
          C*env "a"*env "b"^2*env "d"*P*((m : ℤ) : ℝ) + C*env "a"*env "b"^2*env "d"*P +
          env "a"^2*env "b"*env "d"*P*S*((m : ℤ) : ℝ) + env "a"^2*env "b"*env "d"*P*S +
          env "b"^3*env "d"*P*S*((m : ℤ) : ℝ) + env "b"^3*env "d"*P*S) * hP

theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rule6_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3_0 : env "d" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → ((env "a" * Complex.cos ((env "c" + (env "d" * w)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * w))))) ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em2] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule6_nondegenerate, Defined, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m + 2)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule6_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule6_nondegenerate.result) =
            fun w => ((((env "b" * Complex.cos ((env "c" + (env "d" * w)))) +
            (((-1) * env "a") * Complex.sin ((env "c" + (env "d" * w))))) *
            (((env "a" * Complex.cos ((env "c" + (env "d" * w)))) +
            (env "b" * Complex.sin ((env "c" + (env "d" * w)))))) ^ (m + 1)) *
            (((env "d" * (env "n" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((env "n" + 2) * (((env "n" + 1) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule6_nondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule6_nondegenerate.body =
        (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m) := by
      simp [rule6_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Complex.sin ((env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "a"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "d" * (env "n" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
      generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"^2 + env "b"^2) * hP
    · have hdm : ((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Complex.sin ((env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ m =
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m + 1) =
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m + 2) =
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1, e2]
      generalize (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
      generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      linear_combination (C*env "a"^3*env "d"*P*((m : ℤ) : ℂ) + C*env "a"^3*env "d"*P +
          C*env "a"*env "b"^2*env "d"*P*((m : ℤ) : ℂ) + C*env "a"*env "b"^2*env "d"*P +
          env "a"^2*env "b"*env "d"*P*S*((m : ℤ) : ℂ) + env "a"^2*env "b"*env "d"*P*S +
          env "b"^3*env "d"*P*S*((m : ℤ) : ℂ) + env "b"^3*env "d"*P*S) * hP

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
open OSR OSR.Calculus

/-- `rubi415r3` with the condition `d ≠ 0`. -/
def rule3_nondegenerate : CRule :=
  { rule3 with
    id := rule3.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 1)] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #3: lowering `n` by 2. -/
theorem rubi415r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
        rule3_nondegenerate.result
      rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, rule3, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, -, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_add ((chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hba0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hd1 hd2 h1 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi415r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF
  .complex :=
  rubi415r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #25: splitting into three integrals. -/
theorem rubi415r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule25.conditions
      rule25.body rule25.result
      rule25.integrals := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 h3 => ?_⟩
  refine (((h1.const_mul _).fun_add (h2.const_mul _)).fun_add (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (I.sin (c + d * t)) (m + 2) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.sin (c + d * t)) (m + 1) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.sin (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.sin (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.sin (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rubi415r25_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rubi415r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #6: raising `n` by 2. -/
theorem rubi415r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result
      rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_add ((chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi415r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi415r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.5 #23: splitting into two integrals. -/
theorem rubi415r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body rule23_nondegenerate.result
      rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hd1.self_of_nhds (((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  rubi415r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  rubi415r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.5 #24: splitting into two integrals. -/
theorem rubi415r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body rule24_nondegenerate.result
      rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hd1.self_of_nhds (((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real :=
  rubi415r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex :=
  rubi415r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.5 #1: closed form. -/
theorem rubi415r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body rule1_nondegenerate.result := by
  intro env hcs t hF
  simp [rule1_nondegenerate, rule1, CondF, DefinedF, evalF]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hb1.self_of_nhds (((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi415r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule17_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule17.HoldsShapeF I P :=
  away_pair (by decide) (.tan A) (.cos A)
    A.sin_ne_of_cos (fun _ _ => rfl) (fun _ _ h => h) fun env hc => by
    have h0d : env "d" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := even_sum_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have fr := Frame.affine (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "d") (by decide) (by decide))
      h0d))
    refine ⟨_, _, _, _, fr.line_self _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_away (o₂ := .cos) (fun _ _ => rfl) hF
    replace hF := ((definedF_away I P _ _ _).1 hF).1
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, 1, I.tan u, one_ne_zero, one_ne_zero, (A.tan_eq u ▸ mul_ne_zero hsin
      (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have fx : Function.update env "x" (1 * I.tan u) "x" = N.mon 0 0 0 1 := (Function.update_self
      ..).trans (by simp [Bases.mon, ha, hb, ht])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.mon 0 0 (-2) 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalF I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.mon 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vsin hm (.pow (l := "n") K (.add
      (.coefficient (S.var (by decide)) vcos) (.right (.coefficient (S.var (by decide)) vsin) (.var
      fx)) (by ring) (by ring) (by ring) (by ring)) hn (S.off "n" (by decide)))) (.pow K (.var fx)
      (S.int_var (m := "m") hm (by decide)))) (.pow K (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (.add (S.int_var (m := "m") hm (by decide)) (S.int_var (m :=
      "n") hn (by decide))) (.lit 2)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by
      ring) (by ring)

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule18_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule18.HoldsShapeF I P :=
  away_pair (by decide) (.cot A) (.sin A)
    A.cos_ne_of_sin (fun _ _ => rfl) (fun _ _ h => h) fun env hc => by
    have h0d : env "d" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := even_sum_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have fr := Frame.affine (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.line_self _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.ne_of_away (o₂ := .sin) (fun _ _ => rfl) hF
    replace hF := ((definedF_away I P _ _ _).1 hF).1
    have hcos : I.cos u ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hsin, hsin, 1, 1, (I.fn .cot) u, one_ne_zero, one_ne_zero, (A.cot_eq u ▸ mul_ne_zero
      hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v (1 * (I.fn .cot) u) ((I.fn .cot) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .cot) u) "x" = (I.fn .cot) u :=
      (Function.update_self ..).trans (one_mul _)
    have fx : Function.update env "x" (1 * (I.fn .cot) u) "x" = N.mon 0 0 0 1 :=
      (Function.update_self ..).trans (by simp [Bases.mon, ha, hb, ht])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.mon 0 0 (-2) 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    have vcos : evalF I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.mon 0 0 1 1 := (congrArg I.cos hφ).trans (by
          rw [A.cos_cot _ hsin]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vcos hm (.pow (l := "n") K (.add_rev
      (.right (.coefficient (S.var (by decide)) vcos) (.var fx)) (.coefficient (S.var (by decide))
      vsin) (by ring) (by ring) (by ring) (by ring)) hn (S.off "n" (by decide)))) (.pow K (.var fx)
      (S.int_var (m := "m") hm (by decide)))) (.pow K (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (.add (S.int_var (m := "m") hm (by decide)) (S.int_var (m :=
      "n") hn (by decide))) (.lit 2)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by
      ring) (by ring)

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * (I.sin (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1 + -1)
      (r := P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * ((a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 1 + -1) (r := (P.pow (I.sin
      (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x) ^ 2)⁻¹) (-1) (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hx1 : P.pow (I.sin (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : d * (n + -1 * 1) * ((P.pow (I.sin (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x))⁻¹) ≠ 0 :=
      by
    rw [show d * (n + -1 * 1) * ((P.pow (I.sin (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x))⁻¹) =
        ((n - 1) * d) / (P.pow (I.sin (c + d * x)) (-n) * I.sin (c + d * x)) by
        (generalize P.pow (I.sin (c + d * x)) (-n) = X3 at *; generalize I.sin
          (c + d * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (H1)) (mul_ne_zero ((L.pow_ne H5))
        ((L.pow.ne_zero _ _ H5)))
  refine ⟨⟨hp1.1, hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (inv_ne_zero
      ((L.pow.ne_zero _ _ H5)))⟩, ⟨hp1.1, hp2.1, hn2⟩, ?_⟩
  refine eq_of_relation ((P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.sin
      (c + d * x)) (-n) * I.sin (c + d * x) ^ 2) / (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)) ^ 2) hq2 ?_
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X2 + b * X1) n = X4 at *
  generalize eD1 : a * X2 + b * X1 = D1 at *
  generalize eD2 : n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex .complex

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction (derivative% rule10) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * (I.cos (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1 + -1)
      (r := P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * ((a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 1 + -1) (r := (P.pow (I.cos
      (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x) ^ 2)⁻¹) (-1) (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hx1 : P.pow (I.cos (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hx2 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : d * (n + -1 * 1) * ((P.pow (I.cos (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x))⁻¹) ≠ 0 :=
      by
    rw [show d * (n + -1 * 1) * ((P.pow (I.cos (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x))⁻¹) =
        ((n - 1) * d) / (P.pow (I.cos (c + d * x)) (-n) * I.cos (c + d * x)) by
        (generalize P.pow (I.cos (c + d * x)) (-n) = X3 at *; generalize I.cos
          (c + d * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (H1)) (mul_ne_zero ((L.pow_ne H5))
        ((L.pow.ne_zero _ _ H5)))
  refine ⟨⟨hp1.1, hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (inv_ne_zero
      ((L.pow.ne_zero _ _ H5)))⟩, ⟨hp1.1, hp2.1, hn2⟩, ?_⟩
  refine eq_of_relation ((P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * (a ^ 2 + b ^ 2)) / (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ 2)
      (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_relation ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * (I.sin (c + d * x) - 1) * (I.sin (c + d * x) + 1))) / (a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2) hq2 ?_
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X1 + b * X2) n = X4 at *
  generalize eD1 : a * X1 + b * X2 = D1 at *
  generalize eD2 : n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_reduction Laws.complex .complex

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := I.sin (c + d * x)) (e := n) (r := (P.pow (I.sin (c + d * x)) (-n))⁻¹)
      (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := I.sin (c + d * x)) (e := n + -1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * (I.sin (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + 1) (r := P.pow
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := I.sin (c + d * x)) (e := n + 1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * I.sin (c + d * x)) (-1) 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : n ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hx1 : P.pow (I.sin (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn2 : 2 * b * d * n * (P.pow (I.sin (c + d * x)) (-n))⁻¹ ≠ 0 := by
    rw [show 2 * b * d * n * (P.pow (I.sin (c + d * x)) (-n))⁻¹ = (2 * b * d * n) / (P.pow (I.sin
        (c + d * x)) (-n)) by
        (generalize P.pow (I.sin (c + d * x)) (-n) = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1)) (hn1))
        ((L.pow_ne H5))
  refine ⟨⟨hp4.1, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H6,
      hp1.1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.sin
      (c + d * x)) (-n) * I.sin (c + d * x))) / (2 * b * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)))) hq2 ?_
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X2 + b * X1) n = X4 at *
  generalize eD1 : a * X2 + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := I.cos (c + d * x)) (e := n) (r := (P.pow (I.cos (c + d * x)) (-n))⁻¹)
      (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := I.cos (c + d * x)) (e := n + -1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * (I.cos (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + 1) (r := P.pow
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := I.cos (c + d * x)) (e := n + 1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * I.cos (c + d * x)) (-1) 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : n ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hx1 : P.pow (I.cos (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn2 : 2 * a * d * n * (P.pow (I.cos (c + d * x)) (-n))⁻¹ ≠ 0 := by
    rw [show 2 * a * d * n * (P.pow (I.cos (c + d * x)) (-n))⁻¹ = (2 * a * d * n) / (P.pow (I.cos
        (c + d * x)) (-n)) by
        (generalize P.pow (I.cos (c + d * x)) (-n) = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (hn1))
        ((L.pow_ne H5))
  refine ⟨⟨hp4.1, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H6,
      hp1.1, hn2⟩, mul_ne_zero (by norm_num) (H3)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * I.cos (c + d * x))) / (2 * a * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)))) hq2 ?_
  have hx2 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X1 + b * X2) n = X4 at *
  generalize eD1 : a * X1 + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨H7, H8⟩ := hF
  have hz1 : I.sin (c + d * x) ^ (-k1) = (I.sin (c + d * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H7) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.sin (c + d * x)) (e := -(k1 : 𝕜)) (r := (I.sin (c + d * x) ^ k1)⁻¹)
      (-k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.int_pow (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := (k1 : 𝕜)) (r :=
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn1 : b + a * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹) ≠ 0 := by
    rw [show b + a * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹) = ((a * I.cos
        (c + d * x) + b * I.sin (c + d * x))) / (I.sin (c + d * x)) by
        (generalize I.cos (c + d * x) = X2 at *; generalize I.sin
          (c + d * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.pow.ne_zero _ _ H8)) ((L.pow.ne_zero _ _ H7))
  have hp3 := L.int_pow (v := b + a * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) (e := (k1 : 𝕜))
      (r := (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k1 * (I.sin (c + d * x) ^ k1)⁻¹) k1
      (hn1)
      (by push_cast; ring) (by
      rw [show b + a * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹) = (a * I.cos
          (c + d * x) + b * I.sin (c + d * x)) * I.sin (c + d * x) ^ (-1 : ℤ) by
          (generalize I.cos (c + d * x) = X2 at *; generalize I.sin
            (c + d * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (c + d * x)),
            show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨(L.fn.cot_of _ (L.pow.ne_zero _ _ H7)), hp3.1⟩, ?_⟩
  ring

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_reduction Laws.real

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_reduction Laws.complex

end

end OSR.Rubi.S4_1_5

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_5.rule1_complex : OSR.Rubi.S4_1_5.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_5.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_5.rule1, OSR.Rubi.S4_1_5.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_5.rule1_nondegenerate_complex

theorem OSR.Rubi.S4_1_5.rule1_fractional_complex : OSR.Rubi.S4_1_5.rule1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_5.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_5.rule1, OSR.Rubi.S4_1_5.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_5.rule1_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_5.rule23_fractional_complex : OSR.Rubi.S4_1_5.rule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_5.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule23, OSR.Rubi.S4_1_5.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule23])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_5.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_5.rule23_fractional_real : OSR.Rubi.S4_1_5.rule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_5.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule23, OSR.Rubi.S4_1_5.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule23])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_5.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_5.rule23_real : OSR.Rubi.S4_1_5.rule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_5.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule23, OSR.Rubi.S4_1_5.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule23])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule23])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_5.rule23_nondegenerate_real

theorem OSR.Rubi.S4_1_5.rule24_fractional_complex : OSR.Rubi.S4_1_5.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_5.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule24, OSR.Rubi.S4_1_5.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule24])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_5.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_5.rule24_fractional_real : OSR.Rubi.S4_1_5.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_5.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule24, OSR.Rubi.S4_1_5.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule24])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_5.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_5.rule24_real : OSR.Rubi.S4_1_5.rule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_5.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule24, OSR.Rubi.S4_1_5.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule24])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule24])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_5.rule24_nondegenerate_real

theorem OSR.Rubi.S4_1_5.rule3_fractional_complex : OSR.Rubi.S4_1_5.rule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_5.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_5.rule3, OSR.Rubi.S4_1_5.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_5.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_5.rule3_fractional_real : OSR.Rubi.S4_1_5.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_5.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_5.rule3, OSR.Rubi.S4_1_5.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_5.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_5.rule4_complex : OSR.Rubi.S4_1_5.rule4.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_5.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_5.rule4, OSR.Rubi.S4_1_5.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_5.rule4_nondegenerate_complex

theorem OSR.Rubi.S4_1_5.rule4_real : OSR.Rubi.S4_1_5.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_5.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_5.rule4, OSR.Rubi.S4_1_5.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_5.rule4_nondegenerate_real

theorem OSR.Rubi.S4_1_5.rule5_complex : OSR.Rubi.S4_1_5.rule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_5.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_5.rule5, OSR.Rubi.S4_1_5.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_5.rule5_nondegenerate_complex

theorem OSR.Rubi.S4_1_5.rule5_real : OSR.Rubi.S4_1_5.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_5.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_5.rule5, OSR.Rubi.S4_1_5.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_5.rule5_nondegenerate_real

theorem OSR.Rubi.S4_1_5.rule6_complex : OSR.Rubi.S4_1_5.rule6.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_5.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule6, OSR.Rubi.S4_1_5.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_5.rule6_nondegenerate_complex

theorem OSR.Rubi.S4_1_5.rule6_fractional_complex : OSR.Rubi.S4_1_5.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_5.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule6, OSR.Rubi.S4_1_5.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_5.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_5.rule6_fractional_real : OSR.Rubi.S4_1_5.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_5.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule6, OSR.Rubi.S4_1_5.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_5.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_5.rule6_real : OSR.Rubi.S4_1_5.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_5.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_5.rule6, OSR.Rubi.S4_1_5.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_5.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_5.rule6_nondegenerate_real
