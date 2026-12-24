module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.IntegerPowerProducts
public import OSR.Toolkit.ExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

variable [CharZero K]

end

section

open OSR OSR.Calculus Filter Topology

open Lean.Parser.Tactic

local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])
set_option maxHeartbeats 1000000
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def rule28_nondegenerate : CRule := {rule28 with
  id := rule28.id++"_nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)]}

omit [CharZero K] in
theorem r1213c28_proof (I : Interp K) : AntiderivHoldsUnder I "x" rule28_nondegenerate.conditions rule28_nondegenerate.body rule28_nondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e"*(env "m"+(2*env "p")+3))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)) (by simp [rule28_nondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "e"*env "g"*(env "m"+env "p"+2))+(2*env "c"*((env "d"*env "g"*(env "p"+1))+((-1)*env "e"*env "f"*(env "m"+(2*env "p")+3)))))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))))) (.int (0))) (by simp [rule28,rule28_nondegenerate])).2.2
    simpa [eval] using H
  have eq1 : ((env "e"*((env "c"*(env "f"^2))+((-1)*env "b"*env "f"*env "g")+(env "a"*(env "g"^2)))*(env "m"+1))+(((2*env "c"*env "f")+((-1)*env "b"*env "g"))*((env "e"*env "f")+((-1)*env "d"*env "g"))*(env "p"+1)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0))) (by simp [rule28,rule28_nondegenerate])).2.2
    simpa [eval,cast2] using H
  let u0 (z:K) := (env "d"+(env "e"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rule28.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "d":K))).add ((((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*z)+(env "c"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rule28.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((env "b"+(2*env "c"*t))) t := by
    convert (((((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul ((hasDerivAt_id' t)))))).add ((((hasDerivAt_const t (env "c":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "g":K))).pow 2).mul (der0)).mul (der1)
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (1)*((env "d"+(env "e"*t))^jm)*((env "a"+(env "b"*t)+(env "c"*(t^2)))^jp)*eq1 + ((env "f"+(env "g"*t)))*((env "d"+(env "e"*t))^jm)*((env "a"+(env "b"*t)+(env "c"*(t^2)))^jp)*eq0

theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real := r1213c28_proof Interp.real

theorem rule28_nondegenerate_complex : rule28_nondegenerate.Holds .complex := r1213c28_proof Interp.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1213c36_real_active : Toolkit.lp52AlgebraBounds_Active Interp.real rule36 := by
  let sample : String → ℝ := fun s => if s="m" then -1 else if s="b" then 2 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]; constructor <;> positivity
  · projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]

theorem r1213c36_no_guard_repair (extra : List Cond) (env : String → ℝ) (t : ℝ)
    (gs : ∀ c ∈ rule36.conditions ++ extra,c.Holds Interp.real env)
    (src : ∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) rule36.body) :
    ¬ ({rule36 with conditions := rule36.conditions ++ extra} : CRule).Holds .real := by
  apply not_antiderivRecHolds_integrand env t gs src
  refine ⟨rule36.integrals[0], List.getElem_mem .., ?_⟩
  have gm := gs rule36.conditions[1] (List.mem_append_left _ (List.getElem_mem ..))
  projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none] at gm
  obtain ⟨k,hk⟩ := gm
  have half : intValue? (env "m"+1/2)=none := by rw [(intValue?_eq _ _).1 hk,Toolkit.splitInt]
  projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,half]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule36_counterexample_real : ¬ rule36.Holds .real := by
  obtain ⟨env,gs,src,_⟩ := r1213c36_real_active
  exact r1213c36_no_guard_repair [] env 1 (by simpa using gs) src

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

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.IntegrationNum1.Helpers (migrated)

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

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem r1213c28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
      rule28_nondegenerate.result := by
  intro env hcs t hF
  simp [rule28_nondegenerate, rule28, CondF, DefinedF, evalF, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨eq0, eq1, hnz⟩ := hcs
  obtain ⟨hs, ⟨hc, he⟩, -⟩ := hnz
  obtain ⟨hL, hQ⟩ := hF
  let D := c * e * (m + 2 * p + 3)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hc he) hs
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl ⟨⟨hc, he⟩, hs⟩⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2) (K.defined_add_one hQ.self_of_nhds) (Toolkit.hasDerivAt_quadratic_of a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (g ^ 2)).mul h2).mul_const D⁻¹ using 1
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  linear_combination X * Y * eq1 + X * Y * (f + g * t) * eq0

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
  r1213c28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex :=
  r1213c28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)

open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)

open OSR.Lp48AlgebraKernels (proportional)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

end

end OSR.Rubi.S1_2_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_3.rule28_complex : OSR.Rubi.S1_2_1_3.rule28.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_3.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule28, OSR.Rubi.S1_2_1_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_3.rule28_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_3.rule28_fractional_complex : OSR.Rubi.S1_2_1_3.rule28.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_3.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule28, OSR.Rubi.S1_2_1_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_3.rule28_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_3.rule28_fractional_real : OSR.Rubi.S1_2_1_3.rule28.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_3.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule28, OSR.Rubi.S1_2_1_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_3.rule28_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_3.rule28_real : OSR.Rubi.S1_2_1_3.rule28.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_3.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule28, OSR.Rubi.S1_2_1_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_3.rule28_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_old_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule29_old.conditions rule29_old.body rule29_old.result rule29_old.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule29_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, rfl, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h1
  have h5 := L.pow.ne_zero _ _ h3
  have e1 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by
    linear_combination -x * hq1 - x ^ 2 * hq2
  rw [e1]
  have p1 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  rw [p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h2, p3.1⟩, by ring⟩

theorem rule29_old_fractional_real : rule29_old.HoldsF .real := rule29_old_linear NearLaws.real

theorem rule29_old_fractional_complex : rule29_old.HoldsF .complex := rule29_old_linear NearLaws.complex

end

end OSR.Rubi.S1_2_1_3

namespace OSR.Rubi.S1_2_1_3

section

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result
      rule36.integrals := by
  refine L.reduction_near (derivative% rule36) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule36,
    Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -, -, hd, he, -, -, -, hc0⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hv := L.pow.ne_zero _ _ H1
  have hf : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination (-x) * hq
  have hl : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h
    by_cases hD : b ^ 2 - 4 * a * c = 0
    · have h1 : (c * d ^ 2 - a * e ^ 2) ^ 2 = 0 := by
        linear_combination d ^ 2 * e ^ 2 * hD + (c * d ^ 2 + a * e ^ 2 + b * d * e) * hq
      have h2 : c * d ^ 2 - a * e ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
      have h3 : a * e + c * x * d = 0 := by
        field_simp at h
        linear_combination h
      exact mul_ne_zero (mul_ne_zero hc0 hd) hv (by linear_combination h2 + e * h3)
    · exact E.quadratic a b c x (hN.mono fun v hv => hv.2) hD (by rw [hf, h, mul_zero])
  have hQ : a + b * x + c * x ^ 2 ≠ 0 := hf ▸ mul_ne_zero hv hl
  have hp1 := L.int_pow (v := d + e * x) (e := (k : 𝕜)) (r := (d + e * x) ^ k) k hv
    (by push_cast; ring) rfl
  have hp2 := L.int_pow (v := a * d⁻¹ + c * x * e⁻¹) (e := -1 * (k : 𝕜))
    (r := (a * d⁻¹ + c * x * e⁻¹) ^ (-k)) (-k) hl (by push_cast; ring) rfl
  have hp3 := L.half_pow (v := a + b * x + c * x ^ 2) (e := (k : 𝕜) + 1 * 2⁻¹)
    (r := I.root (a + b * x + c * x ^ 2) 2 *
      ((d + e * x) ^ k * (a * d⁻¹ + c * x * e⁻¹) ^ k)) k (L.root_pow _ _ H3 hQ)
    (by push_cast; ring) (by rw [← mul_zpow, ← hf])
  have hz : (a * d⁻¹ + c * x * e⁻¹) ^ (-k) * (a * d⁻¹ + c * x * e⁻¹) ^ k = 1 := by
    rw [← zpow_add₀ hl, neg_add_cancel, zpow_zero]
  refine ⟨by tauto, ?_⟩
  rw [hp1.2, hp2.2, hp3.2]
  linear_combination ((d + e * x) ^ k * P.pow (f + g * x) n * I.root (a + b * x + c * x ^ 2) 2) * hz

theorem rule36_fractional_real : rule36.HoldsF .real :=
  rule36_reduction Laws.real .real

theorem rule36_fractional_complex : rule36.HoldsF .complex :=
  rule36_reduction Laws.complex .complex

end

end

end OSR.Rubi.S1_2_1_3
