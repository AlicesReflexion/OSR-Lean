module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_2_2_7.Proofs1
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_2_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_7

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem listRule10_source_real : listRule10_source.Holds .real := by
  apply Toolkit.substitution_chain_rule listRule10_source.body (listRule10_source.integrals[0]!).2 (listRule10_source.substs[0]!).2 (Toolkit.lp37Algebra_coefficient listRule10_source.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show listRule10_source.conditions[0]! ∈ listRule10_source.conditions by simp [listRule10_source])
  have g1 := guards _ (show listRule10_source.conditions[1]! ∈ listRule10_source.conditions by simp [listRule10_source])
  have g2 := guards _ (show listRule10_source.conditions[2]! ∈ listRule10_source.conditions by simp [listRule10_source])
  normalise [listRule10_source,Toolkit.lp37Algebra_coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 g1 g2 source ⊢
  let a := env "a"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let A := env "A"
  let B := env "B"
  let Q (x:ℝ) := a+c*x^4
  let S := √(Q t)
  let u := t*S⁻¹
  let D := d+e*t^2
  let P (y:ℝ) := d+2*a*e*y^2
  have pq : 0<Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have sn : S≠0 := (Real.sqrt_pos.mpr pq).ne'
  have ss : S^2=Q t := Real.sq_sqrt pq.le
  have nzD : D≠0 := source.2.1.self_of_nhds
  have nz : d≠0 := by
    intro hz; apply g0
    change env "d"=0 at hz
    rw [hz] at g1 ⊢
    linear_combination -g1
  have nzA : a≠0 := by
    intro hz; apply g0
    change env "a"=0 at hz
    rw [hz] at g1 ⊢
    linear_combination g1
  have rel : c*d^2 = a*e^2 := by dsimp [a,c,d,e]; linear_combination g1
  have relB : B*d = -A*e := by dsimp [A,B,d,e]; linear_combination g2
  have phi : d*P u*S^2 = a*D^2 := by
    dsimp [P,u,D]; field_simp [sn]
    rw [ss]; dsimp [Q]; linear_combination t^4*rel
  have pn : P u≠0 := by intro z; rw [z,mul_zero,zero_mul] at phi; exact mul_ne_zero nzA (pow_ne_zero _ nzD) phi.symm
  have nearD := Toolkit.openNonzero (f:=P) (t:=u) (by dsimp [P]; fun_prop) pn
  have dq := (((hasDerivAt_id t).pow 4).const_mul c).const_add a
  have ds := dq.sqrt pq.ne'
  have du := (hasDerivAt_id t).mul (ds.inv sn)
  refine ⟨?_,?_,_,du,?_⟩
  · exact ⟨source.1,source.2.2⟩
  · exact nearD
  · change (A+B*t^2)*(S⁻¹*D⁻¹) = A*(P u)⁻¹ * _
    generalize hy : P u = y at pn phi ⊢
    dsimp only [id] at *
    change _ = A*y⁻¹*(1*S⁻¹ + t*(-(c*(4*t^(4-1)*1)/(2*S))/S^2))
    field_simp [sn,nzD,pn]
    dsimp only [D,Q] at *
    clear * - ss rel relB phi nzD nz nzA
    grobner

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 350000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem listRule11_source_real : listRule11_source.Holds .real := by
  apply Toolkit.pointwise listRule11_source.body (listRule11_source.integrals[0]!).2 (listRule11_source.integrals[1]!).2 (Toolkit.firstCoeff listRule11_source.result) (Toolkit.secondCoeff listRule11_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show listRule11_source.conditions[0]! ∈ listRule11_source.conditions by simp [listRule11_source])
  have g1 := guards _ (show listRule11_source.conditions[1]! ∈ listRule11_source.conditions by simp [listRule11_source])
  have g2 := guards _ (show listRule11_source.conditions[2]! ∈ listRule11_source.conditions by simp [listRule11_source])
  have g3 := guards _ (show listRule11_source.conditions[3]! ∈ listRule11_source.conditions by simp [listRule11_source])
  normalise [listRule11_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 g3 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g1
    rw [hz] at g2 ⊢
    linear_combination -g2
  have he : env "e" ≠ 0 := by
    intro hz
    apply g1
    rw [hz] at g2 ⊢
    linear_combination g2
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact ⟨hd,he⟩
  · generalize root_eq : √(env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,he,hq,hr]
    rw [← sum_eq]
    ring

theorem listRule12_source_real : listRule12_source.Holds .real := by
  apply Toolkit.pointwise listRule12_source.body (listRule12_source.integrals[0]!).2 (listRule12_source.integrals[1]!).2 (Toolkit.firstCoeff listRule12_source.result) (Toolkit.secondCoeff listRule12_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show listRule12_source.conditions[0]! ∈ listRule12_source.conditions by simp [listRule12_source])
  have g1 := guards _ (show listRule12_source.conditions[1]! ∈ listRule12_source.conditions by simp [listRule12_source])
  have g2 := guards _ (show listRule12_source.conditions[2]! ∈ listRule12_source.conditions by simp [listRule12_source])
  normalise [listRule12_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g0
    rw [hz] at g1 ⊢
    linear_combination -g1
  have he : env "e" ≠ 0 := by
    intro hz
    apply g0
    rw [hz] at g1 ⊢
    linear_combination g1
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact ⟨hd,he⟩
  · generalize root_eq : √(env "a" + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,he,hq,hr]
    rw [← sum_eq]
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

/-- `rubi1227r15` with the condition `e ≠ 0`. -/
def listRule15_nondegenerate : CRule :=
  { listRule15 with
    id := listRule15.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1))))] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.7 #15: splitting into two integrals. -/
theorem rubi1227r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule15_nondegenerate.conditions
      listRule15_nondegenerate.body
        listRule15_nondegenerate.result
      listRule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule15_nondegenerate, listRule15, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, ⟨hn4, ho1⟩, hn5⟩ := hcs
  have hn4 := K.ne_of_closed_neg_one hn4
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : c * d ^ 2 + -(a * e ^ 2) = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz3
  grind

theorem listRule15_nondegenerate_fractional_real : listRule15_nondegenerate.HoldsF .real
  :=
  rubi1227r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem listRule15_nondegenerate_fractional_complex : listRule15_nondegenerate.HoldsF
  .complex :=
  rubi1227r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

end

end OSR.Rubi.S1_2_2_7

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_7.listRule15_fractional_complex : OSR.Rubi.S1_2_2_7.listRule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_7.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_7.listRule15, OSR.Rubi.S1_2_2_7.rule21_nondegenerate, OSR.Rubi.S1_2_2_7.rule21]) (by simp)
    OSR.Rubi.S1_2_2_7.rule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_7.listRule15_fractional_real : OSR.Rubi.S1_2_2_7.listRule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_7.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_7.listRule15, OSR.Rubi.S1_2_2_7.rule21_nondegenerate, OSR.Rubi.S1_2_2_7.rule21]) (by simp)
    OSR.Rubi.S1_2_2_7.rule21_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule16_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule16.conditions listRule16.body listRule16.result listRule16.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule16, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule16_fractional_real : listRule16.HoldsF .real := listRule16_linear Laws.real

theorem listRule16_fractional_complex : listRule16.HoldsF .complex := listRule16_linear Laws.complex

end

end OSR.Rubi.S1_2_2_7
