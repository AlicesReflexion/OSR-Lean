module

public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_2_1_2.Proofs3
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_1.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section

attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

open Lean.Parser.Tactic

local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem listRule97_source_real : listRule97_source.Holds .real := by
  apply Toolkit.substitution_chain_rule listRule97_source.body (listRule97_source.integrals[0]!).2 (listRule97_source.substs[0]!).2 (Toolkit.lp37Algebra_coefficient listRule97_source.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show listRule97_source.conditions[0]! ∈ listRule97_source.conditions by simp [listRule97_source])
  have g1 := guards _ (show listRule97_source.conditions[1]! ∈ listRule97_source.conditions by simp [listRule97_source])
  normalise [listRule97_source,Toolkit.lp37Algebra_coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 g1 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let Q (x:ℝ) := a+b*x+c*x^2
  let L := d+e*t
  let B := b*e + -(2*c*d)
  let N (x:ℝ) := 2*a*e+ -(b*d)+B*x
  let P := 4*c*d^2-4*b*d*e+4*a*e^2
  have pq : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have ln : L≠0 := source.2.1.self_of_nhds
  have discr : P*Q t-(N t)^2 = L^2*(4*a*c-b^2) := by dsimp [P,Q,N,B,L]; ring
  have dg : 4*a*c-b^2≠0 := by
    intro z; apply g0
    dsimp [a,b,c] at z
    linear_combination -z
  have dn := Toolkit.hasDerivAt_real_linear (2*a*e+ -(b*d)) B t
  have dq := S1_2_1.quadraticDeriv a b c t
  have D := S1_2_1.quotientChart (Q:=Q) (N:=N) (l:=L) (p:=P) (k:=-2) dq dn pq ln
    (discr ▸ mul_ne_zero (pow_ne_zero _ ln) dg) (by dsimp [P,Q,N,B,L]; ring)
  obtain ⟨near,v,hd,eqv⟩ := D
  refine ⟨?_,?_,v,?_,?_⟩
  · exact ⟨source.1,source.2.2⟩
  · simpa only [P,N,B,Q,a,b,c,d,e,sub_eq_add_neg] using near
  · exact hd
  · simpa only [N,B,Q,a,b,c,d,e,P,L,sub_eq_add_neg,mul_inv_rev,neg_mul] using eqv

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

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pfLinQuad_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule79.conditions listRule79.body listRule79.result
      listRule79.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.Statements.Helpers.detQ (.int 0)) (by simp [listRule79])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule79, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [listRule79, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [listRule79, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hK]
  · simp only [listRule79, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [listRule79, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at ht
    obtain ⟨hA, hB⟩ := ht
    have hfun : (fun w => eval I (recEnv env (listRule79.integrals.map (·.1)) Φ "x" w)
        listRule79.result) = fun w => env "e" ^ 2 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + 1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule79, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [listRule79, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    field_simp
    rw [div_eq_one_iff_eq (fun h => hK (by linear_combination h))]
    ring

theorem listRule79_real : listRule79.Holds .real := pfLinQuad_holds Interp.real

theorem listRule79_complex : listRule79.Holds .complex := pfLinQuad_holds Interp.complex

theorem pfLinTrinom_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule78.conditions listRule78.body listRule78.result
      listRule78.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.Statements.Helpers.detT (.int 0)) (by simp [listRule78])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule78, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [listRule78, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [listRule78, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hK]
  · simp only [listRule78, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [listRule78, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at ht
    obtain ⟨hA, hB⟩ := ht
    have hfun : (fun w => eval I (recEnv env (listRule78.integrals.map (·.1)) Φ "x" w)
        listRule78.result) = fun w => env "e" ^ 2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + 1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule78, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [listRule78, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    field_simp
    rw [div_eq_one_iff_eq (fun h => hK (by linear_combination h))]
    ring

theorem listRule78_real : listRule78.Holds .real := pfLinTrinom_holds Interp.real

theorem listRule78_complex : listRule78.Holds .complex := pfLinTrinom_holds Interp.complex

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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.1.2 #87: `√(b x + c x²) = √(b x) √(1 + c x / b)` where `c < 0` and the left side is
positive. -/
theorem listRule87_fractional_real : listRule87.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule87.conditions
    listRule87.body listRule87.result
      listRule87.integrals
  intro env hcs t hF
  simp [listRule87, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  have hc : c < 0 := hcs.2.2.2.1
  obtain ⟨hD, hR, hS⟩ := hF
  have hQ : ∀ᶠ x in 𝓝 t, 0 < b * x + c * x ^ 2 := hS.mono fun x h => by
    apply Real.sqrt_ne_zero'.1
    rcases h with h | h | h; exacts [h, h.ne', h.1]
  have hP := hQ.mono fun x h => split_q hc h
  refine ⟨⟨hD, ⟨hP.mono fun x h => h.2.1.le, Or.inl hP.self_of_nhds.1,
    hP.mono fun x h => h.2.2.1.le⟩, hP.mono fun x h =>
      Or.inl ⟨Real.sqrt_ne_zero'.2 h.2.1, Real.sqrt_ne_zero'.2 h.2.2.1⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨-, hbx, -, e⟩ := hP.self_of_nhds
  rw [e, Real.sqrt_mul hbx.le]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

end OSR.Rubi.S1_2_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/
