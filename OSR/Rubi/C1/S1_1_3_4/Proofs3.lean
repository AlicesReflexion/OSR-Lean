module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_3_4.Lemmas
public import OSR.Rubi.C1.S1_1_3_4.Proofs1
public import OSR.Rubi.C1.S1_1_3_4.Proofs4
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule57_real : rule57.Holds .real := by
  apply S1.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rule57,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule57,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule57,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rule57,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rule57])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [rule57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [rule57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight,w0] at sourceW
    normalise [rule57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight,w0]
    constructor
    · tauto
    · ring

end

section
open OSR OSR.Calculus

def rule55_nondegenerate : CRule := {rule55 with
  id := rule55.id ++ "_nondegenerate", conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))] ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1134c55Nondeg_proof  (I : Interp K) (root_sq : ∀u, I.rootDefined u 2 → (I.root u 2)^2=u) : AntiderivRecHolds I "x" rule55_nondegenerate.conditions rule55_nondegenerate.body rule55_nondegenerate.result rule55_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "b") ≠ 0 := by
    have H := guards (rule55_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    simpa [rule55_nondegenerate,rule55,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rule55_nondegenerate,rule55,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule55_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule55_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((1:K)*((env "b")⁻¹)))).add (h2.const_mul (((-1):K)*((env "a")*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4]
        obtain ⟨⟨he,_⟩,ha,hb⟩ := hs
        have sq := root_sq _ he
        generalize eA : I.root (env "a"+env "b"*t^4) 2 = A at ha sq ⊢
        generalize eB : I.root (env "c"+env "d"*t^4) 2 = B at hb ⊢
        field_simp [ha,hb,guard]
        linear_combination -sq

theorem rule55_nondegenerate_real : rule55_nondegenerate.Holds .real := r1134c55Nondeg_proof _ (fun _ hu => Real.sq_sqrt hu.2)

theorem rule55_nondegenerate_complex : rule55_nondegenerate.Holds .complex := r1134c55Nondeg_proof _ (fun u _ => by show OSR.FnC.sqrt u ^ 2 = u; exact Complex.cpow_ofNat_inv_pow u 2)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem r1134c70_proof [CharZero K] (I : Interp K) : AntiderivRecHolds I "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have det : env "b"*env "c" + -(env "a"*env "d")≠0 := by
    have tmp := guards (rule70.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule70,Cond.Holds,Defined,eval,im,i2,i3,i4] from tmp
  have branches : env "m"=env "n" ∨ env "m"=2*env "n" + -1 := by
    have tmp := guards (rule70.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule70,Cond.Holds,Defined,eval,im,i2,i3,i4] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule70,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn] at hs
  have vn := (I.toInt?_eq _ _).1 hn
  have sm : I.toInt? (env "m"+ -env "n")=some (jm-jn) := (I.toInt?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  have cases : jm=jn ∨ jm=2*jn-1 := by
    rcases branches with h|h
    · left; exact_mod_cast (vm.symm.trans (h.trans vn))
    · right
      exact_mod_cast (show (jm:K)=2*(jn:K)-1 by rw [←vm,←vn,h];ring)
  constructor
  · intro j mem
    esimp [rule70,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at h ⊢
    all_goals
      have drop := (Lp46AlgebraKernels.split_power z jm jn (by grind) cases).1
      grind
  · intro Φ slopes
    have h1 := slopes (rule70.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule70.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm,recEnv,det]
    · have h := (h1.const_mul (((-1:K)*(env "a")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at hs
      convert h using 1
      · funext z
        esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm,recEnv]
      · esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm]
        obtain ⟨_,_,ha,hb⟩ := hs
        rw [(Lp46AlgebraKernels.split_power t jm jn (by grind) cases).2]
        generalize eA : env "a"+env "b"*t^jn=A at ha ⊢
        generalize eB : env "c"+env "d"*t^jn=B at hb ⊢
        generalize eD : env "b"*env "c"+ -(env "a"*env "d")=Dval at det ⊢
        field_simp [ha,hb,det]
        subst A B Dval
        ring

theorem rule70_real : rule70.Holds .real := r1134c70_proof _

theorem rule70_complex : rule70.Holds .complex := r1134c70_proof _

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pfPowerWeighted_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule71.conditions rule71.body
      rule71.result rule71.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.Statements.Helpers.detBC (.int 0)) (by simp [rule71])
  simp [Cond.Holds, Defined, eval] at hK
  rcases hm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule71, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule71, Defined, eval, hn] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule71, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule71, Defined, eval, Toolkit.toInt_neg_one, hm, hn] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rule71, Defined, eval, recEnv, Toolkit.toInt_neg_one, hK]
  · simp only [rule71, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule71, Defined, eval, Toolkit.toInt_neg_one, hm, hn] at ht
    have hA : ¬ env "a" + env "b" * t ^ n = 0 := by tauto
    have hB : ¬ env "c" + env "d" * t ^ n = 0 := by tauto
    have hfun : (fun w => eval I (recEnv env (rule71.integrals.map (·.1)) Φ "x" w)
        rule71.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule71, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule71, eval, Toolkit.toInt_neg_one, hm, hn]
    field_simp
    ring

theorem rule71_real : rule71.Holds .real := pfPowerWeighted_holds Interp.real

theorem rule71_complex : rule71.Holds .complex := pfPowerWeighted_holds Interp.complex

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.4 #64: rewriting as the same integral. -/
theorem rubi1134r64_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule72.conditions
      rule72.body rule72.result
      rule72.integrals := by
  intro env hcs t hF
  simp [rule72, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule72_fractional_real : rule72.HoldsF .real :=
  rubi1134r64_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule72_fractional_complex : rule72.HoldsF .complex :=
  rubi1134r64_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rule79_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "mn" = mn, env "q" = q at *
  obtain ⟨rfl, k, rfl⟩ := hc
  obtain ⟨⟨hm, hn, hA⟩, -, hC⟩ := hF
  have hC0 := L.pow.ne_zero _ _ hC
  have en : -1 * n = -n := by ring
  rw [en, L.pow_neg hn] at hC0
  have hX := L.pow_ne hn
  have he : d + c * P.pow x n = P.pow x n * (c + d * (P.pow x n)⁻¹) := by field_simp; ring
  have hY : d + c * P.pow x n ≠ 0 := he ▸ mul_ne_zero hX hC0
  obtain ⟨m1, m2⟩ := L.alg.mul_int x n k hn
  have e3 : m + -1 * n * (k : 𝕜) = m + n * ((-k : ℤ) : 𝕜) := by push_cast; ring
  obtain ⟨n1, n2⟩ := L.alg.mul_int x n (-k) hn
  obtain ⟨a1, a2⟩ := L.alg.add x m _ hm n1
  refine ⟨⟨⟨by rw [e3]; exact a1, hn, hA⟩, hn, (L.dom_int k).2 hY⟩, ?_⟩
  rw [e3, en, L.pow_neg hn, a2, n2, he, L.pow_int, L.pow_int, mul_zpow, zpow_neg]
  have hZ := zpow_ne_zero k hX
  field_simp

theorem rule79_fractional_real : rule79.HoldsF .real := rule79_linear Laws.real

theorem rule79_fractional_complex : rule79.HoldsF .complex := rule79_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor _root_.OSR.Toolkit.Statements.scaled
  _root_.OSR.Toolkit.Statements.binomialBody _root_.OSR.Toolkit.Statements.binomialInts _root_.OSR.Rubi.S1_1_3_4.rule11_nondegenerate
  _root_.OSR.Rubi.S1_1_3_4.rule22_nondegenerate _root_.OSR.Rubi.S1_1_3_4.rule23_nondegenerate
  _root_.OSR.Rubi.S1_1_3_4.listRule29_nondegenerate _root_.OSR.Rubi.S1_1_3_4.rubi1134r16Denominator
  _root_.OSR.Rubi.S1_1_3_4.rubi1134r16ExponentCondition _root_.OSR.Rubi.S1_1_3_4.rubi1134r27Denominator
  _root_.OSR.Rubi.S1_1_3_4.rubi1134r28Denominator _root_.OSR.Rubi.S1_1_3_4.rubi1134r29Denominator
  _root_.OSR.Rubi.S1_1_3_4.rule55
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem real_root (u : ℝ) (hu : Interp.real.rootDefined u 2) :
    Interp.real.root u 2 ^ 2 = u := Real.sq_sqrt hu.2

theorem complex_root (u : ℂ) (_ : Interp.complex.rootDefined u 2) :
    Interp.complex.root u 2 ^ 2 = u := Complex.cpow_ofNat_inv_pow _ 2

omit [CharZero 𝕜] in
/-- Release #57: the substitution `u = 1 / x`. -/
theorem r1134c57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule57.conditions rule57.body
      rule57.result rule57.integrals rule57.substs := by
  intro env hcs t hF
  simp [rule57, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, K.pow_int] at *
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have i1 := K.int_defined_nhds hi (-N)
  have i2 := K.int_defined_nhds hi (M + 2)
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i2, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem rule57_fractional_real : rule57.HoldsF .real :=
  r1134c57_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule57_fractional_complex : rule57.HoldsF .complex :=
  r1134c57_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #70: partial fractions in `x^n`. -/
theorem r1134c70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body
      rule70.result rule70.integrals := by
  intro env hcs t hF
  simp [rule70, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hr, hm⟩ := hcs
  obtain ⟨-, hN, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * P.pow x n ≠ 0 ∧ c + d * P.pow x n ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  have hp (x : 𝕜) (h : P.powDefined x n) :
      P.powDefined x (m + -n) ∧ P.pow x m = P.pow x (m + -n) * P.pow x n := by
    have hx := K.ne_zero _ _ h
    rcases hm with rfl | rfl
    · have h0 := K.int_defined x 0 hx
      have h1 := K.pow_int x 0
      rw [Int.cast_zero] at h0 h1
      rw [add_neg_cancel, h1, zpow_zero, one_mul]
      exact ⟨h0, rfl⟩
    · rw [show 2 * n + -1 + -n = n + -1 by ring, show 2 * n + -1 = n + n * ((1 : ℤ) : 𝕜) + -1 by
        push_cast; ring, K.pow_add_neg_one _ hx, K.pow_add_neg_one _ hx, (combine x n n 1 h h).2,
        zpow_one]
      exact ⟨K.defined_add_neg_one h, by ring⟩
  have hM := hN.mono fun x h => (hp x h).1
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hM, hN, hz.mono fun x h => Or.inl h.1⟩, hM, hN, hz.mono fun x h => Or.inl h.2⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(a * (b * c + -(a * d))⁻¹))).add (h2.const_mul (c * (b * c + -(a * d))⁻¹))
    using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [(hp t hN.self_of_nhds).2]
  generalize P.pow t (m + -n) = X
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rule70_fractional_real : rule70.HoldsF .real :=
  r1134c70_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule70_fractional_complex : rule70.HoldsF .complex :=
  r1134c70_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- Release #55: `x^4 = ((a + b x^4) - a) / b` next to two square roots. -/
theorem r1134c55Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u) :
    AntiderivRecHoldsF I P "x" rule55_nondegenerate.conditions rule55_nondegenerate.body
      rule55_nondegenerate.result rule55_nondegenerate.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rule55_nondegenerate])
  simp [CondF, DefinedF, evalF] at hb
  simp [rule55_nondegenerate, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, I.root (a + b * x ^ 4) 2 ≠ 0 ∧ I.root (c + d * x ^ 4) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hR0, hQ0⟩ := hz.self_of_nhds
  have hR2 := root _ hR.self_of_nhds
  refine ⟨⟨⟨hR, hQ, hz.mono fun x h => Or.inl h.2⟩, ⟨hR, hQ⟩, hD⟩, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul b⁻¹).add (h2.const_mul (-(a * b⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (a + b * t ^ 4) 2 = R at *
  generalize I.root (c + d * t ^ 4) 2 = Q at *
  field_simp
  linear_combination -hR2

theorem rule55_nondegenerate_fractional_real : rule55_nondegenerate.HoldsF .real :=
  r1134c55Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_root

theorem rule55_nondegenerate_fractional_complex : rule55_nondegenerate.HoldsF .complex :=
  r1134c55Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule77_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule77.x rule77.conditions rule77.body rule77.result
      rule77.integrals rule77.substs :=
  antiderivSubstHoldsF_affine_pow K "v0" "v1" "m" (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 2) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .mul_right (.mul_right (.var_pow K hb (hc _ (List.mem_of_getElem? (i := 0)
    rfl))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by
    decide)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    .linear_self (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem rule77_fractional_real : CRule.HoldsF rule77 .real :=
  rule77_substF PowerCalc.real PowerAlg.real

theorem rule77_fractional_complex : CRule.HoldsF rule77 .complex :=
  rule77_substF PowerCalc.complex PowerAlg.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule63_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule63.x rule63.conditions rule63.body rule63.result
      rule63.integrals rule63.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 1) rfl))).1)
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1) rfl))) trivial rfl)))
    (.var rfl) (by decide))

theorem rule63_fractional_real : CRule.HoldsF rule63 .real :=
  rule63_substF PowerCalc.real PowerAlg.real

theorem rule63_fractional_complex : CRule.HoldsF rule63 .complex :=
  rule63_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_1_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_4.rule55_complex : OSR.Rubi.S1_1_3_4.rule55.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_4.rule55_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_4.rule55, OSR.Rubi.S1_1_3_4.rule55_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_4.rule55_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_4.rule55_fractional_complex : OSR.Rubi.S1_1_3_4.rule55.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_4.rule55_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_4.rule55, OSR.Rubi.S1_1_3_4.rule55_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_4.rule55_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_4.rule55_fractional_real : OSR.Rubi.S1_1_3_4.rule55.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_4.rule55_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_4.rule55, OSR.Rubi.S1_1_3_4.rule55_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_4.rule55_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_4.rule55_real : OSR.Rubi.S1_1_3_4.rule55.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_4.rule55_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_4.rule55, OSR.Rubi.S1_1_3_4.rule55_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_4.rule55_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule54_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule54, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H6, H7⟩ := hF
  have hr1 : c + d * x ^ 4 ≠ 0 := L.radicand_pow (a := c) (b := d) 3 (f := fun y => c + d * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H2 H3
  have hn2 : (a + b * x ^ 4) * I.root (c + d * x ^ 4) 2 ≠ 0 := by
    rw [show (a + b * x ^ 4) * I.root (c + d * x ^ 4) 2 = I.root (c + d * x ^ 4) 2 * (a + b
        * x ^ 4) by ring]
    exact mul_ne_zero ((L.root_ne H6 hr1)) (H7)
  refine ⟨⟨⟨H6, (L.root_ne H6 hr1)⟩, H6, hn2⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 4) 2 ≠ 0 := (L.root_ne H6 hr1)
  have hs1 := L.root_sq _ H6
  generalize I.root (c + d * x ^ 4) 2 = X1 at *
  obtain rfl : c = -(d * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule54_fractional_real : rule54.HoldsF .real := rule54_linear NearLaws.real

theorem rule54_fractional_complex : rule54.HoldsF .complex := rule54_linear NearLaws.complex

end

end OSR.Rubi.S1_1_3_4

namespace OSR.Rubi.S1_1_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule71_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule71.conditions rule71.body
      rule71.result rule71.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule71, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rule71_fractional_real : rule71.HoldsF .real := rule71_linear Laws.real

theorem rule71_fractional_complex : rule71.HoldsF .complex := rule71_linear Laws.complex

end
end OSR.Rubi.S1_1_3_4
