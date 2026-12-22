module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_4

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1124c50_proof (I : Interp K) : AntiderivRecHolds I "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*env "c")+(((-1):K)*env "a"*env "d"))≠0 := by
    have h := guards (rule50.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rule50,Cond.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [rule50,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule50,Toolkit.determinantGuard,Defined,eval,im,i2] at h ⊢
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.1,h.2.2⟩
  · intro Φ slopes
    have h1 := slopes (rule50.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule50.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule50,Toolkit.determinantGuard,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule50,Toolkit.determinantGuard,Defined,eval,im,i2,recEnv,guard]
    · have h := ((h1.const_mul ((env "b"*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))).add (h2.const_mul (((-1):K)*(env "d"*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))))
      have source0 := source.self_of_nhds
      simplifyExpr [rule50,Toolkit.determinantGuard,Defined,eval,im,i2] at source0
      obtain ⟨_,ha,hb⟩ := source0
      convert h using 1
      · funext z
        simplifyExpr [rule50,Toolkit.determinantGuard,Defined,eval,im,i2,recEnv]
      · simplifyExpr [rule50,Toolkit.determinantGuard,Defined,eval,im,i2]
        generalize eqA : env "a" + env "b"*t^2 = A at ha ⊢
        generalize eqB : env "c" + env "d"*t^2 = B at hb ⊢
        generalize eqD : env "b"*env "c"+ -(env "a"*env "d") = D at guard ⊢
        field_simp [ha,hb,guard]
        subst A B D
        ring

theorem rule50_real : rule50.Holds .real := r1124c50_proof _

theorem rule50_complex : rule50.Holds .complex := r1124c50_proof _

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

theorem r1124c49_proof   : AntiderivRecHolds Interp.real "x" rule49.conditions rule49.body rule49.result rule49.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule49,Defined,eval,im,i2,i3,i4,Interp.real,hm] at hs
  have vm := (intValue?_eq _ _).1 hm
  have sm : intValue? (env "m"+(-2:ℝ))=some (jm+(-2:ℤ)) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have det : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have tmp := guards (rule49.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule49,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have lb : 2 ≤ env "m" := by
    have tmp := guards (rule49.conditions[1]) (by exact List.getElem_mem ..)
    esimp [rule49,Cond.Holds,Defined,eval,i2,im,Interp.real] at tmp
    rcases tmp with h | h <;> linarith
  have lower : 2≤jm := by exact_mod_cast (show (2:ℝ)≤jm by rwa [←vm])
  constructor
  · intro j mem
    esimp [rule49,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule49.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule49.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm,recEnv,det]
    · have h := (h1.const_mul (((-1:ℝ)*(env "a")*((env "e")^2)*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((env "e")^2)*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm] at hs
      convert h using 1
      · funext z
        esimp [rule49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm,recEnv]
      · esimp [rule49,Defined,eval,im,i2,i3,i4,Interp.real,hm,sm]
        rw [Toolkit.zpow_eq_zpow_add_neg_two_mul (env "e"*t) jm lower]
        obtain ⟨_,ha,hb⟩ := hs
        generalize eA : env "a"+env "b"*t^2 = A at ha ⊢
        generalize eB : env "c"+env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = detVal at det ⊢
        field_simp [ha,hb,det]
        subst A B detVal
        ring

theorem rule49_real : rule49.Holds .real := r1124c49_proof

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi1124r49` with the condition `a ≠ 0`. -/
def rule31_nondegenerate : CRule :=
  { rule31 with
    id := rule31.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #49: raising `m` by 2. -/
theorem rubi1124r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule31_nondegenerate.conditions
      rule31_nondegenerate.body
        rule31_nondegenerate.result
      rule31_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule31_nondegenerate, rule31, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule31_nondegenerate_fractional_real : rule31_nondegenerate.HoldsF .real
  :=
  rubi1124r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule31_nondegenerate_fractional_complex : rule31_nondegenerate.HoldsF
  .complex :=
  rubi1124r49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_2_4.rule2 _root_.OSR.Rubi.S1_1_2_4.rule3 _root_.OSR.Rubi.S1_1_2_4.rule22
  _root_.OSR.Rubi.S1_1_2_4.rule11 _root_.OSR.Toolkit.scaleGuard
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #49: partial fractions, lowering the exponent of `e x`. -/
theorem r1124c49_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule49.conditions rule49.body
      rule49.result rule49.integrals := by
  intro env hcs t hF
  simp [rule49, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, -, -⟩ := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_neg_two hx
  have he := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (-(a * e ^ 2 * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (c * e ^ 2 * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_two m hX0]
  generalize P.pow (e * t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem rule49_fractional_real : rule49.HoldsF .real :=
  r1124c49_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule49_fractional_complex : rule49.HoldsF .complex :=
  r1124c49_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #50: partial fractions. -/
theorem r1124c50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body
      rule50.result rule50.integrals := by
  intro env hcs t hF
  simp [rule50, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (b * (b * c + -(a * d))⁻¹)).add
    (h2.const_mul (-(d * (b * c + -(a * d))⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize P.pow (e * t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem rule50_fractional_real : rule50.HoldsF .real :=
  r1124c50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule50_fractional_complex : rule50.HoldsF .complex :=
  r1124c50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, Hg1, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H7, H8⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : a ^ (k1 - 1) = a ^ k1
      * a⁻¹ := zpow_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := -1 * a) (e := 2 * (k1 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ * (a ^ k1 * a⁻¹)) (k1 - 1) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * a = (-1 : 𝕜) * a by ring, mul_zpow, hz2, hz3])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := b) (e := 2 * (k1 : 𝕜) * 2⁻¹ + 1) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz4)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := b) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := b ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz5 : x ^ (2 * k1 - 2) = (x ^ k1) ^ 2
      * (x ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp7 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 2 * (x ^ 2)⁻¹) (2
      * k1 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * (b ^ k1 * b) * (p + 1) ≠ 0 := by
    rw [show 2 * (b ^ k1 * b) * (p + 1) = 2 * b ^ k1 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k1 H4))) (H4)) (hn1)
  refine ⟨⟨hp3.1, ⟨⟨⟨hp6.1, hp7.1⟩, hp2.1⟩, (L.pow.ne_zero _ _ H8)⟩, hp2.1⟩, ⟨⟨⟨hp2.1, hp3.1⟩,
      hp4.1, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize a ^ k1 = X4 at *
  generalize b ^ k1 = X5 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_reduction Laws.real .real

theorem rule26_fractional_complex : rule26.HoldsF .complex := rule26_reduction Laws.complex .complex

theorem rule27_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.reduction (derivative% rule27) rfl (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, Ho2, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H7, H8⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : a ^ (k1 - 1) = a ^ k1
      * a⁻¹ := zpow_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := -1 * a) (e := 2 * (k1 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ * (a ^ k1 * a⁻¹)) (k1 - 1) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * a = (-1 : 𝕜) * a by ring, mul_zpow, hz2, hz3])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := b) (e := 2 * (k1 : 𝕜) * 2⁻¹ + 1) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz4)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := b) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := b ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz5 : x ^ (2 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-2) 2 (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp7 := L.int_pow (v := x) (e := -1 * (2 * (k1 : 𝕜)) + 2) (r := ((x ^ k1) ^ 2)⁻¹
      * x ^ 2) (2 - 2 * k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz5)
  have hz6 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.int_pow (v := x) (e := -1 * (2 * (k1 : 𝕜))) (r := ((x ^ k1) ^ 2)⁻¹) (-(2
      * k1)) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * (b ^ k1 * b) * (p + 1) ≠ 0 := by
    rw [show 2 * (b ^ k1 * b) * (p + 1) = 2 * b ^ k1 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k1 H4))) (H4)) (hn1)
  refine ⟨⟨⟨hp1.1, hp3.1⟩, ⟨⟨hp6.1, hp2.1, hp7.1⟩, (L.pow.ne_zero _ _ H8)⟩, hp2.1, hp8.1⟩,
      ⟨⟨⟨hp2.1, hp3.1⟩, hp4.1, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize a ^ k1 = X4 at *
  generalize b ^ k1 = X5 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_reduction Laws.real .real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_reduction Laws.complex .complex

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction (derivative% rule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H10, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (H3)) (H2)⟩,
      mul_ne_zero (H6) (H2)⟩, ?_⟩
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 2 * p + 3 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_reduction Laws.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_reduction Laws.complex

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction (derivative% rule32) rfl (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * b ^ 2 * e * (p + 1) ≠ 0 := by
    rw [show 2 * a * b ^ 2 * e * (p + 1) = 2 * a * e * (p + 1) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (hn1))
        (pow_ne_zero _ H5)
  have hn3 : 2 * a * b ^ 2 * (p + 1) ≠ 0 := by
    rw [show 2 * a * b ^ 2 * (p + 1) = 2 * a * (p + 1) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule32_fractional_real : rule32.HoldsF .real := rule32_reduction Laws.real .real

theorem rule32_fractional_complex : rule32.HoldsF .complex := rule32_reduction Laws.complex .complex

theorem rule33_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.reduction (derivative% rule33) rfl (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 3) (r := P.pow (e * x) m * (e * x) ^ 3) 1 3 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 3 + -1) (r := P.pow (e * x) m * (e
      * x) ^ 2) 1 2 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H10, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (pow_ne_zero _ (H3))) (H2)⟩,
      mul_ne_zero (H6) (H2)⟩, ?_⟩
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 2 * p + 5 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_reduction Laws.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_reduction Laws.complex

end

end OSR.Rubi.S1_1_2_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_4.rule31_fractional_complex : OSR.Rubi.S1_1_2_4.rule31.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_4.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule31, OSR.Rubi.S1_1_2_4.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule31_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_4.rule31_fractional_real : OSR.Rubi.S1_1_2_4.rule31.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_4.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule31, OSR.Rubi.S1_1_2_4.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule31_nondegenerate_fractional_real
