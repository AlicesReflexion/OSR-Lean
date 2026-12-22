module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_4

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

theorem r1124c62_proof [CharZero K] (I : Interp K) : AntiderivRecHolds I "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule62,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  have sm : I.toInt? (env "m"+(-2:K))=some (jm+(-2:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  have det : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have tmp := guards (rule62.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule62,Cond.Holds,Defined,eval,i2,im] from tmp
  have bounds : env "m"=2 ∨ env "m"=3 := by
    have tmp := guards (rule62.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule62,Cond.Holds,Defined,eval,i2,im] from tmp
  have lower : 2≤jm := by
    rcases bounds with b|b
    · have h : jm=2 := by exact_mod_cast (vm.symm.trans b)
      omega
    · have h : jm=3 := by exact_mod_cast (vm.symm.trans b)
      omega
  constructor
  · intro j mem
    esimp [rule62,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule62,Defined,eval,im,i2,i3,i4,hm,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule62.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule62.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule62,Defined,eval,im,i2,i3,i4,hm,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule62,Defined,eval,im,i2,i3,i4,hm,sm,recEnv,det]
    · have h := (h1.const_mul (((-1:K)*(env "a")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule62,Defined,eval,im,i2,i3,i4,hm,sm] at hs
      convert h using 1
      · funext z
        esimp [rule62,Defined,eval,im,i2,i3,i4,hm,sm,recEnv]
      · esimp [rule62,Defined,eval,im,i2,i3,i4,hm,sm]
        rw [Toolkit.zpow_eq_zpow_add_neg_two_mul t jm lower]
        obtain ⟨_,ha,hb⟩ := hs
        generalize eA : env "a"+env "b"*t^2 = A at ha ⊢
        generalize eB : env "c"+env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = detVal at det ⊢
        field_simp [ha,hb,det]
        subst A B detVal
        ring

theorem rule62_real : rule62.Holds .real := r1124c62_proof _

theorem rule62_complex : rule62.Holds .complex := r1124c62_proof _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.4 #82: rewriting as the same integral. -/
theorem rubi1124r82_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule64.conditions
      rule64.body rule64.result
      rule64.integrals := by
  intro env hcs t hF
  simp [rule64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule64_fractional_real : rule64.HoldsF .real :=
  rubi1124r82_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule64_fractional_complex : rule64.HoldsF .complex :=
  rubi1124r82_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_2_4.rule2 _root_.OSR.Rubi.S1_1_2_4.rule3 _root_.OSR.Rubi.S1_1_2_4.rule22
  _root_.OSR.Rubi.S1_1_2_4.rule11 _root_.OSR.Toolkit.scaleGuard
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #62: partial fractions, lowering the exponent of `x`. -/
theorem r1124c62_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body
      rule62.result rule62.integrals := by
  intro env hcs t hF
  simp [rule62, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, -⟩ := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_neg_two hx
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (-(a * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (c * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_two m hX0]
  generalize P.pow (t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem rule62_fractional_real : rule62.HoldsF .real :=
  r1124c62_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule62_fractional_complex : rule62.HoldsF .complex :=
  r1124c62_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_2_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule55_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule55, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : I.root (c + d
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  refine ⟨⟨⟨H6, H7, hn1⟩, ⟨H6, H7⟩, H8⟩, ⟨H3, H3⟩, ?_⟩
  have hn3 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x ^ 2) 2 * h)
  have hs1 := L.root_sq _ H6
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rule55_fractional_real : rule55.HoldsF .real := rule55_linear Laws.real

theorem rule55_fractional_complex : rule55.HoldsF .complex := rule55_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule54_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.reduction_near (derivative% rule54) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, -, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.half_pow (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H7 hn3)) (hn2)
  have hn5 : b * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show b * I.root (c + d * x ^ 2) 2 = b * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne H7 hn3))
  have hn6 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x ^ 2) 2 * h)
  have hn7 := L.of_root_ne H6 hn6
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨H6, Or.inr hp1.1, hn4⟩, ⟨⟨⟨H6, H7, hn5⟩, H3⟩, fun _ => hn8, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hs1 := L.root_sq _ H6
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule54_fractional_real : rule54.HoldsF .real := rule54_reduction Laws.real .real

theorem rule54_fractional_complex : rule54.HoldsF .complex := rule54_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_2_4
