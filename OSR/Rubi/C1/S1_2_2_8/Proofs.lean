module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_2_8.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_8

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Product rule for the explicit term, with the polynomial residual supplied by each rule. -/
theorem derivativeRec {d e T K t p : ℝ} {Q Φ : ℝ → ℝ} {k : ℤ} {q' : ℝ}
    (dq : HasDerivAt Q q' t) (pq : 0 < Q t)
    (dl : d+e*t≠0) (nz : ((k:ℝ)+1)*T≠0)
    (identity : ((k:ℝ)+1)*T=e^3*(((k:ℝ)+1)*e*Q t+(d+e*t)*q'/2)+K*(d+e*t)*p)
    (res : HasDerivAt Φ ((d+e*t)^(k+1)*(√(Q t))⁻¹*p) t) :
    HasDerivAt (fun x => e^3*(d+e*x)^(k+1)*√(Q x)*(((k:ℝ)+1)*T)⁻¹ + K*(((k:ℝ)+1)*T)⁻¹*Φ x)
      ((d+e*t)^k*(√(Q t))⁻¹) t := by
  let L := d+e*t
  let S := √(Q t)
  let V := ((k:ℝ)+1)*T
  have sp : S≠0 := (Real.sqrt_pos.mpr pq).ne'
  have ss : S^2 = Q t := Real.sq_sqrt pq.le
  have nzl : L ≠ 0 := dl
  have zz : V ≠ 0 := nz
  have dp := (hasDerivAt_zpow (k+1) L (Or.inl nzl)).comp t (Toolkit.hasDerivAt_real_linear d e t)
  have ds := dq.sqrt pq.ne'
  have dh := (((dp.const_mul (e^3)).mul ds).mul_const V⁻¹).add (res.const_mul (K*V⁻¹))
  apply dh.congr_deriv
  simp only [Int.add_sub_cancel,Int.cast_add,Int.cast_one]
  change ((e^3*((↑k+1)*L^k*e)*S+e^3*L^(k+1)*(q'/(2*S)))*V⁻¹ +
    K*V⁻¹*(L^(k+1)*S⁻¹*p)) = L^k*S⁻¹
  rw [zpow_add_one₀ nzl]
  change V = e^3*(((k:ℝ)+1)*e*Q t+L*q'/2)+K*L*p at identity
  rw [← ss] at identity
  generalize he : L^k = H
  field_simp [sp,zz]
  linear_combination -2*H*identity

theorem rule3_source_real : rule3_source.Holds .real := by
  intro env guards t source
  have g0 := guards _ (show rule3_source.conditions[0]! ∈ rule3_source.conditions by simp [rule3_source])
  have g1 := guards _ (show rule3_source.conditions[1]! ∈ rule3_source.conditions by simp [rule3_source])
  have g2 := guards _ (show rule3_source.conditions[2]! ∈ rule3_source.conditions by simp [rule3_source])
  normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv] at g0 g1 g2
  obtain ⟨k, hk⟩ := g1
  have eqk := (intValue?_eq _ _).1 hk
  have hk1 : intValue? (env "q"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [eqk]; push_cast; ring)
  have klt : k < -1 := by rw [eqk] at g2; exact_mod_cast g2
  have nzq : env "q"+1≠0 := by linarith
  have kt : k<0 := by omega
  have kt1 : k+1<0 := by omega
  normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at source
  constructor
  · intro i hi
    simp [rule3_source] at hi
    subst i
    change ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) (rule3_source.integrals[0]!).2
    normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
    tauto
  · intro Φ slopes
    have slope := slopes ("osrIntegral1",rule3_source.integrals[0]!.2) (by simp [rule3_source])
    normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at slope
    constructor
    · normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      tauto
    · normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      let Q (x:ℝ) := env "a"+env "b"*x^2+env "c"*x^4
      let T := env "c"*env "d"^4+env "b"*env "d"^2*env "e"^2+env "a"*env "e"^4
      have pos : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
      have dq := (((hasDerivAt_id' t).pow 2).const_mul (env "b")).const_add (env "a") |>.add (((hasDerivAt_id' t).pow 4).const_mul (env "c"))
      have der := derivativeRec (Q:=Q) (d:=env "d") (e:=env "e") (T:=T) (K:=1) (k:=k)
        dq pos source.1.self_of_nhds (mul_ne_zero (eqk ▸ nzq) g0)
        (by dsimp only [T,Q,id]; rw [eqk]; ring) slope
      simpa only [Q,T,mul_inv_rev,one_mul,←eqk] using der

theorem rule4_source_real : rule4_source.Holds .real := by
  intro env guards t source
  have g0 := guards _ (show rule4_source.conditions[0]! ∈ rule4_source.conditions by simp [rule4_source])
  have g1 := guards _ (show rule4_source.conditions[1]! ∈ rule4_source.conditions by simp [rule4_source])
  have g2 := guards _ (show rule4_source.conditions[2]! ∈ rule4_source.conditions by simp [rule4_source])
  normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv] at g0 g1 g2
  obtain ⟨k, hk⟩ := g1
  have eqk := (intValue?_eq _ _).1 hk
  have hk1 : intValue? (env "q"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [eqk]; push_cast; ring)
  have klt : k < -1 := by rw [eqk] at g2; exact_mod_cast g2
  have nzq : env "q"+1≠0 := by linarith
  have kt : k<0 := by omega
  have kt1 : k+1<0 := by omega
  normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at source
  constructor
  · intro i hi
    simp [rule4_source] at hi
    subst i
    change ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) (rule4_source.integrals[0]!).2
    normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
    tauto
  · intro Φ slopes
    have slope := slopes ("osrIntegral1",rule4_source.integrals[0]!.2) (by simp [rule4_source])
    normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at slope
    constructor
    · normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      tauto
    · normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      let Q (x:ℝ) := env "a"+env "c"*x^4
      let T := env "c"*env "d"^4+env "a"*env "e"^4
      have pos : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
      have dq := (((hasDerivAt_id' t).pow 4).const_mul (env "c")).const_add (env "a")
      have der := derivativeRec (Q:=Q) (d:=env "d") (e:=env "e") (T:=T) (K:=env "c") (k:=k)
        dq pos source.1.self_of_nhds (mul_ne_zero (eqk ▸ nzq) g0)
        (by dsimp only [T,Q,id]; rw [eqk]; ring) slope
      simpa only [Q,T,mul_inv_rev,one_mul,←eqk] using der

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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

end OSR.Rubi.S1_2_2_8

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule1.conditions rule1.body rule1.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule1, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H2 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions (away rule1.body rule1.excluded) rule1.result rule1.integrals := by
  refine L.linear_near rule1.excluded (by decide) fun env hc x hN => ?_
  simp only [rule1, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H7 (by linear_combination (d + e * x) * h)
  have hn2 := L.of_root_ne H6 hn1
  have hn3 : -a - b * x ^ 2 - c * x ^ 4 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h + 1 * L.root_sq _ H6)
  have hn5 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn6 : d + e * x ≠ 0 := fun h => H7 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn7 : (d ^ 2 + -1 * e ^ 2 * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d ^ 2 + -1 * e ^ 2 * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = (-1)
        * I.root (a + b * x ^ 2 + c * x ^ 4) 2 * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)) (hn6)
  refine ⟨⟨⟨H6, hn7⟩, H6, hn7⟩, ?_⟩
  have hn8 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn9 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => ⟨rule1_isolated (NearLaws.realWith E),
      rule1_linear (NearLaws.realWith E)⟩⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => ⟨rule1_isolated (NearLaws.complexWith E),
      rule1_linear (NearLaws.complexWith E)⟩⟩

theorem rule2_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule2.conditions rule2.body rule2.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule2, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H2 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule2_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions (away rule2.body rule2.excluded) rule2.result rule2.integrals := by
  refine L.linear_near rule2.excluded (by decide) fun env hc x hN => ?_
  simp only [rule2, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H5, H6⟩, Hx⟩ := hF
  have hr1 : a + c * x ^ 4 ≠ 0 := L.radicand_pow (a := a) (b := c) 3 (f := fun y => a + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d + e * x ≠ 0 := fun h => H6 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn3 : (d ^ 2 + -1 * e ^ 2 * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d ^ 2 + -1 * e ^ 2 * x ^ 2) * I.root (a + c * x ^ 4) 2 = (-1) * I.root (a + c
        * x ^ 4) 2 * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne H5 hr1))) (hn1)) (hn2)
  refine ⟨⟨⟨H5, hn3⟩, H5, hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne H5 hr1)
  have hn4 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn5 : d + e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => ⟨rule2_isolated (NearLaws.realWith E),
      rule2_linear (NearLaws.realWith E)⟩⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ => ⟨rule2_isolated (NearLaws.complexWith E),
      rule2_linear (NearLaws.complexWith E)⟩⟩

theorem rule5_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule5.conditions rule5.body rule5.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule5, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : -e ≠ 0 := fun h => H6 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule5_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions (away rule5.body rule5.excluded) rule5.result rule5.integrals := by
  refine L.linear_near rule5.excluded (by decide) fun env hc x hN => ?_
  simp only [rule5, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, Hx⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  simp only [hp1.2]
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => ⟨rule5_isolated (NearLaws.realWith E),
      rule5_linear (NearLaws.realWith E)⟩⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => ⟨rule5_isolated (NearLaws.complexWith E),
      rule5_linear (NearLaws.complexWith E)⟩⟩

theorem rule6_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule6.conditions rule6.body rule6.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule6, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : -e ≠ 0 := fun h => H5 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule6_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions (away rule6.body rule6.excluded) rule6.result rule6.integrals := by
  refine L.linear_near rule6.excluded (by decide) fun env hc x hN => ?_
  simp only [rule6, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.half_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  simp only [hp1.2]
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H7)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn2⟩, ?_⟩
  have hx1 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize eD1 : a + c * x ^ 4 = D1 at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => ⟨rule6_isolated (NearLaws.realWith E),
      rule6_linear (NearLaws.realWith E)⟩⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => ⟨rule6_isolated (NearLaws.complexWith E),
      rule6_linear (NearLaws.complexWith E)⟩⟩

end

end OSR.Rubi.S1_2_2_8
