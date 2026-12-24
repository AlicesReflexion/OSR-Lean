module

public import OSR.Rubi.C3.S3_2_2.Stated2
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section
noncomputable section
namespace OSR.Rubi.S3_2_2
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A polynomial of degree 2 at the inverse of `y = (a + b x)/(c + d x)`. -/
theorem quadratic_ratio {𝕜 : Type} [Field 𝕜] {a b c d v : 𝕜} (f g h : 𝕜) (hv : c + d * v ≠ 0) :
    b ^ 2 * f + -(a * b * g) + a ^ 2 * h +
        (-(2 * a * c * h) + (a * d * g + (b * c * g + -(2 * b * d * f)))) * ((a + b * v) * (c + d * v)⁻¹) +
      (d ^ 2 * f + -(c * d * g) + c ^ 2 * h) * ((a + b * v) * (c + d * v)⁻¹) ^ 2 =
        (b * c + -(a * d)) ^ 2 * (f + g * v + h * v ^ 2) * ((c + d * v)⁻¹) ^ 2 := by
  field_simp
  ring

/-- Rubi 4.17.3.0, 3.2.2 #18, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule20_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P rule20.x rule20.conditions rule20.body rule20.result rule20.integrals
      rule20.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp only [rule20, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc
  simp only [rule20, L.read]
  simp only [CondVal, Dom, val, evalF, DefinedF, condF_pred, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, evalArgsF, DefinedArgsF, Expr.closed, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne, true_and, and_true, Function.update_idem] at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, h0, ⟨k, hm⟩⟩ := hc
  rw [Int.cast_ofNat] at h2
  have hf := (hP _ _).1 h1
  have hp := fun x => eval_two hC hf ((natDegree_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hp d0 d1 d2
  simp only [s1, Int.cast_zero, Int.cast_one, Int.cast_ofNat, d0, d1, d2, true_and, and_true]
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [2] = c2 at *
  simp at h0
  simp only [hp]
  simp
  have i2 : 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) := by push_cast; rfl
  simp only [hm, i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v _ h1 hv hy hl hp => ?_⟩
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp [hE]
  · rw [ratio_complement hv, quadratic_ratio _ _ _ hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (K.ne_zero _ _ h1))
      (pow_ne_zero 2 (inv_ne_zero hv))), ⟨hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv, quadratic_ratio _ _ _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    have e1 (z : 𝕜) : (z ^ 2) ^ k = z ^ (2 * k) := by rw [← zpow_ofNat, ← zpow_mul]
    simp only [mul_add, mul_zpow, inv_zpow, inv_pow, e1, zpow_add₀ h0, zpow_add₀ hv, mul_one, zpow_ofNat]
    field_simp
    rw [mul_zpow, e1]
    ring

theorem rule20_v2fractional_real : rule20.HoldsFX rule20.heads .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule20_subst (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl) (hE Heads.exponent (by simp [rule20.heads]) _ rfl)⟩

theorem rule20_v2fractional_complex : rule20.HoldsFX rule20.heads .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule20_subst (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl) (hE Heads.exponent (by simp [rule20.heads]) _ rfl)⟩

/-- Rubi 4.17.3.0, 3.2.2 #19, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule21_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result rule21.integrals
      rule21.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp only [rule21, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc
  simp only [rule21, L.read]
  simp only [CondVal, Dom, val, evalF, DefinedF, condF_pred, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, evalArgsF, DefinedArgsF, Expr.closed, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne, true_and, and_true, Function.update_idem] at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, hs, ⟨j, hn⟩, h0, ⟨k, hm⟩⟩ := hc
  rw [Int.cast_ofNat] at h2
  have hf := (hP _ _).1 h1
  have hp := fun x => eval_two hC hf ((natDegree_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hp d0 d1 d2
  simp only [s1, Int.cast_zero, Int.cast_one, Int.cast_ofNat, d0, d1, d2, true_and, and_true]
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [2] = c2 at *
  simp at h0 hs
  simp only [hp]
  simp
  have i2 : 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) := by push_cast; rfl
  simp only [int_ratio K hn hs, hm, i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v _ h1 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy : P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "n") :=
    hn ▸ K.int_defined _ _ (mul_ne_zero hu (inv_ne_zero hv))
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp [hE]
  · rw [ratio_complement hv, quadratic_ratio _ _ _ hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (K.ne_zero _ _ h1))
      (pow_ne_zero 2 (inv_ne_zero hv))), ⟨hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv, quadratic_ratio _ _ _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    have e1 (z : 𝕜) : (z ^ 2) ^ k = z ^ (2 * k) := by rw [← zpow_ofNat, ← zpow_mul]
    simp only [mul_add, mul_zpow, inv_zpow, inv_pow, e1, zpow_add₀ h0, zpow_add₀ hv, mul_one, zpow_ofNat]
    field_simp
    rw [mul_zpow, e1]
    ring

theorem rule21_v2fractional_real : rule21.HoldsFX rule21.heads .real :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule21_subst (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule21.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule21.heads]) _ rfl) (hE Heads.exponent (by simp [rule21.heads]) _ rfl)⟩

theorem rule21_v2fractional_complex : rule21.HoldsFX rule21.heads .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule21_subst (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule21.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule21.heads]) _ rfl) (hE Heads.exponent (by simp [rule21.heads]) _ rfl)⟩

end OSR.Rubi.S3_2_2
