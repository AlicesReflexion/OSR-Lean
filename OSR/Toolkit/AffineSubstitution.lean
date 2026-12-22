module

public import OSR.Toolkit.CarriedIntegrand

@[expose] public section

/-!
# The substitution `y = a + b x`

`antiderivSubstHoldsF_affine` and `antiderivSubstHoldsF_affine_pow` prove
`∫ F dx = (1/b) · (∫ H dy)[y = a + b x]` and `∫ F dx = (1/b ^ (m + 1)) · (∫ H dy)[y = a + b x]`
where `F` is not literally `H(a + b x)`: the other linear and quadratic factors of `F` are rewritten
in `y`.  In the second form a factor `(e + f x) ^ m` with an integer `m` becomes
`(b e - a f + f y) ^ m`, which is `b ^ m` times as large.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {A B env : String → 𝕜} {v w : 𝕜} {x n m : String} {F H C e h : Expr}

/-- A parameter that a condition gives as an expression without `x`. -/
theorem Agree.of_eq (hk : CondF I P env (.eq (.var n) h)) (hnx : n ≠ x := by decide)
    (hA : A = Function.update env x v) (hd : DefinedF I P B h)
    (he : evalF I P B h = evalF I P env h) : Agree I P A B (.var n) h := by
  subst hA
  have := hk.2.2
  exact fun _ => ⟨hd, by rw [he, ← this]; simp [evalF, hnx]⟩

theorem Agree.one_mul (ha : Agree I P A B e h) : Agree I P A B e (.app2 .mul (.int 1) h) :=
  fun hd => by
    obtain ⟨d, e⟩ := ha hd
    exact ⟨⟨trivial, d⟩, by simpa [evalF] using e⟩

/-- `(e + f x) ^ m = (b (e + f x)) ^ m / b ^ m` for an integer `m`. -/
theorem Carry.scaled_pow (K : PowerCalc I P) {b : 𝕜} (hb : b ≠ 0)
    (hk : CondF I P env (.int (.var m)))
    (hA : A = Function.update env x v) (hB : B = Function.update env x w)
    (he : DefinedF I P B h ∧ evalF I P B h = b * evalF I P A e) (hmx : m ≠ x := by decide) :
    Carry I P ((P.pow b (env m + 1))⁻¹ * b) A B (.pow e (.var m)) (.pow h (.var m)) := by
  subst hA
  subst hB
  obtain ⟨-, k, hk⟩ := hk
  have hk : env m = k := (I.toInt?_eq _ _).1 hk
  rintro ⟨-, -, d⟩
  have h0 : evalF I P (Function.update env x v) e ≠ 0 :=
    K.ne_zero _ _ (d.resolve_left (by simp [Expr.closed]))
  refine ⟨⟨he.1, trivial, .inr ?_⟩, ?_⟩
  · simp only [evalF, Function.update_of_ne hmx, hk, he.2]
    exact K.int_defined _ _ (mul_ne_zero hb h0)
  · simp only [evalF, Function.update_of_ne hmx, hk, he.2]
    rw [K.pow_int, K.pow_int, show (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) by push_cast; rfl, K.pow_int,
      mul_zpow, zpow_add_one₀ hb]
    field_simp

section leaves

variable {a b c d f g u : String} {α : 𝕜}

/-- `a + b x = y`. -/
theorem Agree.linear_self (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x (env a + env b * v))
      (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) (.var x) :=
  fun _ => ⟨trivial, by simp [evalF, hax, hbx]⟩

/-- `x = (y - a) / b`. -/
theorem Agree.unshift (K : PowerCalc I P) (hb : env b ≠ 0) (hax : a ≠ x := by decide)
    (hbx : b ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x (env a + env b * v)) (.var x)
      (.app2 .mul (.app2 .add (.var x) (.app2 .mul (.int (-1)) (.var a))) (.pow (.var b) (.int
        (-1)))) :=
  fun _ => ⟨by simp [DefinedF, evalF, hbx, hb], by
    simp [evalF, hax, hbx, K.pow_neg_one]; field_simp⟩

/-- `c + d x = (b c - a d) / b + d y / b`. -/
theorem Agree.linear (K : PowerCalc I P) (hb : env b ≠ 0) (hax : a ≠ x := by decide)
    (hbx : b ≠ x := by decide) (hcx : c ≠ x := by decide) (hdx : d ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x (env a + env b * v)) (.app2 .add
      (.var c) (.app2 .mul (.var d) (.var x)))
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var b) (.var c))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.var d))) (.pow (.var b) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var d) (.var x)) (.pow (.var b) (.int (-1))))) :=
  fun _ => ⟨by simp [DefinedF, evalF, hbx, hb], by
    simp [evalF, hax, hbx, hcx, hdx, K.pow_neg_one]; field_simp; ring⟩

/-- `c + d x = u y / b` where `u` is a parameter with `b c = a u` and `b d = b u`. -/
theorem Agree.linear_div (K : PowerCalc I P) (hb : env b ≠ 0) (h₁ : env c * α = env u * env a)
    (h₂ : env d * α = env u * env b) (hα : env g = α) (h0 : α ≠ 0) (hax : a ≠ x := by decide)
    (hbx : b ≠ x := by decide) (hcx : c ≠ x := by decide) (hdx : d ≠ x := by decide)
    (hux : u ≠ x := by decide) (hgx : g ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x (env a + env b * v)) (.app2 .add
      (.var c) (.app2 .mul (.var d) (.var x)))
      (.app2 .mul (.app2 .mul (.var u) (.var x)) (.pow (.var g) (.int (-1)))) := by
  subst hα
  refine fun _ => ⟨by simp [DefinedF, evalF, hgx, h0], ?_⟩
  simp only [evalF, Function.update_self, Function.update_of_ne hcx, Function.update_of_ne hdx,
    Function.update_of_ne hux, Function.update_of_ne hgx, Int.cast_neg, Int.cast_one, K.pow_neg_one]
  field_simp
  linear_combination -h₁ - v * h₂

/-- The quadratic with vertex `-a/b`, in `y`. -/
theorem Agree.quadratic (K : PowerCalc I P) (hb : env b ≠ 0) {s : Expr}
    (hs : DefinedF I P (Function.update env x (env a + env b * v)) s)
    (h₁ : 2 * env a * env d = env c * env b)
    (h₂ : evalF I P (Function.update env x (env a + env b * v)) s =
      env d * env a ^ 2 - env c * env a * env b + env f * env b ^ 2)
    (hbx : b ≠ x := by decide) (hcx : c ≠ x := by decide)
    (hdx : d ≠ x := by decide) (hfx : f ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x (env a + env b * v))
      (.app2 .add (.app2 .add (.var f) (.app2 .mul (.var c) (.var x)))
        (.app2 .mul (.var d) (.pow (.var x) (.int 2))))
      (.app2 .add (.app2 .mul s (.pow (.pow (.var b) (.int 2)) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var d) (.pow (.pow (.var b) (.int 2)) (.int (-1))))
          (.pow (.var x) (.int 2)))) := by
  refine fun _ => ⟨by simp [DefinedF, evalF, hbx, hb, hs, K.pow_ofNat], ?_⟩
  simp only [evalF] at h₂ ⊢
  rw [h₂]
  simp only [Function.update_self, Function.update_of_ne hbx, Function.update_of_ne hcx,
    Function.update_of_ne hdx, Function.update_of_ne hfx, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, K.pow_neg_one, K.pow_ofNat]
  field_simp
  linear_combination (env a + env b * v) * h₁

/-- `(c + d x) ^ m = (b c - a d + d y) ^ m / b ^ m`. -/
theorem Carry.linear_pow (K : PowerCalc I P) (hb : env b ≠ 0)
    (hk : CondF I P env (.int (.var m))) (hax : a ≠ x := by decide)
    (hbx : b ≠ x := by decide) (hcx : c ≠ x := by decide) (hdx : d ≠ x := by decide)
    (hmx : m ≠ x := by decide) :
    Carry I P ((P.pow (env b) (env m + 1))⁻¹ * env b) (Function.update env x v)
      (Function.update env x (env a + env b * v)) (.pow (.app2 .add (.var c) (.app2 .mul (.var d)
        (.var x))) (.var m))
      (.pow (.app2 .add (.app2 .add (.app2 .mul (.var b) (.var c))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.var d)))
        (.app2 .mul (.var d) (.var x))) (.var m)) :=
  .scaled_pow K hb hk rfl rfl
    ⟨by simp [DefinedF], by simp [evalF, hax, hbx, hcx, hdx]; ring⟩ hmx

/-- `x ^ m = (y - a) ^ m / b ^ m`. -/
theorem Carry.var_pow (K : PowerCalc I P) (hb : env b ≠ 0)
    (hk : CondF I P env (.int (.var m))) (hax : a ≠ x := by decide) (hmx : m ≠ x := by decide) :
    Carry I P ((P.pow (env b) (env m + 1))⁻¹ * env b) (Function.update env x v)
      (Function.update env x (env a + env b * v)) (.pow (.var x) (.var m))
      (.pow (.app2 .add (.var x) (.app2 .mul (.int (-1)) (.var a))) (.var m)) :=
  .scaled_pow K hb hk rfl rfl ⟨by simp [DefinedF], by simp [evalF, hax]⟩ hmx

end leaves

/-- `∫ F dx = C · (∫ H dy)[y = a + b x]`, where `F = H(a + b x) · C b`. -/
theorem antiderivSubstHoldsF_affine_const [CompleteSpace 𝕜] (a b : String) {N : String}
    {cs : List Cond}
    (hC : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜), env b ≠ 0 →
      (∀ c ∈ cs, CondF I P env c) →
      DefinedF I P (substEnvF I P env [N]
        [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] Φ x v) C ∧
      evalF I P (substEnvF I P env [N]
        [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] Φ x v) C = evalF I P env C)
    (hb : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0 → ∀ v,
      Carry I P (evalF I P env C * env b) (Function.update env x v)
        (Function.update env x (env a + env b * v)) F H)
    (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hNx : N ≠ x := by decide) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul C (.var N)) [(N, H)]
      [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hd => ⟨evalF I P env C, env b, ?_⟩
  have hv : ∀ v, evalF I P (Function.update env x v)
      (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) = env a + env b * v :=
    fun v => by simp [evalF, hax, hbx]
  simp only [hv]
  refine ⟨.of_forall fun v => ⟨trivial, trivial, trivial⟩, ?_, hb env hcs,
    hd.mono fun v hv => (h env hcs (hb env hcs) v hv).1, ?_, fun Φ v => ?_⟩
  · simpa using ((hasStrictDerivAt_id t).const_mul (env b)).const_add (env a)
  · rw [(h env hcs (hb env hcs) t hd.self_of_nhds).2]
    ring
  · obtain ⟨d, e⟩ := hC env Φ v (hb env hcs) hcs
    refine ⟨⟨d, trivial⟩, ?_⟩
    simp only [evalF] at e ⊢
    rw [e]
    simp [evalF, substEnvF, substAtF, hNx, hax, hbx]

/-- `∫ F dx = (1/b) · (∫ H dy)[y = a + b x]`, where `F = H(a + b x)`. -/
theorem antiderivSubstHoldsF_affine [CompleteSpace 𝕜] (K : PowerCalc I P) (a b : String)
    {N : String} {cs : List Cond}
    (hb : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0 → ∀ v,
      Agree I P (Function.update env x v) (Function.update env x (env a + env b * v)) F H)
    (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hNx : N ≠ x := by decide)
    (hbN : b ≠ N := by decide) :
    AntiderivSubstHoldsF I P x cs F
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var b) (.int (-1)))) (.var N)) [(N, H)]
      [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] :=
  antiderivSubstHoldsF_affine_const a b
    (fun env Φ v hb _ => by simp [DefinedF, evalF, substEnvF, hbx, hbN, hb]) hb
    (fun env hcs hb v hv => by
      obtain ⟨d, e⟩ := h env hcs hb v hv
      exact ⟨d, by simp [evalF, K.pow_neg_one, hb, e]⟩) hax hbx hNx

/-- `∫ F dx = (1/b ^ (m + 1)) · (∫ H dy)[y = a + b x]`, where `F = H(a + b x) / b ^ m`. -/
theorem antiderivSubstHoldsF_affine_pow [CompleteSpace 𝕜] (K : PowerCalc I P) (a b m : String)
    {N : String} {cs : List Cond}
    (hb : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0)
    (hm : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → CondF I P env (.int (.var m)))
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0 → ∀ v,
      Carry I P ((P.pow (env b) (env m + 1))⁻¹ * env b) (Function.update env x v)
        (Function.update env x (env a + env b * v)) F H)
    (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hNx : N ≠ x := by decide)
    (hbN : b ≠ N := by decide) (hmx : m ≠ x := by decide) (hmN : m ≠ N := by decide) :
    AntiderivSubstHoldsF I P x cs F
      (.app2 .mul (.app2 .mul (.int 1)
        (.pow (.pow (.var b) (.app2 .add (.var m) (.int 1))) (.int (-1)))) (.var N)) [(N, H)]
      [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] :=
  antiderivSubstHoldsF_affine_const a b
    (fun env Φ v hb hcs => by
      obtain ⟨-, k, hk⟩ := hm env hcs
      have hk : env m = k := (I.toInt?_eq _ _).1 hk
      have hd : P.powDefined (env b) (env m + 1) :=
        K.defined_of_eq 1 (K.int_defined _ k hb) (by rw [hk]; push_cast; ring)
      have h0 : P.pow (env b) (env m + 1) ≠ 0 := by
        rw [show env m + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring, K.pow_int]
        exact zpow_ne_zero _ hb
      simp [DefinedF, evalF, substEnvF, hbx, hbN, hmx, hmN, hd, h0]) hb
    (fun env hcs hb v => by
      have := h env hcs hb v
      simpa [evalF, K.pow_neg_one] using this) hax hbx hNx

end OSR.FractionalPower
