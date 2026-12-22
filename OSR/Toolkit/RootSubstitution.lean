module

public import OSR.Toolkit.CarriedIntegrand
public import OSR.Heads.Rational

@[expose] public section

/-!
# The substitution `y = u ^ (1/k)`

`antiderivSubstHoldsF_root` proves `∫ F dx = (k/b) · (∫ H dy)[y = u ^ (1/k)]`, where `u` is `x`,
`b x` or `a + b x`, a power `u ^ m` occurs in `F`, and `k` is the denominator of the rational number
`m`.  Where `u ^ m` is defined, so is `u ^ (1/k)`, because `1/k` is an integer combination of `m`
and `1`.  All other powers in `F` and `H` are then integer powers of `y`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology


section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {A B env : String → 𝕜} {u v w y : 𝕜} {x n m : String} {a b c d : String} {F H g e h : Expr}

variable (I) in
/-- The open part gives `Denominator` its meaning. -/
def ReadsDenominator : Prop :=
  I.ext.Gives ⟨"rubi1", "Denominator"⟩ (Heads.onRational fun q => q.den)

theorem ReadsDenominator.eval (h : ReadsDenominator I) {q : ℚ} (hq : A m = q) :
    DefinedF I P A (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) ∧ evalF I P A (.head
      ⟨"rubi1", "Denominator"⟩ (.args [.var m])) = q.den := by
  obtain ⟨h₁, h₂⟩ := h [(q : 𝕜)]
  simp only [DefinedF, evalF, Expr.args, DefinedArgsF, evalArgsF, hq]
  exact ⟨⟨⟨trivial, trivial⟩, h₂.2 ⟨q, rfl⟩⟩, by rw [h₁]; simp [Heads.ratValue?_cast]⟩

/-- `Denominator[m]` is defined only at a rational number. -/
theorem ReadsDenominator.rat (h : ReadsDenominator I) (hd : DefinedF I P A (.head
  ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) :
    ∃ q : ℚ, A m = q :=
  ((h _).2.1 hd.2).imp fun _ => Eq.symm

/-- `u ^ (1/k)` is defined where `u ^ q` is, for `k` the denominator of `q`. -/
theorem PowerAlg.root_defined (K : PowerCalc I P) (A : PowerAlg I P) {q : ℚ}
    (h : P.powDefined u q) : P.powDefined u (q.den : 𝕜)⁻¹ := by
  have hc : IsCoprime q.num (q.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using q.reduced)
  obtain ⟨i, s, his⟩ := hc
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  refine K.defined_of_eq s (A.mul_int u _ i h).1 ?_
  have his : (i : 𝕜) * q.num + s * q.den = 1 := by exact_mod_cast his
  rw [Rat.cast_def]
  field_simp
  linear_combination -his

/-- `(u ^ (1/k)) ^ (k s) = u ^ s`. -/
def PowerRoot (P : PowerExt I) : Prop :=
  ∀ u s (k : ℕ), k ≠ 0 → P.powDefined u (k : 𝕜)⁻¹ → P.powDefined u s →
    P.powDefined (P.pow u (k : 𝕜)⁻¹) (k * s) ∧ P.pow (P.pow u (k : 𝕜)⁻¹) (k * s) = P.pow u s

variable (I P) in
/-- The facts about `y = u ^ (1/k)` that the integrands need: `u` is the value of `g` at `x = v`,
and `w = u ^ (1/k - 1)`. -/
structure RootAt (env : String → 𝕜) (x : String) (g : Expr) (m : String) (q : ℚ) (v y w : 𝕜) :
    Prop where
  ne : y ≠ 0
  exp : env m = q
  den : ∀ z, DefinedF I P (Function.update env x z) (.head ⟨"rubi1", "Denominator"⟩
    (.args [.var m])) ∧
    evalF I P (Function.update env x z) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) = q.den
  base : evalF I P (Function.update env x v) g = y ^ q.den
  pow : P.pow (evalF I P (Function.update env x v) g) (env m) = y ^ q.num
  weight : w = y * (y ^ q.den)⁻¹
  root_defined : P.powDefined (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹
  root : y = P.pow (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹

theorem RootAt.of_defined (K : PowerCalc I P) (A : PowerAlg I P) (D : ReadsDenominator I) {q : ℚ}
    (hq : env m = q) (hmx : m ≠ x)
    (h : P.powDefined (evalF I P (Function.update env x v) g) (env m)) :
    RootAt I P env x g m q v (P.pow (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹)
      (P.pow (evalF I P (Function.update env x v) g) ((q.den : 𝕜)⁻¹ - 1)) := by
  generalize hu : evalF I P (Function.update env x v) g = u at h ⊢
  have hr := A.root_defined K (hq ▸ h)
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hb : u = P.pow u (q.den : 𝕜)⁻¹ ^ q.den := by
    have := (A.mul_int u _ q.den hr).2
    rw [zpow_natCast] at this
    rw [← this, Int.cast_natCast, inv_mul_cancel₀ hk, K.pow_one]
  refine ⟨A.ne_zero _ _ hr, hq, fun z => D.eval (by rw [Function.update_of_ne hmx, hq]),
    hu.trans hb, ?_, ?_, hu ▸ hr, by rw [hu]⟩
  · rw [hu, ← (A.mul_int u _ q.num hr).2, hq, Rat.cast_def]
    congr 1
    field_simp
  · have he : (q.den : 𝕜)⁻¹ - 1 = (q.den : 𝕜)⁻¹ + ((-1 : ℤ) : 𝕜) := by push_cast; ring
    rw [← hb, K.pow_eq (-1) (K.ne_zero _ _ hr) he, zpow_neg_one]

variable {q : ℚ} {gv : 𝕜}

/-- An integer power of `y`. -/
theorem RootAt.int_pow (K : PowerCalc I P) (r : RootAt I P env x g m q v y w) (z : ℤ)
    (hd : DefinedF I P (Function.update env x y) e)
    (he : evalF I P (Function.update env x y) e = z) :
    DefinedF I P (Function.update env x y) (.pow (.var x) e) ∧
      evalF I P (Function.update env x y) (.pow (.var x) e) = y ^ z := by
  refine ⟨⟨trivial, hd, .inr ?_⟩, ?_⟩
  · rw [he]
    simpa [evalF] using K.int_defined y z r.ne
  · simp only [evalF] at he ⊢
    rw [he, K.pow_int, Function.update_self]

/-- `u ^ m = y ^ (k (m + 1) - 1) · u ^ (1/k - 1)`. -/
theorem Carry.root_pow (K : PowerCalc I P) (r : RootAt I P env x g m q v y w)
    (hmx : m ≠ x := by decide) :
    Carry I P w (Function.update env x v) (Function.update env x y) (.pow g (.var m))
      (.pow (.var x) (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))
        (.app2 .add (.var m) (.int 1)))
        (.app2 .mul (.int (-1)) (.int 1)))) := by
  intro _
  obtain ⟨hd, he⟩ := r.den y
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  obtain ⟨d', e'⟩ := r.int_pow K (q.num + q.den - 1)
    (e := .app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) (.app2 .add
      (.var m) (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))
    ⟨⟨hd, trivial, trivial⟩, trivial, trivial⟩ (by
      simp only [evalF] at he ⊢
      rw [he, Function.update_of_ne hmx, r.exp, Rat.cast_def]
      push_cast
      field_simp
      ring)
  refine ⟨d', ?_⟩
  rw [e', r.weight]
  simp only [evalF, Function.update_of_ne hmx]
  rw [r.pow, zpow_sub₀ r.ne, zpow_add₀ r.ne, zpow_natCast, zpow_one]
  have := r.ne
  field_simp

/-- `1 = y ^ (k - 1) · u ^ (1/k - 1)`. -/
theorem Carry.root_one (K : PowerCalc I P) (r : RootAt I P env x g m q v y w)
    (ha : Agree I P (Function.update env x v) (Function.update env x y) e h) :
    Carry I P w (Function.update env x v) (Function.update env x y) e
      (.app2 .mul (.pow (.var x) (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))
        (.app2 .mul (.int (-1)) (.int 1)))) h) := by
  intro hF
  obtain ⟨d₁, e₁⟩ := ha hF
  obtain ⟨hd, he⟩ := r.den y
  obtain ⟨d', e'⟩ := r.int_pow K (q.den - 1) (e := .app2 .add (.head ⟨"rubi1", "Denominator"⟩
    (.args [.var m])) (.app2 .mul (.int (-1)) (.int 1)))
    ⟨hd, trivial, trivial⟩ (by simp only [evalF] at he ⊢; rw [he]; push_cast; ring)
  refine ⟨⟨d', d₁⟩, ?_⟩
  rw [show evalF I P _ (.app2 .mul _ h) = _ * _ from rfl, e', e₁, r.weight, zpow_sub₀ r.ne,
    zpow_natCast, zpow_one]
  have := r.ne
  field_simp

/-- `x ^ m = y ^ (k m)`. -/
theorem Agree.root_pow (K : PowerCalc I P) (r : RootAt I P env x (.var x) m q v y w)
    (hmx : m ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y) (.pow (.var x) (.var m))
      (.pow (.var x) (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) (.var m))) := by
  intro _
  obtain ⟨hd, he⟩ := r.den y
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  obtain ⟨d', e'⟩ := r.int_pow K q.num (e := .app2 .mul (.head ⟨"rubi1", "Denominator"⟩
    (.args [.var m])) (.var m)) ⟨hd, trivial⟩ (by
    simp only [evalF] at he ⊢
    rw [he, Function.update_of_ne hmx, r.exp, Rat.cast_def]
    field_simp)
  refine ⟨d', e'.trans ?_⟩
  have := r.pow
  simp only [evalF, Function.update_self, Function.update_of_ne hmx] at this ⊢
  exact this.symm

/-- `x ^ m = y ^ (m k)`. -/
theorem Agree.root_pow' (K : PowerCalc I P) (r : RootAt I P env x (.var x) m q v y w)
    (hmx : m ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y) (.pow (.var x) (.var m))
      (.pow (.var x) (.app2 .mul (.var m) (.head ⟨"rubi1", "Denominator"⟩
        (.args [.var m])))) := fun h => by
  obtain ⟨⟨a, ⟨b, c⟩, d⟩, e⟩ := Agree.root_pow K r hmx h
  simp only [evalF] at d e ⊢
  exact ⟨⟨a, ⟨c, b⟩, by simpa only [evalF, mul_comm, Expr.closed, Bool.and_comm] using d⟩,
    by rw [mul_comm]; exact e⟩

/-- `x ^ n = y ^ (k n)` for every `n`; `j` is a way to write `k n`. -/
theorem Agree.root_any (L : PowerRoot P) (r : RootAt I P env x (.var x) m q v y w) {j : Expr}
    (hj : DefinedF I P (Function.update env x y) j ∧
      evalF I P (Function.update env x y) j = (q.den : 𝕜) * env n)
    (hnx : n ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y) (.pow (.var x) (.var n))
      (.pow (.var x) j) := by
  intro h
  have hd := h.2.2.resolve_left (by simp [Expr.closed])
  have hr := r.root_defined
  have he := r.root
  simp only [evalF, Function.update_self, Function.update_of_ne hnx] at hd hr he
  obtain ⟨d, e⟩ := L v (env n) q.den q.den_ne_zero hr hd
  rw [← he] at d e
  refine ⟨⟨trivial, hj.1, .inr ?_⟩, ?_⟩
  · rw [hj.2]
    simpa [evalF] using d
  · rw [show evalF I P _ (.pow (.var x) j) = P.pow _ _ from rfl, hj.2]
    simpa [evalF, hnx] using e

/-- `x ^ n = y ^ (k (n + 1) - 1) · x ^ (1/k - 1)` for every `n`. -/
theorem Carry.root_any (K : PowerCalc I P) (L : PowerRoot P)
    (r : RootAt I P env x (.var x) m q v y w) (hnx : n ≠ x := by decide) :
    Carry I P w (Function.update env x v) (Function.update env x y) (.pow (.var x) (.var n))
      (.pow (.var x) (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))
        (.app2 .add (.var n) (.int 1)))
        (.app2 .mul (.int (-1)) (.int 1)))) := by
  intro h
  obtain ⟨hd, he⟩ := r.den y
  have hx := h.2.2.resolve_left (by simp [Expr.closed])
  have hr := r.root_defined
  have hy := r.root
  simp only [evalF, Function.update_self, Function.update_of_ne hnx] at hx hr hy
  obtain ⟨d, e⟩ := L v (env n) q.den q.den_ne_zero hr hx
  rw [← hy] at d e
  have hj : evalF I P (Function.update env x y)
      (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) (.app2 .add (.var n)
        (.int 1))) (.app2 .mul (.int (-1)) (.int 1))) =
        q.den * env n + ((q.den - 1 : ℤ) : 𝕜) := by
    simp only [evalF] at he ⊢
    rw [he, Function.update_of_ne hnx]
    push_cast
    ring
  refine ⟨⟨trivial, ⟨⟨hd, trivial, trivial⟩, trivial, trivial⟩, .inr ?_⟩, ?_⟩
  · rw [hj]
    simpa [evalF] using K.shift_defined _ _ (q.den - 1) d
  · rw [show evalF I P _ (.pow (.var x) (.app2 .add _ _)) = P.pow _ _ from rfl, hj, r.weight]
    simp only [evalF, Function.update_self, Function.update_of_ne hnx]
    rw [K.pow_add_int _ _ _ r.ne, e, zpow_sub₀ r.ne, zpow_natCast, zpow_one]
    have := r.ne
    field_simp

/-- `k n`, `n k`, and, where `j = 2 n`, `(2 k) n`. -/
theorem RootAt.times (r : RootAt I P env x g m q v y w) (hnx : n ≠ x := by decide) :
    DefinedF I P (Function.update env x y) (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩
      (.args [.var m])) (.var n)) ∧
      evalF I P (Function.update env x y) (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩
        (.args [.var m])) (.var n)) = (q.den : 𝕜) * env n :=
  ⟨⟨(r.den y).1, trivial⟩, by
    have h := (r.den y).2
    simp only [evalF] at h ⊢
    rw [h, Function.update_of_ne hnx]⟩

theorem RootAt.times_two {j : String} (r : RootAt I P env x g m q v y w)
    (hj : CondF I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n))))
    (hnx : n ≠ x := by decide) :
    DefinedF I P (Function.update env x y) (.app2 .mul (.app2 .mul (.int 2) (.head
      ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.var n)) ∧
      evalF I P (Function.update env x y) (.app2 .mul (.app2 .mul (.int 2) (.head
        ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.var n)) =
        (q.den : 𝕜) * env j :=
  ⟨⟨⟨trivial, (r.den y).1⟩, trivial⟩, by
    have h := (r.den y).2
    have hj := hj.2.2
    simp only [evalF] at h hj ⊢
    rw [h, Function.update_of_ne hnx, hj]
    ring⟩

/-- `x = y ^ k`. -/
theorem Agree.root_var (K : PowerCalc I P) (r : RootAt I P env x (.var x) m q v y w) :
    Agree I P (Function.update env x v) (Function.update env x y) (.var x)
      (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) := fun _ => by
  obtain ⟨hd, he⟩ := r.den y
  obtain ⟨d', e'⟩ := r.int_pow K q.den hd (by simpa using he)
  exact ⟨d', by rw [e', r.base, zpow_natCast]⟩

/-- `c + d x = (c - a d / b) + d y ^ k / b`, where `y ^ k = a + b x`. -/
theorem Agree.root_linear (K : PowerCalc I P)
    (r : RootAt I P env x (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) m q v y w)
    (hb : env b ≠ 0) (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide)
    (hcx : c ≠ x := by decide) (hdx : d ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y)
      (.app2 .add (.var c) (.app2 .mul (.var d) (.var x)))
      (.app2 .add (.app2 .add (.var c) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var a))
        (.var d)) (.pow (.var b) (.int (-1)))))
        (.app2 .mul (.app2 .mul (.var d) (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩
          (.args [.var m])))) (.pow (.var b) (.int (-1))))) := fun _ => by
  obtain ⟨hd, he⟩ := r.den y
  obtain ⟨d', e'⟩ := r.int_pow K q.den hd (by simpa using he)
  have h := r.base
  refine ⟨by simp [DefinedF, evalF, hbx, hb] at d' ⊢; exact d', ?_⟩
  simp only [evalF] at e' h ⊢
  rw [e', zpow_natCast, ← h]
  simp [hax, hbx, hcx, hdx, K.pow_neg_one]
  field_simp
  ring

/-- `c + d x = c + d y ^ k / b`, where `y ^ k = b x`. -/
theorem Agree.root_scaled (K : PowerCalc I P)
    (r : RootAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w)
    (hb : env b ≠ 0) (hbx : b ≠ x := by decide)
    (hcx : c ≠ x := by decide) (hdx : d ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y)
      (.app2 .add (.var c) (.app2 .mul (.var d) (.var x)))
      (.app2 .add (.var c)
        (.app2 .mul (.app2 .mul (.var d) (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩
          (.args [.var m])))) (.pow (.var b) (.int (-1))))) := fun _ => by
  obtain ⟨hd, he⟩ := r.den y
  obtain ⟨d', e'⟩ := r.int_pow K q.den hd (by simpa using he)
  have h := r.base
  refine ⟨by simp [DefinedF, evalF, hbx, hb] at d' ⊢; exact d', ?_⟩
  simp only [evalF] at e' h ⊢
  rw [e', zpow_natCast, ← h]
  simp [hbx, hcx, hdx, K.pow_neg_one]
  field_simp

/-- The value of an integer parameter. -/
theorem int_value (h : CondF I P env (.int (.var n))) : ∃ z : ℤ, env n = z :=
  h.2.imp fun _ hz => (I.toInt?_eq _ _).1 hz

/-- `d x ^ n = d y ^ j / b ^ n`, where `y ^ k = b x` and `j = k n` for an integer `n`. -/
theorem Agree.root_int_pow (K : PowerCalc I P)
    (r : RootAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w)
    (hb : env b ≠ 0) (z : ℤ) {j p : Expr}
    (hj : DefinedF I P (Function.update env x y) j ∧
      evalF I P (Function.update env x y) j = (q.den : 𝕜) * z)
    (hp : DefinedF I P (Function.update env x y) p ∧
      evalF I P (Function.update env x y) p = z ∧ evalF I P (Function.update env x v) p = z)
    (hbx : b ≠ x := by decide) (hdx : d ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.var d) (.pow (.var x) p))
      (.app2 .mul (.app2 .mul (.var d) (.pow (.var x) j)) (.pow (.pow (.var b) p) (.int
        (-1)))) := fun _ => by
  obtain ⟨d', e'⟩ := r.int_pow K (q.den * z) hj.1 (by rw [hj.2]; push_cast; ring)
  have h := r.base
  have hbz : env b ^ z ≠ 0 := zpow_ne_zero _ hb
  refine ⟨⟨⟨trivial, d'⟩, ⟨trivial, hp.1, .inr ?_⟩, trivial, .inl ⟨rfl, -1, by simp [evalF],
    fun _ => ?_⟩⟩, ?_⟩
  · rw [hp.2.1]
    simpa [evalF, hbx] using K.int_defined _ z hb
  · simpa only [evalF, hp.2.1, K.pow_int, Function.update_of_ne hbx] using hbz
  · simp only [evalF] at e' h ⊢
    rw [e', hp.2.1, hp.2.2, zpow_mul, zpow_natCast, ← h]
    simp only [Function.update_self, Function.update_of_ne hbx, Function.update_of_ne hdx,
      Int.cast_neg, Int.cast_one, K.pow_neg_one, K.pow_int, mul_zpow]
    field_simp

/-- `d x ^ z = d y ^ (k z) / b ^ z` for a literal integer `z`. -/
theorem Agree.root_lit (K : PowerCalc I P)
    (r : RootAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w) (hb : env b ≠ 0)
    {z : ℤ} (hbx : b ≠ x := by decide) (hdx : d ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.var d) (.pow (.var x) (.int z)))
      (.app2 .mul (.app2 .mul (.var d) (.pow (.var x)
        (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) (.int z))))
        (.pow (.pow (.var b) (.int z)) (.int (-1)))) :=
  .root_int_pow K r hb z ⟨⟨(r.den y).1, trivial⟩, by
    have h := (r.den y).2
    simp only [evalF] at h ⊢
    rw [h]⟩ ⟨trivial, rfl, rfl⟩ hbx hdx

/-- As `Agree.root_lit`, with `z k` for `k z`. -/
theorem Agree.root_lit' (K : PowerCalc I P)
    (r : RootAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w) (hb : env b ≠ 0)
    {z : ℤ} (hbx : b ≠ x := by decide) (hdx : d ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.var d) (.pow (.var x) (.int z)))
      (.app2 .mul (.app2 .mul (.var d) (.pow (.var x)
        (.app2 .mul (.int z) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))))
        (.pow (.pow (.var b) (.int z)) (.int (-1)))) :=
  .root_int_pow K r hb z ⟨⟨trivial, (r.den y).1⟩, by
    have h := (r.den y).2
    simp only [evalF] at h ⊢
    rw [h]; ring⟩ ⟨trivial, rfl, rfl⟩ hbx hdx

/-- `d x ^ n = d y ^ (k n) / b ^ n` for an integer parameter `n`. -/
theorem Agree.root_param (K : PowerCalc I P)
    (r : RootAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w) (hb : env b ≠ 0)
    (hn : CondF I P env (.int (.var n))) (hnx : n ≠ x := by decide) (hbx : b ≠ x := by decide)
    (hdx : d ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.var d) (.pow (.var x) (.var n)))
      (.app2 .mul (.app2 .mul (.var d) (.pow (.var x)
        (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) (.var n))))
        (.pow (.pow (.var b) (.var n)) (.int (-1)))) :=
  let ⟨z, hz⟩ := int_value hn
  .root_int_pow K r hb z ⟨⟨(r.den y).1, trivial⟩, by
    have h := (r.den y).2
    simp only [evalF] at h ⊢
    rw [h, Function.update_of_ne hnx, hz]⟩
    ⟨trivial, by simp [evalF, hnx, hz], by simp [evalF, hnx, hz]⟩ hbx hdx

/-- As `Agree.root_param`, with `n k` for `k n`. -/
theorem Agree.root_param' (K : PowerCalc I P)
    (r : RootAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w) (hb : env b ≠ 0)
    (hn : CondF I P env (.int (.var n))) (hnx : n ≠ x := by decide) (hbx : b ≠ x := by decide)
    (hdx : d ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.var d) (.pow (.var x) (.var n)))
      (.app2 .mul (.app2 .mul (.var d) (.pow (.var x)
        (.app2 .mul (.var n) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))))
        (.pow (.pow (.var b) (.var n)) (.int (-1)))) :=
  let ⟨z, hz⟩ := int_value hn
  .root_int_pow K r hb z ⟨⟨trivial, (r.den y).1⟩, by
    have h := (r.den y).2
    simp only [evalF] at h ⊢
    rw [h, Function.update_of_ne hnx, hz]; ring⟩
    ⟨trivial, by simp [evalF, hnx, hz], by simp [evalF, hnx, hz]⟩ hbx hdx

end

theorem PowerRoot.real : PowerRoot PowerExt.real := by
  rintro u s k hk (hu | ⟨hu, z, hz⟩) h
  · refine ⟨.inl (Real.rpow_pos_of_pos hu _), ?_⟩
    change (u ^ (k : ℝ)⁻¹) ^ ((k : ℝ) * s) = u ^ s
    rw [← Real.rpow_mul hu.le, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hk)]
  · obtain rfl : k = 1 := by
      have h1 : (z : ℝ) * k = 1 := by rw [← hz]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk)
      have h1 : z * k = 1 := by exact_mod_cast h1
      exact_mod_cast Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg k) h1
    have e : PowerExt.real.pow u ((1 : ℕ) : ℝ)⁻¹ = u := by
      change u ^ ((1 : ℕ) : ℝ)⁻¹ = u
      simp
    rw [e, Nat.cast_one, one_mul]
    exact ⟨h, rfl⟩

theorem PowerRoot.complex : PowerRoot PowerExt.complex := by
  rintro u s k hk h₁ h
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  obtain hu | ⟨hu, z, hz⟩ := h₁
  · have h0 := Complex.slitPlane_ne_zero hu
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hk)
    have him : (Complex.log u * (k : ℂ)⁻¹).im = u.arg / k := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_mul_ofReal, Complex.log_im,
        div_eq_mul_inv]
    have hlt : u.arg / k < Real.pi := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [(Complex.arg_le_pi u).lt_of_ne (Complex.slitPlane_arg_ne_pi hu), Real.pi_pos]
    have hgt : -Real.pi < u.arg / k := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
    refine ⟨.inl ?_, ?_⟩
    · change u ^ (k : ℂ)⁻¹ ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff_arg]
      have hl : Complex.log (u ^ (k : ℂ)⁻¹) = Complex.log u * (k : ℂ)⁻¹ := by
        rw [Complex.cpow_def_of_ne_zero h0,
          Complex.log_exp (by rw [him]; exact hgt) (by rw [him]; exact hlt.le)]
      refine ⟨?_, by simp [Complex.cpow_eq_zero_iff, h0]⟩
      rw [← Complex.log_im, hl, him]
      exact hlt.ne
    · change (u ^ (k : ℂ)⁻¹) ^ ((k : ℂ) * s) = u ^ s
      rw [← Complex.cpow_mul _ (by rw [him]; exact hgt) (by rw [him]; exact hlt.le),
        inv_mul_cancel_left₀ hk']
  · obtain rfl : k = 1 := by
      have h1 : (z : ℂ) * k = 1 := by rw [← hz]; exact inv_mul_cancel₀ hk'
      have h1 : z * k = 1 := by exact_mod_cast h1
      exact_mod_cast Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg k) h1
    have e : PowerExt.complex.pow u ((1 : ℕ) : ℂ)⁻¹ = u := by
      change u ^ ((1 : ℕ) : ℂ)⁻¹ = u
      simp
    rw [e, Nat.cast_one, one_mul]
    exact ⟨h, rfl⟩

theorem PowerRoot.realWith (E : Ext ℝ) : PowerRoot (PowerExt.realWith E) := PowerRoot.real

theorem PowerRoot.complexWith (E : Ext ℂ) : PowerRoot (PowerExt.complexWith E) := PowerRoot.complex

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x N m : String} {cs : List Cond}
  {F H g S : Expr}

/-- The base `u` of the root, with the factor `k/u'` of the result. -/
def RootBase (I : Interp 𝕜) (P : PowerExt I) (cs : List Cond) (x N m : String) (g S : Expr) :
    Prop :=
  (g = .var x ∧ S = (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) ∨
  (∃ b, b ≠ x ∧ b ≠ N ∧ (∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0) ∧
    g = .app2 .mul (.var b) (.var x) ∧ S = .app2 .mul (.head ⟨"rubi1", "Denominator"⟩
      (.args [.var m])) (.pow (.var b) (.int (-1)))) ∨
  ∃ a b, a ≠ x ∧ b ≠ x ∧ b ≠ N ∧
    (∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0) ∧
    g = .app2 .add (.var a) (.app2 .mul (.var b) (.var x)) ∧ S = .app2 .mul (.head
      ⟨"rubi1", "Denominator"⟩ (.args [.var m])) (.pow (.var b) (.int (-1)))

/-- `∫ F dx = (k/u') · (∫ H dy)[y = u ^ (1/k)]`, where `F = H(u ^ (1/k)) · u ^ (1/k - 1)`. -/
theorem antiderivSubstHoldsF_root (K : PowerCalc I P) (A : PowerAlg I P) (D : ReadsDenominator I)
    (hg : RootBase I P cs x N m g S) (ho : (Expr.pow g (.var m)).occurs F = true)
    (hm : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ q : ℚ, env m = q)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ (q : ℚ) (v y w : 𝕜),
      RootAt I P env x g m q v y w →
        Carry I P w (Function.update env x v) (Function.update env x y) F H)
    (hmx : m ≠ x := by decide) (hNx : N ≠ x := by decide) (hmN : m ≠ N := by decide) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul S (.var N)) [(N, H)]
      [(N, .pow g (.app2 .mul (.int 1) (.pow ((.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))
        (.int (-1)))))] := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hd => ?_
  obtain ⟨q, hq⟩ := hm env hcs
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hD : ∀ E : String → 𝕜, E m = env m →
      DefinedF I P E (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) ∧ evalF I P E (.head
        ⟨"rubi1", "Denominator"⟩ (.args [.var m])) = q.den := fun E hE => D.eval (hE.trans hq)
  -- the base is linear in `x`
  obtain ⟨β, hβ, hlin, hdef, hS⟩ : ∃ β : 𝕜, β ≠ 0 ∧
      (∀ v, evalF I P (Function.update env x v) g =
        evalF I P (Function.update env x 0) g + β * v) ∧
      (∀ v, DefinedF I P (Function.update env x v) g) ∧
      ∀ E : String → 𝕜, (∀ n, n ≠ x → n ≠ N → E n = env n) →
        DefinedF I P E S ∧ evalF I P E S = q.den * β⁻¹ := by
    obtain ⟨rfl, rfl⟩ | ⟨b, hbx, hbN, hb, rfl, rfl⟩ | ⟨a, b, hax, hbx, hbN, hb, rfl, rfl⟩ := hg
    · exact ⟨1, one_ne_zero, fun v => by simp [evalF], fun v => trivial, fun E hE => by
        simpa using hD E (hE m hmx hmN)⟩
    · refine ⟨env b, hb env hcs, fun v => by simp [evalF, hbx], fun v => ⟨trivial, trivial⟩,
        fun E hE => ?_⟩
      obtain ⟨d, e⟩ := hD E (hE m hmx hmN)
      refine ⟨⟨d, trivial, trivial, .inl ⟨rfl, -1, by simp [evalF], fun _ => ?_⟩⟩, ?_⟩
      · simpa [evalF, hE b hbx hbN] using hb env hcs
      · simp only [evalF] at e ⊢
        rw [e, hE b hbx hbN, Int.cast_neg, Int.cast_one, K.pow_neg_one]
    · refine ⟨env b, hb env hcs, fun v => by simp [evalF, hbx, hax],
        fun v => ⟨trivial, trivial, trivial⟩, fun E hE => ?_⟩
      obtain ⟨d, e⟩ := hD E (hE m hmx hmN)
      refine ⟨⟨d, trivial, trivial, .inl ⟨rfl, -1, by simp [evalF], fun _ => ?_⟩⟩, ?_⟩
      · simpa [evalF, hE b hbx hbN] using hb env hcs
      · simp only [evalF] at e ⊢
        rw [e, hE b hbx hbN, Int.cast_neg, Int.cast_one, K.pow_neg_one]
  have hp : ∀ v, DefinedF I P (Function.update env x v) F →
      P.powDefined (evalF I P (Function.update env x v) g) (env m) := fun v hv => by
    have := ((definedF_of_occurs rfl F ho).1 hv).2.2
    simpa [Expr.closed, evalF, hmx] using this
  have hv : ∀ v, DefinedF I P (Function.update env x v)
      (.pow g (.app2 .mul (.int 1) (.pow ((.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.int
        (-1))))) = P.powDefined
        (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹ ∧
      evalF I P (Function.update env x v) (.pow g (.app2 .mul (.int 1) (.pow ((.head
        ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.int (-1))))) =
        P.pow (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹ := fun v => by
    obtain ⟨d, e⟩ := hD (Function.update env x v) (Function.update_of_ne hmx _ _)
    have e2 : evalF I P (Function.update env x v) (.app2 .mul (.int 1) (.pow ((.head
      ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.int (-1)))) =
        (q.den : 𝕜)⁻¹ := by
      simp only [evalF] at e ⊢
      rw [e, Int.cast_neg, Int.cast_one, K.pow_neg_one, one_mul]
    refine ⟨propext ⟨fun h => ?_, fun h => ⟨hdef v, ⟨trivial, d, trivial, .inl ⟨rfl, -1,
      by simp [evalF], fun _ => by rw [e]; exact hk⟩⟩, .inr (by rw [e2]; exact h)⟩⟩, ?_⟩
    · have := h.2.2.resolve_left (by simp [Expr.closed])
      rwa [e2] at this
    · rw [show evalF I P _ (.pow g _) = P.pow _ _ from rfl, e2]
  have r := fun v hv' => RootAt.of_defined (g := g) K A D hq hmx (hp v hv')
  have ht := hd.self_of_nhds
  have hr : P.powDefined (evalF I P (Function.update env x t) g) (q.den : 𝕜)⁻¹ :=
    A.root_defined K (hq ▸ hp t ht)
  have h1 : P.powDefined (evalF I P (Function.update env x t) g) ((q.den : 𝕜)⁻¹ - 1) :=
    K.defined_of_eq (-1) hr (by push_cast; ring)
  refine ⟨q.den * β⁻¹, (q.den : 𝕜)⁻¹ *
    P.pow (evalF I P (Function.update env x t) g) ((q.den : 𝕜)⁻¹ - 1) * β, ?_⟩
  simp only [(hv _).2]
  refine ⟨hd.mono fun v hv' => ?_, ?_, mul_ne_zero (mul_ne_zero (inv_ne_zero hk)
    (A.ne_zero _ _ h1)) hβ, hd.mono fun v hv' => (h env hcs q v _ _ (r v hv') hv').1, ?_,
    fun Φ v => ?_⟩
  · rw [(hv v).1]
    exact A.root_defined K (hq ▸ hp v hv')
  · have hl : HasStrictDerivAt (fun v => evalF I P (Function.update env x v) g) β t := by
      have := ((hasStrictDerivAt_id t).const_mul β).const_add
        (evalF I P (Function.update env x 0) g)
      simp only [id, mul_one] at this
      exact this.congr_of_eventuallyEq (.of_forall fun v => (hlin v).symm)
    exact (K.hasStrictDerivAt hr).comp t hl
  · rw [(h env hcs q t _ _ (r t ht) ht).2]
    field_simp
  · obtain ⟨d, e⟩ := hS (substEnvF I P env [N]
      [(N, .pow g (.app2 .mul (.int 1) (.pow ((.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))
        (.int (-1)))))] Φ x v) fun n h₁ h₂ => by
        simp [substEnvF, h₁, h₂]
    refine ⟨⟨d, trivial⟩, ?_⟩
    rw [show evalF I P _ (.app2 .mul S _) = _ * _ from rfl, e]
    congr 1
    have := congrArg (Φ N) (hv v).2
    simpa [evalF, substEnvF, substAtF, hNx] using this

end OSR.FractionalPower
