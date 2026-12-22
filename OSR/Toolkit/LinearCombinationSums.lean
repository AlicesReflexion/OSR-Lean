module

public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-!
# Linear combinations of integrals: sums over coefficients

Rules with `Sum` split a polynomial `P(t)` by the residue of the exponent.

* `sum_residues`, `sum_classes`: `P(t)` is the sum over `j < n` of the terms whose exponent is `j`
  modulo `n`;
* `sum_pairs`: the same with the terms for `j` and `j + n / 2` together;
* `sum_even_odd`: the even and the odd part, and `binomial_even_odd` for a power of `1 + y`.

`coeffSum`, `coeffSumHalf`, and `binomialSum` are the summands as the statements read them.
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial

variable {α : Type} [Field α] [CharZero α] {E : Ext α}

omit [CharZero α] in
/-- The terms with exponents `j, j + n, j + 2 n, …` do not depend on where the sum stops. -/
theorem sum_residue_eq (p : α[X]) (t : α) {n j K M : ℕ} (hK : p.natDegree < j + K * n)
    (hM : p.natDegree < j + M * n) :
    ∑ k ∈ Finset.range K, p.coeff (j + k * n) * t ^ (j + k * n) =
      ∑ k ∈ Finset.range M, p.coeff (j + k * n) * t ^ (j + k * n) := by
  have key : ∀ {K M : ℕ}, K ≤ M → p.natDegree < j + K * n →
      ∑ k ∈ Finset.range K, p.coeff (j + k * n) * t ^ (j + k * n) =
        ∑ k ∈ Finset.range M, p.coeff (j + k * n) * t ^ (j + k * n) := by
    intro K M h hK
    refine Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [coeff_eq_zero_of_natDegree_lt (hK.trans_le (by gcongr)), zero_mul]
  rcases le_total K M with h | h
  · exact key h hK
  · exact (key h hM).symm

omit [CharZero α] in
theorem sum_range_mul (f : ℕ → α) (n K : ℕ) : ∑ i ∈ Finset.range (n * K), f i =
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range K, f (j + k * n) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ, show n * K + j = j + K * n by ring]

/-- **A polynomial by residues of the exponent.** -/
theorem sum_residues {f : PFun α} (hf : IsPoly f) {n : ℕ} (hn : 0 < n) (K : ℕ → ℕ)
    (hK : ∀ j < n, (toPoly f.val).natDegree < j + K j * n) (t : α) :
    f.val t = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (K j),
      (toPoly f.val).coeff (j + k * n) * t ^ (j + k * n) := by
  have h : (toPoly f.val).natDegree < n * ((toPoly f.val).natDegree + 1) :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hn)
  rw [eval_coeffs hf h, sum_range_mul]
  refine Finset.sum_congr rfl fun j hj => sum_residue_eq _ _ ?_ (hK j (Finset.mem_range.1 hj))
  rw [Nat.mul_comm]
  omega

omit [CharZero α] in
/-- A sum over the integers from `0` to `m`. -/
theorem sum_Icc_int (g : ℤ → α) (m : ℤ) :
    ∑ k ∈ Finset.Icc 0 m, g k = ∑ k ∈ Finset.range (m + 1).toNat, g k := by
  rcases le_or_gt 0 (m + 1) with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    obtain rfl : m = n - 1 := by omega
    rw [show ((n : ℤ) - 1 + 1).toNat = n by simp]
    refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact_mod_cast h
    · intro b hb; rw [Finset.mem_Icc] at hb
      exact ⟨b.toNat, by rw [Finset.mem_range]; omega, by omega⟩
    · intro k _; rfl
  · rw [Finset.Icc_eq_empty (by omega), show (m + 1).toNat = 0 by omega]; simp

/-- **A sum over the natural numbers up to a rational bound.** -/
theorem finiteSum_nat (hS : E.Gives finiteSum.sym finiteSumMeaning) {g : PFun α} {b : α} (q : ℚ)
    (hb : b = q) {c : ℕ → α} (hg : ∀ k : ℕ, g.dom k ∧ g.val k = c k) :
    ((∃ v, g.dom v) ∧ E.bindDefined finiteSum.sym [g] [0, b]) ∧
      E.bind finiteSum.sym [g.val] [0, b] = ∑ k ∈ Finset.range (⌊q⌋ + 1).toNat, c k := by
  subst hb
  have h0 : sumRange (0 : α) (q : α) = Finset.Icc 0 ⌊q⌋ := by simpa using sumRange_cast (α := α) 0 q
  have h1 : ∀ k ∈ Finset.Icc (0 : ℤ) ⌊q⌋, ((k.toNat : ℕ) : α) = (k : α) := fun k hk => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Finset.mem_Icc.1 hk).1]
  refine ⟨⟨⟨_, (hg 0).1⟩, (hS.2 _ _).2 ⟨⟨0, Int.cast_zero⟩, ⟨q, rfl⟩, fun k hk => ?_⟩⟩, ?_⟩
  · rw [h0] at hk
    exact h1 k hk ▸ (hg k.toNat).1
  · rw [hS.1]
    change ∑ k ∈ sumRange (0 : α) (q : α), g.val (k : α) = _
    rw [h0, sum_Icc_int]
    exact Finset.sum_congr rfl fun k _ => by rw [Int.cast_natCast, (hg k).2]

/-- Enough terms to reach the degree `N`. -/
theorem lt_residue {N j n : ℕ} {q : ℚ} (h : (N : ℚ) ≤ j + q * n) (hn : 0 < n) :
    N < j + (⌊q⌋ + 1).toNat * n := by
  have h1 : (q : ℚ) < ((⌊q⌋ + 1).toNat : ℕ) := by
    refine (Int.lt_floor_add_one q).trans_le ?_
    exact_mod_cast Int.self_le_toNat (⌊q⌋ + 1)
  have h2 : (0 : ℚ) < n := by exact_mod_cast hn
  have h3 : (N : ℚ) < (j + (⌊q⌋ + 1).toNat * n : ℕ) := by
    push_cast
    exact h.trans_lt (by gcongr)
  exact_mod_cast h3

omit [CharZero α] in
theorem toInt_nat (I : Interp α) {e : α} (n : ℕ) (h : e = n) : I.toInt? e = some (n : ℤ) := by
  rw [h, ← Int.cast_natCast, I.toInt?_cast]

omit [CharZero α] in
/-- A power whose exponent is a natural number, as a sum reads it. -/
theorem intPow_nat (I : Interp α) (x : α) {e : α} (n : ℕ) (h : e = n) :
    (∃ n, I.toInt? e = some n ∧ (n < 0 → ¬x = 0)) ∧
      (match I.toInt? e with | some n => x ^ n | none => 0) = x ^ n := by
  rw [toInt_nat I n h]
  exact ⟨⟨_, rfl, fun h => absurd h (by omega)⟩, zpow_natCast x n⟩

/-- One term `Coeff[P, x, i] x^e` of a sum. -/
theorem coeff_term {I : Interp α} (hC : I.ext.Gives coefficient.sym coeffMeaning) {f : PFun α}
    (hf : IsPoly f) (x : α) {i e : α} (m n : ℕ) (hi : i = m) (he : e = n) :
    (((∃ v, f.dom v) ∧ I.ext.bindDefined coefficient.sym [f] [i]) ∧
      ∃ n, I.toInt? e = some n ∧ (n < 0 → ¬x = 0)) ∧
    I.ext.bind coefficient.sym [f.val] [i] *
        (match I.toInt? e with | some n => x ^ n | none => 0) =
      (toPoly f.val).coeff m * x ^ n := by
  obtain ⟨h1, h2⟩ := coeff_eq hC hf m hi
  rw [h2, toInt_nat I n he]
  exact ⟨⟨⟨⟨0, (hf.choose_spec 0).1⟩, h1⟩, _, rfl, fun h => absurd h (by omega)⟩,
    congrArg _ (zpow_natCast x n)⟩

/-- **A polynomial by residues of the exponent modulo `K`**, as a sum of sums. -/
theorem sum_classes (hS : E.Gives finiteSum.sym finiteSumMeaning) {f g : PFun α}
    (hf : IsPoly f) (x : α) (K : ℕ) (hK : 0 < K) (h : ℕ → PFun α) (b : ℕ → α) (q : ℕ → ℚ)
    (hb : ∀ j, b j = q j) (hq : ∀ j, ((toPoly f.val).natDegree : ℚ) ≤ j + q j * K)
    (hh : ∀ j k : ℕ, (h j).dom k ∧ (h j).val k = (toPoly f.val).coeff (j + k * K) * x ^ (k * K))
    (hg : ∀ j : ℕ, ((∃ v, (h j).dom v) ∧ E.bindDefined finiteSum.sym [h j] [0, b j]) →
      g.dom j ∧ g.val j = x ^ j * E.bind finiteSum.sym [(h j).val] [0, b j])
    {B : α} (hB : B = K - 1) :
    ((∃ v, g.dom v) ∧ E.bindDefined finiteSum.sym [g] [0, B]) ∧
      E.bind finiteSum.sym [g.val] [0, B] = f.val x := by
  have h1 := fun j => finiteSum_nat hS (q j) (hb j) (hh j)
  obtain ⟨h2, h3⟩ := finiteSum_nat hS (g := g) (b := B) ((K : ℚ) - 1) (by rw [hB]; push_cast; rfl)
    (fun j => hg j (h1 j).1)
  refine ⟨h2, ?_⟩
  have h4 : (⌊(K : ℚ) - 1⌋ + 1).toNat = K := by
    rw [Int.floor_sub_one, Int.floor_natCast, sub_add_cancel, Int.toNat_natCast]
  rw [h3, h4, sum_residues hf hK (fun j => (⌊q j⌋ + 1).toNat) (fun j _ => lt_residue (hq j) hK) x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h1 j).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring

/-- **A polynomial with degree below `2 K`** as a sum of pairs of terms. -/
theorem sum_pairs (hS : E.Gives finiteSum.sym finiteSumMeaning) {f g : PFun α}
    (hf : IsPoly f) (x : α) (K : ℕ) (hN : (toPoly f.val).natDegree < 2 * K) (u : α)
    (hg : ∀ j : ℕ, g.dom j ∧ g.val j = x ^ j * ((toPoly f.val).coeff j +
      (toPoly f.val).coeff (K + j) * x ^ K) * u) {B : α} (hB : B = K - 1) :
    ((∃ v, g.dom v) ∧ E.bindDefined finiteSum.sym [g] [0, B]) ∧
      E.bind finiteSum.sym [g.val] [0, B] = f.val x * u := by
  obtain ⟨h2, h3⟩ := finiteSum_nat hS (g := g) (b := B) ((K : ℚ) - 1) (by rw [hB]; push_cast; rfl)
      hg
  refine ⟨h2, ?_⟩
  have h4 : (⌊(K : ℚ) - 1⌋ + 1).toNat = K := by
    rw [Int.floor_sub_one, Int.floor_natCast, sub_add_cancel, Int.toNat_natCast]
  rw [h3, h4, eval_coeffs hf hN, two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring

/-- The terms `Coeff[P, x, i(k)] x^e(k)` of a sum in `k`, as the statements read them. -/
@[reducible] noncomputable def coeffSum (I : Interp α) (f : PFun α) (x : α) (i e : α → α) : PFun α
    where
  val v := I.ext.bind coefficient.sym [f.val] [i v] *
    (match I.toInt? (e v) with | some n => x ^ n | none => 0)
  dom v := ((∃ v, f.dom v) ∧ I.ext.bindDefined coefficient.sym [f] [i v]) ∧
    ∃ n, I.toInt? (e v) = some n ∧ (n < 0 → ¬x = 0)

/-- **A polynomial as its even part plus `x` times an even polynomial.** -/
theorem sum_even_odd (hS : E.Gives finiteSum.sym finiteSumMeaning) {f g₀ g₁ : PFun α}
    (hf : IsPoly f) (x : α) {b₀ b₁ : α} (q₀ q₁ : ℚ) (hb₀ : b₀ = q₀) (hb₁ : b₁ = q₁)
    (h₀ : ((toPoly f.val).natDegree : ℚ) ≤ q₀ * 2) (h₁ : ((toPoly f.val).natDegree : ℚ) ≤ 1 + q₁ *
        2)
    (hg₀ : ∀ k : ℕ, g₀.dom k ∧ g₀.val k = (toPoly f.val).coeff (2 * k) * x ^ (2 * k))
    (hg₁ : ∀ k : ℕ, g₁.dom k ∧ g₁.val k = (toPoly f.val).coeff (2 * k + 1) * x ^ (2 * k)) :
    ((∃ v, g₀.dom v) ∧ E.bindDefined finiteSum.sym [g₀] [0, b₀]) ∧
    ((∃ v, g₁.dom v) ∧ E.bindDefined finiteSum.sym [g₁] [0, b₁]) ∧
      f.val x = E.bind finiteSum.sym [g₀.val] [0, b₀] +
        x * E.bind finiteSum.sym [g₁.val] [0, b₁] := by
  obtain ⟨h2, h3⟩ := finiteSum_nat hS q₀ hb₀ hg₀
  obtain ⟨h4, h5⟩ := finiteSum_nat hS q₁ hb₁ hg₁
  refine ⟨h2, h4, ?_⟩
  rw [h3, h5, sum_residues hf two_pos (fun j => if j = 0 then (⌊q₀⌋ + 1).toNat else (⌊q₁⌋ +
      1).toNat)
    (fun j hj => ?_) x]
  · rw [show Finset.range 2 = {0, 1} from rfl, Finset.sum_pair zero_ne_one, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [Nat.zero_add, Nat.mul_comm]
    · exact Finset.sum_congr rfl fun k _ => by
        rw [Nat.add_comm, Nat.mul_comm, pow_succ]; ring
  · interval_cases j
    · exact lt_residue (by push_cast; linarith) two_pos
    · exact lt_residue (by push_cast; linarith) two_pos

/-- `sum_even_odd` for the sums of coefficients in the statements. -/
theorem coeffSum_even_odd {I : Interp α} (hC : I.ext.Gives coefficient.sym coeffMeaning)
    (hS : I.ext.Gives finiteSum.sym finiteSumMeaning) {f : PFun α} (hf : IsPoly f) (x : α)
    {b₀ b₁ : α} (q₀ q₁ : ℚ) (hb₀ : b₀ = q₀) (hb₁ : b₁ = q₁)
    (h₀ : ((toPoly f.val).natDegree : ℚ) ≤ q₀ * 2)
    (h₁ : ((toPoly f.val).natDegree : ℚ) ≤ 1 + q₁ * 2) :
    ((∃ v, (coeffSum I f x (2 * ·) (2 * ·)).dom v) ∧
      I.ext.bindDefined finiteSum.sym [coeffSum I f x (2 * ·) (2 * ·)] [0, b₀]) ∧
    ((∃ v, (coeffSum I f x (2 * · + 1) (2 * ·)).dom v) ∧
      I.ext.bindDefined finiteSum.sym [coeffSum I f x (2 * · + 1) (2 * ·)] [0, b₁]) ∧
      f.val x = I.ext.bind finiteSum.sym [(coeffSum I f x (2 * ·) (2 * ·)).val] [0, b₀] +
        x * I.ext.bind finiteSum.sym [(coeffSum I f x (2 * · + 1) (2 * ·)).val] [0, b₁] :=
  sum_even_odd hS hf x q₀ q₁ hb₀ hb₁ h₀ h₁
    (fun k => coeff_term hC hf x (2 * k) (2 * k) (by push_cast; rfl) (by push_cast; rfl))
    (fun k => coeff_term hC hf x (2 * k + 1) (2 * k) (by push_cast; rfl) (by push_cast; rfl))

/-- `coeffSum` where `i(k)` and `e(k)` contain the factor `2^-1`, whose definedness is read too. -/
@[reducible] noncomputable def coeffSumHalf (I : Interp α) (f : PFun α) (x : α) (i e : α → α) :
    PFun α where
  val := (coeffSum I f x i e).val
  dom v := ((∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∧
      (∃ v, f.dom v) ∧ I.ext.bindDefined coefficient.sym [f] [i v]) ∧
    (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∧
      ∃ n, I.toInt? (e v) = some n ∧ (n < 0 → ¬x = 0)

omit [CharZero α] in
/-- The integral of a factor times a sum, once the sum is known. -/
theorem sum_goal {gv : α → α} {gd : α → Prop} {B T Y R : α} {D : Prop} (hD : D) (hR : T * Y = R)
    (r : ((∃ v, (PFun.mk gv gd).dom v) ∧ E.bindDefined finiteSum.sym [⟨gv, gd⟩] [0, B]) ∧
      E.bind finiteSum.sym [(PFun.mk gv gd).val] [0, B] = Y) :
    (D ∧ (∃ v, gd v) ∧ E.bindDefined finiteSum.sym [⟨gv, gd⟩] [0, B]) ∧
      T * E.bind finiteSum.sym [gv] [0, B] = R :=
  ⟨⟨hD, r.1⟩, by rw [← hR, ← r.2]⟩

/-- **The binomial formula** as an even part plus `y` times an even polynomial. -/
theorem binomial_even_odd (hS : E.Gives finiteSum.sym finiteSumMeaning) {g₀ g₁ : PFun α}
    (y : α) (n : ℕ) {b₀ b₁ : α} (q₀ q₁ : ℚ) (hb₀ : b₀ = q₀) (hb₁ : b₁ = q₁)
    (h₀ : (n : ℚ) ≤ q₀ * 2) (h₁ : (n : ℚ) ≤ 1 + q₁ * 2)
    (hg₀ : ∀ k : ℕ, g₀.dom k ∧ g₀.val k = (n.choose (2 * k) : α) * y ^ (2 * k))
    (hg₁ : ∀ k : ℕ, g₁.dom k ∧ g₁.val k = (n.choose (2 * k + 1) : α) * y ^ (2 * k)) :
    ((∃ v, g₀.dom v) ∧ E.bindDefined finiteSum.sym [g₀] [0, b₀]) ∧
    ((∃ v, g₁.dom v) ∧ E.bindDefined finiteSum.sym [g₁] [0, b₁]) ∧
      (1 + y) ^ n = E.bind finiteSum.sym [g₀.val] [0, b₀] +
        y * E.bind finiteSum.sym [g₁.val] [0, b₁] := by
  have hp : toPoly (fun v : α => (1 + v) ^ n) = (1 + X) ^ n := toPoly_eq fun v => by simp
  have hN : (((1 + X : α[X]) ^ n).natDegree : ℚ) ≤ n := by
    refine Nat.cast_le.2 (natDegree_pow_le.trans ?_)
    exact (Nat.mul_le_mul_left n (natDegree_add_le_of_degree_le (by simp) natDegree_X_le)).trans
      (Nat.mul_one n).le
  refine sum_even_odd hS (f := ⟨fun v => (1 + v) ^ n, fun _ => True⟩)
    ⟨(1 + X) ^ n, fun v => ⟨trivial, by simp⟩⟩ y q₀ q₁ hb₀ hb₁ ?_ ?_ ?_ ?_
  · rw [hp]; exact hN.trans h₀
  · rw [hp]; exact hN.trans h₁
  · intro k; rw [hp, coeff_one_add_X_pow]; exact hg₀ k
  · intro k; rw [hp, coeff_one_add_X_pow]; exact hg₁ k

/-- One term `Binomial[n, i] c^(-2 k) d^(2 k) x^(2 k)`, as the statements read it. -/
theorem binomial_term {I : Interp α} (hB : I.ext.Gives binomial.sym binomialMeaning) {c : α}
    (hc : c ≠ 0) (d x : α) (n k m : ℕ) {i : α} (hi : i = m) :
    (((I.ext.headDefined binomial.sym [(n : α), i] ∧
      ∃ n, I.toInt? (-1 * 2 * (k : α)) = some n ∧ (n < 0 → ¬c = 0)) ∧
      ∃ n, I.toInt? (2 * (k : α)) = some n ∧ (n < 0 → ¬d = 0)) ∧
      ∃ n, I.toInt? (2 * (k : α)) = some n ∧ (n < 0 → ¬x = 0)) ∧
    I.ext.head binomial.sym [(n : α), i] *
        (match I.toInt? (-1 * 2 * (k : α)) with | some n => c ^ n | none => 0) *
        (match I.toInt? (2 * (k : α)) with | some n => d ^ n | none => 0) *
        (match I.toInt? (2 * (k : α)) with | some n => x ^ n | none => 0) =
      (n.choose m : α) * (d * x * c⁻¹) ^ (2 * k) := by
  subst hi
  have h1 : I.toInt? (-1 * 2 * (k : α)) = some (-((2 * k : ℕ) : ℤ)) := by
    rw [show (-1 * 2 * (k : α)) = ((-((2 * k : ℕ) : ℤ) : ℤ) : α) by push_cast; ring, I.toInt?_cast]
  have h2 := toInt_nat I (e := 2 * (k : α)) (2 * k) (by push_cast; rfl)
  rw [h1, h2, (hB [(n : α), (m : α)]).1]
  refine ⟨⟨⟨⟨(hB [(n : α), (m : α)]).2.2 ⟨⟨n, rfl⟩, m, rfl⟩, _, rfl, fun _ => hc⟩, _, rfl, fun h =>
      absurd h (by omega)⟩,
    _, rfl, fun h => absurd h (by omega)⟩, ?_⟩
  change ((natValue (n : α)).choose (natValue (m : α)) : α) * c ^ (-((2 * k : ℕ) : ℤ)) *
    d ^ ((2 * k : ℕ) : ℤ) * x ^ ((2 * k : ℕ) : ℤ) = _
  rw [Heads.natValue_cast, Heads.natValue_cast, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
    mul_pow, mul_pow, inv_pow]
  ring

/-- The terms of the two sums of binomial coefficients, as the statements read them. -/
@[reducible] noncomputable def binomialSum (I : Interp α) (n c d x : α) (i : α → α) : PFun α where
  val v := I.ext.head binomial.sym [n, i v] *
    (match I.toInt? (-1 * 2 * v) with | some n => c ^ n | none => 0) *
    (match I.toInt? (2 * v) with | some n => d ^ n | none => 0) *
    (match I.toInt? (2 * v) with | some n => x ^ n | none => 0)
  dom v := ((I.ext.headDefined binomial.sym [n, i v] ∧
      ∃ n, I.toInt? (-1 * 2 * v) = some n ∧ (n < 0 → ¬c = 0)) ∧
      ∃ n, I.toInt? (2 * v) = some n ∧ (n < 0 → ¬d = 0)) ∧
      ∃ n, I.toInt? (2 * v) = some n ∧ (n < 0 → ¬x = 0)

end OSR.Toolkit
