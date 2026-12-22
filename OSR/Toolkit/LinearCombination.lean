module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Results that are linear combinations of integrals

Many rules only split or rewrite the integrand: the result is `K₁ I₁ + K₂ I₂ + …` with constant
coefficients and no other term.  `Expr.linearIn` recognizes such a result.  Its derivative is the
same expression with each integral replaced by its integrand, so the rule holds if, wherever the
integrand is defined,

* the integrands of the new integrals are defined, and
* the result, read with each integral replaced by the value of its integrand, is defined and
  equals the integrand (`antiderivRecHoldsF_of_linear`).

The last part gives the identities of powers and square roots that such integrands need.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `e` mentions neither the bound variable nor an integral. -/
def constIn (x : String) (holes : List String) (e : Expr) : Bool :=
  e.varList.all fun n => n != x && !holes.contains n

/-- `e` is a linear combination of the integrals `holes`, with constant coefficients. -/
def linearIn (x : String) (holes : List String) : Expr → Bool
  | .var h => h != x && holes.contains h
  | .app1 .neg a => linearIn x holes a
  | .app2 .add a b => linearIn x holes a && linearIn x holes b
  | .app2 .sub a b => linearIn x holes a && linearIn x holes b
  | .app2 .mul a b => (constIn x holes a && linearIn x holes b) ||
      (linearIn x holes a && constIn x holes b)
  | _ => false

section Congruence

variable {α : Type} [Field α]

/-- The value and the domain of an expression depend only on its free variables. -/
theorem evalF_congr_and (I : Interp α) (P : PowerExt I) (e : Expr) : ∀ {ρ ρ' : String → α},
    (∀ n ∈ e.varList, ρ n = ρ' n) →
      (evalF I P ρ e = evalF I P ρ' e ∧ evalArgsF I P ρ e = evalArgsF I P ρ' e) ∧
        (DefinedF I P ρ e ↔ DefinedF I P ρ' e) ∧
          (DefinedArgsF I P ρ e ↔ DefinedArgsF I P ρ' e) := by
  induction e with
  | var n => intro ρ ρ' h; simp [evalF, evalArgsF, DefinedF, DefinedArgsF, h n (by simp [Expr.varList])]
  | int n => intro ρ ρ' h; simp [evalF, evalArgsF, DefinedF, DefinedArgsF]
  | const c => intro ρ ρ' h; cases c; simp [evalF, evalArgsF, DefinedF, DefinedArgsF]
  | app1 o a ih =>
    intro ρ ρ' h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := ih (ρ := ρ) (ρ' := ρ') (by simpa [Expr.varList] using h)
    refine ⟨⟨?_, by simp [evalArgsF]⟩, ?_, by simp [DefinedArgsF]⟩
    · cases o <;> simp only [evalF, e1]
    · cases o <;> simp only [DefinedF, e1, d1]
  | app2 o a b iha ihb =>
    intro ρ ρ' h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha (ρ := ρ) (ρ' := ρ') fun n hn => h n (by simp [Expr.varList, hn])
    obtain ⟨⟨e2, -⟩, d2, -⟩ := ihb (ρ := ρ) (ρ' := ρ') fun n hn => h n (by simp [Expr.varList, hn])
    refine ⟨⟨?_, by simp [evalArgsF]⟩, ?_, by simp [DefinedArgsF]⟩
    · cases o <;> simp only [evalF, e1, e2]
    · cases o <;> simp only [DefinedF, e1, e2, d1, d2]
  | pow a b iha ihb =>
    intro ρ ρ' h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha (ρ := ρ) (ρ' := ρ') fun n hn => h n (by simp [Expr.varList, hn])
    obtain ⟨⟨e2, -⟩, d2, -⟩ := ihb (ρ := ρ) (ρ' := ρ') fun n hn => h n (by simp [Expr.varList, hn])
    simp only [evalF, evalArgsF, DefinedF, DefinedArgsF, e1, e2, d1, d2, and_self]
  | nil => intro ρ ρ' h; simp [evalF, evalArgsF, DefinedF, DefinedArgsF]
  | cons a r iha ihr =>
    intro ρ ρ' h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha (ρ := ρ) (ρ' := ρ') fun n hn => h n (by simp [Expr.varList, hn])
    obtain ⟨⟨-, e2⟩, -, d2⟩ := ihr (ρ := ρ) (ρ' := ρ') fun n hn => h n (by simp [Expr.varList, hn])
    simp only [evalF, evalArgsF, DefinedF, DefinedArgsF, e1, e2, d1, d2, and_self]
  | head s a ih =>
    intro ρ ρ' h
    obtain ⟨⟨-, e1⟩, -, d1⟩ := ih (ρ := ρ) (ρ' := ρ') (by simpa [Expr.varList] using h)
    simp only [evalF, evalArgsF, DefinedF, DefinedArgsF, e1, d1, and_self]
  | fn f a ih =>
    intro ρ ρ' h
    obtain ⟨⟨-, e1⟩, -, d1⟩ := ih (ρ := ρ) (ρ' := ρ') (by simpa [Expr.varList] using h)
    simp only [evalF, evalArgsF, DefinedF, DefinedArgsF, e1, d1, and_self]
  | bind s x b a _ iha =>
    intro ρ ρ' h
    have hb : ∀ n ∈ b.varList, n ≠ x → ρ n = ρ' n :=
      fun n hn hx => h n (mem_varList_bind.2 (Or.inl ⟨hn, hx⟩))
    obtain ⟨⟨-, e1⟩, -, d1⟩ := iha (ρ := ρ) (ρ' := ρ')
      fun n hn => h n (mem_varList_bind.2 (Or.inr hn))
    simp only [evalF, evalArgsF, DefinedF, DefinedArgsF, e1, d1, evalBodies_congr I x b hb,
      evalFns_congr I x b hb, somewhere_congr I x b hb, and_self]

theorem evalF_congr (I : Interp α) (P : PowerExt I) (e : Expr) {ρ ρ' : String → α}
    (h : ∀ n ∈ e.varList, ρ n = ρ' n) : evalF I P ρ e = evalF I P ρ' e :=
  (evalF_congr_and I P e h).1.1

theorem definedF_congr (I : Interp α) (P : PowerExt I) (e : Expr) {ρ ρ' : String → α}
    (h : ∀ n ∈ e.varList, ρ n = ρ' n) : DefinedF I P ρ e ↔ DefinedF I P ρ' e :=
  (evalF_congr_and I P e h).2.1

end Congruence

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The assignment `env`, with the values `w` for the integrals. -/
def holeEnv (env : String → 𝕜) (holes : List String) (w : String → 𝕜) : String → 𝕜 :=
  fun n => if n ∈ holes then w n else env n

/-- A linear combination of the integrals is differentiated by replacing each integral by its
derivative, and its domain does not depend on the integrals. -/
theorem linearIn_deriv {holes : List String} (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜)
    (w : String → 𝕜) (t : 𝕜) (hΦ : ∀ h ∈ holes, HasDerivAt (Φ h) (w h) t) :
    ∀ G : Expr, linearIn "x" holes G = true →
      HasDerivAt (fun v => evalF I P (recEnv env holes Φ "x" v) G)
          (evalF I P (holeEnv env holes w) G) t ∧
        ∀ v, DefinedF I P (recEnv env holes Φ "x" v) G ↔ DefinedF I P (holeEnv env holes w) G := by
  have const : ∀ (K : Expr), constIn "x" holes K = true → ∀ v,
      evalF I P (recEnv env holes Φ "x" v) K = evalF I P (holeEnv env holes w) K ∧
        (DefinedF I P (recEnv env holes Φ "x" v) K ↔ DefinedF I P (holeEnv env holes w) K) := by
    intro K hK v
    have e : ∀ n ∈ K.varList, recEnv env holes Φ "x" v n = holeEnv env holes w n := by
      intro n hn
      have h := List.all_eq_true.1 hK n hn
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h
      simp [recEnv, holeEnv, Function.update_of_ne h.1, h.2]
    exact ⟨evalF_congr I P K e, definedF_congr I P K e⟩
  intro G
  induction G with
  | var h =>
    intro hG
    simp only [linearIn, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq]
      at hG
    refine ⟨?_, fun v => by simp [DefinedF]⟩
    simpa [evalF, recEnv, holeEnv, Function.update_of_ne hG.1, hG.2] using hΦ h hG.2
  | app1 o a ih =>
    intro hG
    cases o with
    | neg => exact ⟨by simp only [evalF]; exact (ih hG).1.neg, fun v => by
        simpa only [DefinedF] using (ih hG).2 v⟩
    | _ => simp [linearIn] at hG
  | app2 o a b iha ihb =>
    intro hG
    cases o with
    | add =>
      simp only [linearIn, Bool.and_eq_true] at hG
      obtain ⟨a1, a2⟩ := iha hG.1
      obtain ⟨b1, b2⟩ := ihb hG.2
      exact ⟨by simp only [evalF]; exact a1.add b1, fun v => by simp only [DefinedF, a2, b2]⟩
    | sub =>
      simp only [linearIn, Bool.and_eq_true] at hG
      obtain ⟨a1, a2⟩ := iha hG.1
      obtain ⟨b1, b2⟩ := ihb hG.2
      exact ⟨by simp only [evalF]; exact a1.sub b1, fun v => by simp only [DefinedF, a2, b2]⟩
    | mul =>
      simp only [linearIn, Bool.or_eq_true, Bool.and_eq_true] at hG
      rcases hG with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨b1, b2⟩ := ihb hb
        refine ⟨?_, fun v => by simp only [DefinedF, (const a ha v).2, b2]⟩
        simp only [evalF, (const a ha _).1]
        exact b1.const_mul _
      · obtain ⟨a1, a2⟩ := iha ha
        refine ⟨?_, fun v => by simp only [DefinedF, (const b hb v).2, a2]⟩
        simp only [evalF, (const b hb _).1]
        exact a1.mul_const _
    | _ => simp [linearIn] at hG
  | _ => intro hG; simp [linearIn] at hG

/-- **Linear combinations of integrals.**  A rule whose result is one holds if, wherever the
integrand is defined, the new integrands are defined and the same combination of their values is
defined and equals the integrand. -/
theorem antiderivRecHoldsF_of_linear {cs : List Cond} {F G : Expr} {ints : List (String × Expr)}
    (hG : linearIn "x" (ints.map (·.1)) G = true)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ v : 𝕜,
      DefinedF I P (Function.update env "x" v) F →
        (∀ i ∈ ints, DefinedF I P (Function.update env "x" v) i.2) ∧
        ∀ w : String → 𝕜, (∀ i ∈ ints, w i.1 = evalF I P (Function.update env "x" v) i.2) →
          DefinedF I P (holeEnv env (ints.map (·.1)) w) G ∧
            evalF I P (holeEnv env (ints.map (·.1)) w) G =
              evalF I P (Function.update env "x" v) F) :
    AntiderivRecHoldsF I P "x" cs F G ints := by
  intro env hc t hF
  refine ⟨fun i hi => hF.mono fun v hv => (h env hc v hv).1 i hi, fun Φ hΦ => ?_⟩
  have hw : ∀ i ∈ ints, deriv (Φ i.1) t = evalF I P (Function.update env "x" t) i.2 :=
    fun i hi => (hΦ i hi).deriv
  obtain ⟨hd, he⟩ := (h env hc t hF.self_of_nhds).2 (fun n => deriv (Φ n) t) hw
  have hΦ' : ∀ n ∈ ints.map (·.1), HasDerivAt (Φ n) (deriv (Φ n) t) t := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact (hΦ i hi).differentiableAt.hasDerivAt
  obtain ⟨h1, h2⟩ := linearIn_deriv (I := I) (P := P) env Φ _ t hΦ' G hG
  exact ⟨Eventually.of_forall fun v => (h2 v).2 hd, he ▸ h1⟩

/-! ### Laws of powers, square roots, and functions -/

/-- What the proofs use about an interpretation, for `ℝ` and `ℂ`, with or without heads. -/
structure Laws (I : Interp 𝕜) (P : PowerExt I) : Prop where
  pow : PowerCalc I P
  alg : PowerAlg I P
  fn : FunCalc I
  root_sq : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u
  /-- Where a square root is defined and not zero, every power of its radicand is defined. -/
  root_pow : ∀ u p, I.rootDefined u 2 → u ≠ 0 → P.powDefined u p
  /-- A square root is the power `1/2`. -/
  pow_half : ∀ u, u ≠ 0 → P.pow u 2⁻¹ = I.root u 2
  /-- Where a power with a half-integer exponent is defined, so is the square root. -/
  root_of_half : ∀ u p (k : ℤ), P.powDefined u p → p + 2⁻¹ = k → I.rootDefined u 2
  root_of_pos : ∀ u, I.lt 0 u → I.rootDefined u 2 ∧ u ≠ 0
  root_zero : I.rootDefined 0 2
  sinh_defined : ∀ u, I.fnDefined .sinh u
  cosh_defined : ∀ u, I.fnDefined .cosh u

private theorem half_ne_int (j k : ℤ) (h : 2 * j + 1 = 2 * k) : False := by omega

theorem Laws.real : Laws Interp.real PowerExt.real where
  pow := PowerCalc.real
  alg := PowerAlg.real
  fn := FunCalc.real
  root_sq u h := Real.sq_sqrt h.2
  root_pow := RootPow.real.defined
  pow_half u _ := by
    change u ^ (2⁻¹ : ℝ) = √u
    rw [Real.sqrt_eq_rpow, one_div]
  root_of_half u p k h hk := by
    refine ⟨(intValue?_eq _ _).2 (by norm_num), h.elim le_of_lt fun ⟨_, j, hj⟩ => ?_⟩
    refine (half_ne_int j k ?_).elim
    have : 2 * (j : ℝ) + 1 = 2 * k := by rw [← hk, ← hj]; ring
    exact_mod_cast this
  root_of_pos u h := ⟨⟨(intValue?_eq _ _).2 (by norm_num), le_of_lt h⟩, ne_of_gt h⟩
  root_zero := ⟨(intValue?_eq _ _).2 (by norm_num), le_rfl⟩
  sinh_defined _ := trivial
  cosh_defined _ := trivial

theorem Laws.complex : Laws Interp.complex PowerExt.complex where
  pow := PowerCalc.complex
  alg := PowerAlg.complex
  fn := FunCalc.complex
  root_sq u h := InvCalc.complex.root_sq u h
  root_pow := RootPow.complex.defined
  pow_half u _ := rfl
  root_of_half u p k h hk := by
    refine ⟨(intValue?_eq _ _).2 (by norm_num), h.elim Or.inl fun ⟨_, j, hj⟩ => ?_⟩
    refine (half_ne_int j k ?_).elim
    have : 2 * (j : ℂ) + 1 = 2 * k := by rw [← hk, ← hj]; ring
    exact_mod_cast this
  root_of_pos u h := by
    have h : (0 : ℝ) < u.re := h.2.2
    refine ⟨⟨(intValue?_eq _ _).2 (by norm_num), Or.inl (Or.inl h)⟩, fun h0 => ?_⟩
    simp [h0] at h
  root_zero := ⟨(intValue?_eq _ _).2 (by norm_num), Or.inr rfl⟩
  sinh_defined _ := trivial
  cosh_defined _ := trivial

theorem Laws.realWith (E : Ext ℝ) : Laws (Interp.real.withExt E) (PowerExt.realWith E) :=
  let L := Laws.real
  ⟨PowerCalc.realWith E,
    ⟨L.alg.add, L.alg.mul_int, L.alg.ne_zero, L.alg.mul_base, L.alg.const_base⟩,
    FunCalc.realWith E, L.root_sq, L.root_pow, L.pow_half, L.root_of_half, L.root_of_pos,
    L.root_zero, L.sinh_defined, L.cosh_defined⟩

theorem Laws.complexWith (E : Ext ℂ) :
    Laws (Interp.complex.withExt E) (PowerExt.complexWith E) :=
  let L := Laws.complex
  ⟨PowerCalc.complexWith E,
    ⟨L.alg.add, L.alg.mul_int, L.alg.ne_zero, L.alg.mul_base, L.alg.const_base⟩,
    FunCalc.complexWith E, L.root_sq, L.root_pow, L.pow_half, L.root_of_half, L.root_of_pos,
    L.root_zero, L.sinh_defined, L.cosh_defined⟩

/-! ### Reading a rule

`val` and `Dom` are `evalF` and `DefinedF` in the form the proofs use: a power with a numeral
exponent is an integer power, and needs a nonzero base only if the exponent is negative. -/

/-- `evalF`, with integer powers for numeral exponents. -/
def val (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) : Expr → 𝕜
  | .var n => ρ n
  | .int z => (z : 𝕜)
  | .const .pi => I.pi
  | .app1 .neg a => -val I P ρ a
  | .app1 .sin a => I.sin (val I P ρ a)
  | .app1 .cos a => I.cos (val I P ρ a)
  | .app1 .tan a => I.tan (val I P ρ a)
  | .app1 .arctan a => I.arctan (val I P ρ a)
  | .app1 .exp a => I.exp (val I P ρ a)
  | .app1 .ln a => I.ln (val I P ρ a)
  | .app1 o a => I.fn o (val I P ρ a)
  | .app2 .add a b => val I P ρ a + val I P ρ b
  | .app2 .sub a b => val I P ρ a - val I P ρ b
  | .app2 .mul a b => val I P ρ a * val I P ρ b
  | .app2 .root a b => I.root (val I P ρ a) (val I P ρ b)
  | .pow a e => match e with
    | .int z => val I P ρ a ^ z
    | _ => P.pow (val I P ρ a) (val I P ρ e)
  | e => evalF I P ρ e

/-- `DefinedF`, without the powers with numeral exponents that are always defined. -/
def Dom (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) : Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .neg a => Dom I P ρ a
  | .app1 .sin a => Dom I P ρ a
  | .app1 .cos a => Dom I P ρ a
  | .app1 .tan a => Dom I P ρ a ∧ I.tanDefined (val I P ρ a)
  | .app1 .arctan a => Dom I P ρ a ∧ I.arctanDefined (val I P ρ a)
  | .app1 .exp a => Dom I P ρ a
  | .app1 .ln a => Dom I P ρ a ∧ I.lnDefined (val I P ρ a)
  | .app1 o a => Dom I P ρ a ∧ I.fnDefined o (val I P ρ a)
  | .app2 .add a b => Dom I P ρ a ∧ Dom I P ρ b
  | .app2 .sub a b => Dom I P ρ a ∧ Dom I P ρ b
  | .app2 .mul a b => Dom I P ρ a ∧ Dom I P ρ b
  | .app2 .root a b => Dom I P ρ a ∧ Dom I P ρ b ∧ I.rootDefined (val I P ρ a) (val I P ρ b)
  | .pow a e => match e with
    | .int z => Dom I P ρ a ∧ (z < 0 → val I P ρ a ≠ 0)
    | _ => Dom I P ρ a ∧ Dom I P ρ e ∧
      ((e.closed = true ∧ ∃ n : ℤ, val I P ρ e = n ∧ (n < 0 → val I P ρ a ≠ 0)) ∨
        P.powDefined (val I P ρ a) (val I P ρ e))
  | e => DefinedF I P ρ e

theorem Laws.read (L : Laws I P) (ρ : String → 𝕜) (e : Expr) :
    evalF I P ρ e = val I P ρ e ∧ (DefinedF I P ρ e ↔ Dom I P ρ e) := by
  induction e with
  | const c => cases c; simp only [evalF, val, DefinedF, Dom, and_self]
  | app1 o a ih => cases o <;> simp only [evalF, val, DefinedF, Dom, ih, and_self]
  | app2 o a b iha ihb => cases o <;> simp only [evalF, val, DefinedF, Dom, iha, ihb, and_self]
  | pow a e iha ihe =>
    cases e with
    | int z =>
      simp only [evalF, val, DefinedF, Dom, iha.1, iha.2, L.pow.pow_int, Expr.closed, true_and]
      refine and_congr_right fun _ => ⟨?_, fun h => Or.inl ⟨z, I.toInt?_cast z, h⟩⟩
      rintro (⟨n, hn, h⟩ | h) hz
      · rw [I.toInt?_cast z] at hn
        exact h (Option.some_injective _ hn ▸ hz)
      · exact L.pow.ne_zero _ _ h
    | _ =>
      constructor
      · change P.pow (evalF I P ρ a) (evalF I P ρ _) = P.pow (val I P ρ a) (val I P ρ _)
        rw [iha.1, ihe.1]
      · change DefinedF I P ρ a ∧ DefinedF I P ρ _ ∧ _ ↔ Dom I P ρ a ∧ Dom I P ρ _ ∧ _
        rw [iha.1, iha.2, ihe.1, ihe.2]
        simp only [I.toInt?_eq]
  | _ => simp only [evalF, val, DefinedF, Dom, and_self]

/-- The meaning of a condition, read with `val` and `Dom`. -/
def CondVal (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) : Cond → Prop
  | .ne a b => Dom I P ρ a ∧ Dom I P ρ b ∧ val I P ρ a ≠ val I P ρ b
  | .gt a b => Dom I P ρ a ∧ Dom I P ρ b ∧ I.lt (val I P ρ b) (val I P ρ a)
  | .eq a b => Dom I P ρ a ∧ Dom I P ρ b ∧ val I P ρ a = val I P ρ b
  | .int a => Dom I P ρ a ∧ ∃ n : ℤ, val I P ρ a = n
  | .ge a b => Dom I P ρ a ∧ Dom I P ρ b ∧
      (I.lt (val I P ρ b) (val I P ρ a) ∨ val I P ρ a = val I P ρ b)
  | .or c d => CondVal I P ρ c ∨ CondVal I P ρ d
  | .nint a => Dom I P ρ a ∧ ¬ ∃ n : ℤ, val I P ρ a = n
  | c => CondF I P ρ c

theorem Laws.cond (L : Laws I P) (ρ : String → 𝕜) (c : Cond) : CondF I P ρ c ↔ CondVal I P ρ c := by
  induction c with
  | or c d ihc ihd => simp only [CondF, CondVal, ihc, ihd]
  | _ => simp only [CondF, CondVal, (L.read ρ _).1, (L.read ρ _).2, I.toInt?_eq]

/-- All conditions hold. -/
def Conds (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) : List Cond → Prop
  | [] => True
  | c :: cs => CondVal I P ρ c ∧ Conds I P ρ cs

/-- All new integrands are defined. -/
def Doms (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) : List (String × Expr) → Prop
  | [] => True
  | i :: is => Dom I P ρ i.2 ∧ Doms I P ρ is

/-- The assignment `ρ`, with each integral read as the value of its integrand. -/
def withHoles (I : Interp 𝕜) (P : PowerExt I) (ρ env : String → 𝕜) :
    List (String × Expr) → String → 𝕜
  | [], n => env n
  | i :: is, n => if n = i.1 then val I P ρ i.2 else withHoles I P ρ env is n

/-- **Linear combinations of integrals**, read with `val` and `Dom`. -/
theorem Laws.linear (L : Laws I P) {cs : List Cond} {F G : Expr} {ints : List (String × Expr)}
    (hG : linearIn "x" (ints.map (·.1)) G = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
        Doms I P (Function.update env "x" x) ints ∧
          Dom I P (withHoles I P (Function.update env "x" x) env ints) G ∧
            val I P (withHoles I P (Function.update env "x" x) env ints) G =
              val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F G ints := by
  refine antiderivRecHoldsF_of_linear hG fun env hc x hF => ?_
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih => exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hd : ∀ is : List (String × Expr), Doms I P (Function.update env "x" x) is →
      ∀ i ∈ is, DefinedF I P (Function.update env "x" x) i.2 := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro h j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact (L.read _ _).2.2 h.1
      · exact ih h.2 j hj
  have hw : ∀ (is : List (String × Expr)) (w : String → 𝕜),
      (∀ i ∈ is, w i.1 = evalF I P (Function.update env "x" x) i.2) →
        holeEnv env (is.map (·.1)) w = withHoles I P (Function.update env "x" x) env is := by
    intro is w
    induction is with
    | nil => intro _; funext n; simp [holeEnv, withHoles]
    | cons i is ih =>
      intro h
      funext n
      have h1 := congrFun (ih fun j hj => h j (by simp [hj])) n
      simp only [withHoles, ← h1, holeEnv, List.map_cons, List.mem_cons]
      by_cases hn : n = i.1
      · simp [hn, h i (by simp), (L.read _ _).1]
      · simp only [hn, false_or, ite_false]
  obtain ⟨h1, h2, h3⟩ := h env (hc' cs hc) x ((L.read _ _).2.1 hF)
  refine ⟨hd ints h1, fun w hw' => ?_⟩
  rw [hw ints w hw', (L.read _ _).1, (L.read _ _).1, (L.read _ _).2]
  exact ⟨h2, h3⟩

/-! ### Powers whose exponents differ by an integer

Such powers are defined together, and their quotient is an integer power. -/

/-- An integer power whose exponent is an integer combination of `n` and `1`. -/
theorem zpow_shift {f r : 𝕜} {e n : ℤ} (hf : f ≠ 0) (i k : ℤ) (he : e = i * n + k)
    (hr : (f ^ n) ^ i * f ^ k = r) : f ^ e = r := by
  rw [he, zpow_add₀ hf, mul_comm i, zpow_mul, hr]

/-- An integer power whose exponent is an integer combination of `m`, `n`, and `1`. -/
theorem zpow_shift₂ {f r : 𝕜} {e m n : ℤ} (hf : f ≠ 0) (i j k : ℤ) (he : e = i * m + j * n + k)
    (hr : (f ^ m) ^ i * (f ^ n) ^ j * f ^ k = r) : f ^ e = r := by
  rw [he, zpow_add₀ hf, zpow_add₀ hf, mul_comm i, mul_comm j, zpow_mul, zpow_mul, hr]

namespace Laws

variable {u p n : 𝕜}

/-- A power `v ^ e`, written with a power `u ^ p` that is known to be defined. -/
theorem shift (L : Laws I P) {u v p e r : 𝕜} (i k : ℤ) (h : P.powDefined u p) (hv : v = u)
    (he : e = i * p + k) (hr : P.pow u p ^ i * u ^ k = r) :
    P.powDefined v e ∧ P.pow v e = r := by
  obtain ⟨h1, h2⟩ := L.alg.combo L.pow i 0 k e h h (by rw [he]; push_cast; ring)
  subst hv hr
  exact ⟨h1, by rw [h2, zpow_zero, mul_one]⟩

/-- A power `v ^ e`, written with two powers of `u` that are known to be defined. -/
theorem shift₂ (L : Laws I P) {u v p q e r : 𝕜} (i j k : ℤ) (h : P.powDefined u p)
    (h' : P.powDefined u q) (hv : v = u) (he : e = i * p + j * q + k)
    (hr : P.pow u p ^ i * P.pow u q ^ j * u ^ k = r) :
    P.powDefined v e ∧ P.pow v e = r := by
  obtain ⟨h1, h2⟩ := L.alg.combo L.pow i j k e h h' (by rw [he]; ring)
  subst hv hr
  exact ⟨h1, h2⟩

/-- A power with an integer exponent, of a base that is not zero. -/
theorem int_pow (L : Laws I P) {v e r : 𝕜} (k : ℤ) (hv : v ≠ 0) (he : e = k) (hr : v ^ k = r) :
    P.powDefined v e ∧ P.pow v e = r := by
  subst he hr
  exact ⟨L.pow.int_defined v k hv, L.pow.pow_int v k⟩

/-- The part of a definedness statement about a numeral exponent `a / b` that is no integer. -/
theorem not_int [CharZero 𝕜] {e : 𝕜} {Q : ℤ → Prop} (a b : ℤ) (h : ¬ b ∣ a) (he : e * b = a) :
    ¬ ∃ n : ℤ, e = n ∧ Q n := by
  rintro ⟨n, rfl, -⟩
  exact h ⟨n, by rw [mul_comm]; exact_mod_cast he.symm⟩

/-- A square root vanishes only at zero. -/
theorem root_ne (L : Laws I P) {u : 𝕜} (h : I.rootDefined u 2) (hu : u ≠ 0) : I.root u 2 ≠ 0 :=
  fun h0 => hu (by rw [← L.root_sq u h, h0]; ring)

theorem of_root_ne (L : Laws I P) {u : 𝕜} (h : I.rootDefined u 2) (hu : I.root u 2 ≠ 0) : u ≠ 0 :=
  fun h0 => pow_ne_zero 2 hu ((L.root_sq u h).trans h0)

/-- A power with a half-integer exponent, written with the square root of its base. -/
theorem half_pow (L : Laws I P) {v e r : 𝕜} (k : ℤ) (h : P.powDefined v e) (he : e = 2⁻¹ + k)
    (hr : I.root v 2 * v ^ k = r) :
    P.powDefined v e ∧ P.pow v e = r := by
  subst he hr
  have hv := L.pow.ne_zero _ _ h
  exact ⟨h, by rw [L.pow.pow_add_int _ _ _ hv, L.pow_half v hv]⟩

section Defined

theorem dom_add (L : Laws I P) (k : ℤ) : P.powDefined u (p + k) ↔ P.powDefined u p :=
  ⟨fun h => L.pow.defined_of_eq (-k) h (by push_cast; ring), L.pow.shift_defined u p k⟩

theorem dom_sub (L : Laws I P) (k : ℤ) : P.powDefined u (p + -k) ↔ P.powDefined u p := by
  simpa using L.dom_add (u := u) (p := p) (-k)

theorem dom_add_two_mul (L : Laws I P) (k : ℤ) : P.powDefined u (p + 2 * k) ↔ P.powDefined u p := by
  simpa using L.dom_add (u := u) (p := p) (2 * k)

theorem dom_sub_two_mul (L : Laws I P) (k : ℤ) :
    P.powDefined u (p + -(2 * k)) ↔ P.powDefined u p := by
  simpa using L.dom_add (u := u) (p := p) (-(2 * k))

theorem dom_add_one (L : Laws I P) : P.powDefined u (p + 1) ↔ P.powDefined u p := by
  simpa using L.dom_add (u := u) (p := p) 1

theorem dom_sub_one (L : Laws I P) : P.powDefined u (p + -1) ↔ P.powDefined u p := by
  simpa using L.dom_add (u := u) (p := p) (-1)

theorem dom_add_ofNat (L : Laws I P) (k : ℕ) [k.AtLeastTwo] :
    P.powDefined u (p + no_index (OfNat.ofNat k)) ↔ P.powDefined u p := by
  simpa using L.dom_add (u := u) (p := p) (OfNat.ofNat k)

theorem dom_sub_ofNat (L : Laws I P) (k : ℕ) [k.AtLeastTwo] :
    P.powDefined u (p + -no_index (OfNat.ofNat k)) ↔ P.powDefined u p := by
  simpa using L.dom_add (u := u) (p := p) (-OfNat.ofNat k)

theorem dom_int (L : Laws I P) (k : ℤ) : P.powDefined u (k : 𝕜) ↔ u ≠ 0 :=
  ⟨L.pow.ne_zero u _, L.pow.int_defined u k⟩

theorem dom_neg_int (L : Laws I P) (k : ℤ) : P.powDefined u (-(k : 𝕜)) ↔ u ≠ 0 := by
  simpa using L.dom_int (u := u) (-k)

theorem dom_two_mul_int (L : Laws I P) (k : ℤ) : P.powDefined u (2 * (k : 𝕜)) ↔ u ≠ 0 := by
  simpa using L.dom_int (u := u) (2 * k)

theorem dom_two_mul (L : Laws I P) (h : P.powDefined u n) : P.powDefined u (2 * n) := by
  have := (L.alg.mul_int u n 2 h).1
  rwa [Int.cast_ofNat, mul_comm] at this

theorem dom_neg (L : Laws I P) (h : P.powDefined u n) : P.powDefined u (-n) := by
  simpa using (L.alg.mul_int u n (-1) h).1

end Defined

section Value

theorem pow_add (L : Laws I P) (hu : u ≠ 0) (k : ℤ) : P.pow u (p + k) = P.pow u p * u ^ k :=
  L.pow.pow_add_int u p k hu

theorem pow_sub (L : Laws I P) (hu : u ≠ 0) (k : ℤ) :
    P.pow u (p + -k) = P.pow u p * (u ^ k)⁻¹ := by
  simpa using L.pow_add (p := p) hu (-k)

theorem pow_add_two_mul (L : Laws I P) (hu : u ≠ 0) (k : ℤ) :
    P.pow u (p + 2 * k) = P.pow u p * (u ^ k) ^ 2 := by
  have := L.pow_add (p := p) hu (k * 2)
  rwa [zpow_mul, zpow_ofNat, Int.cast_mul, Int.cast_ofNat, mul_comm (k : 𝕜)] at this

theorem pow_sub_two_mul (L : Laws I P) (hu : u ≠ 0) (k : ℤ) :
    P.pow u (p + -(2 * k)) = P.pow u p * ((u ^ k) ^ 2)⁻¹ := by
  have := L.pow_add_two_mul (p := p) hu (-k)
  simpa using this

theorem pow_add_one (L : Laws I P) (hu : u ≠ 0) : P.pow u (p + 1) = P.pow u p * u := by
  simpa using L.pow_add (p := p) hu 1

theorem pow_sub_one (L : Laws I P) (hu : u ≠ 0) : P.pow u (p + -1) = P.pow u p * u⁻¹ := by
  simpa using L.pow_add (p := p) hu (-1)

theorem pow_add_ofNat (L : Laws I P) (hu : u ≠ 0) (k : ℕ) [k.AtLeastTwo] :
    P.pow u (p + no_index (OfNat.ofNat k)) = P.pow u p * u ^ (OfNat.ofNat k : ℕ) := by
  simpa using L.pow_add (p := p) hu (OfNat.ofNat k)

theorem pow_sub_ofNat (L : Laws I P) (hu : u ≠ 0) (k : ℕ) [k.AtLeastTwo] :
    P.pow u (p + -no_index (OfNat.ofNat k)) = P.pow u p * (u ^ (OfNat.ofNat k : ℕ))⁻¹ := by
  simpa using L.pow_add (p := p) hu (-OfNat.ofNat k)

theorem pow_int (L : Laws I P) (k : ℤ) : P.pow u (k : 𝕜) = u ^ k := L.pow.pow_int u k

theorem pow_neg_int (L : Laws I P) (k : ℤ) : P.pow u (-(k : 𝕜)) = (u ^ k)⁻¹ := by
  simpa using L.pow_int (u := u) (-k)

theorem pow_two_mul_int (L : Laws I P) (k : ℤ) : P.pow u (2 * (k : 𝕜)) = (u ^ k) ^ 2 := by
  have := L.pow_int (u := u) (k * 2)
  rwa [zpow_mul, zpow_ofNat, Int.cast_mul, Int.cast_ofNat, mul_comm (k : 𝕜)] at this

theorem pow_two_mul (L : Laws I P) (h : P.powDefined u n) : P.pow u (2 * n) = P.pow u n ^ 2 := by
  have := (L.alg.mul_int u n 2 h).2
  rwa [Int.cast_ofNat, mul_comm, zpow_ofNat] at this

theorem pow_neg (L : Laws I P) (h : P.powDefined u n) : P.pow u (-n) = (P.pow u n)⁻¹ := by
  simpa using (L.alg.mul_int u n (-1) h).2

theorem pow_ne (L : Laws I P) (h : P.powDefined u n) : P.pow u n ≠ 0 := L.alg.ne_zero u n h

end Value

end Laws

end OSR.Toolkit
