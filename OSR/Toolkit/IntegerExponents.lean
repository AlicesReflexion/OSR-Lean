module

public import OSR.SymDeriv
public import OSR.Toolkit.CosecantReduction
public import OSR.FractionalPower.Semantics
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# From fractional powers to integer exponents

A rule `∫ F = E + K ∫ H` that holds for every exponent (`fractional_powers/1`) also holds where a
power with an integer exponent has its usual value at base 0.  The two readings agree where no base
of a power is 0.  At an isolated zero of a base, both sides of the rule are continuous, so its
derivative there is the limit of the derivatives nearby (`AntiderivRecHoldsF.integer`).

What a rule has to supply: where the integrand has a value, `E`, `K`, and `H` have one, and the
bases of the powers in `F` are not 0 near the point, except perhaps at the point itself.
-/

@[expose] public section

open Filter Topology

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.SymDeriv OSR.Toolkit

/-- Whether every power in the expression has an exponent without variables. -/
def closedPowers : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 _ a => closedPowers a
  | .app2 _ a b => closedPowers a && closedPowers b
  | .pow a e => closedPowers a && closedPowers e && e.closed
  | _ => false

/-- `closedPowers` for the expressions of a condition. -/
def closedPowersCond : Cond → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => closedPowers a && closedPowers b
  | .int a => closedPowers a
  | .or c d => closedPowersCond c && closedPowersCond d
  | _ => false

/-- Sums, products, and powers of sines, cosines, and their quotients, with exponents free of
`x`: such an expression is differentiable where it is defined. -/
def trigShape (x : String) : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 .neg a | .app1 .sin a | .app1 .cos a | .app1 .exp a => trigShape x a
  | .app1 .sec a | .app1 .csc a | .app1 .cot a => trigShape x a
  | .app2 .add a b | .app2 .sub a b | .app2 .mul a b => trigShape x a && trigShape x b
  | .pow a e => trigShape x a && decide (x ∉ e.varList)
  | _ => false

section Field

variable {α : Type} [Field α]

/-- No base of a power is 0, where the exponent has a variable. -/
def BasesNonzero (I : Interp α) (ρ : String → α) : Expr → Prop
  | .app1 _ a => BasesNonzero I ρ a
  | .app2 _ a b => BasesNonzero I ρ a ∧ BasesNonzero I ρ b
  | .pow a e => BasesNonzero I ρ a ∧ BasesNonzero I ρ e ∧ (e.closed = true ∨ eval I ρ a ≠ 0)
  | .var _ | .int _ | .const _ => True
  | _ => False

theorem basesNonzero_of_closed (I : Interp α) (ρ : String → α) (e : Expr)
    (h : closedPowers e = true) : BasesNonzero I ρ e := by
  induction e with
  | app1 o a ih => exact ih h
  | app2 o a b iha ihb =>
    rw [closedPowers, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | pow a e iha ihe =>
    simp only [closedPowers, Bool.and_eq_true] at h
    exact ⟨iha h.1.1, ihe h.1.2, .inl h.2⟩
  | var | int | const => trivial
  | _ => simp [closedPowers] at h

/-- The extension reads an integer power as the integer power, and defines it at a nonzero base. -/
structure IntegerPowers (I : Interp α) (P : PowerExt I) : Prop where
  pow : ∀ (u : α) (k : ℤ), P.pow u k = u ^ k
  defined : ∀ (u : α) (k : ℤ), u ≠ 0 → P.powDefined u k

theorem IntegerPowers.real : IntegerPowers Interp.real PowerExt.real :=
  ⟨PowerExt.real_pow_int, fun _ k h => .inr ⟨h, k, rfl⟩⟩

theorem IntegerPowers.complex : IntegerPowers Interp.complex PowerExt.complex :=
  ⟨PowerExt.complex_pow_int, fun _ k h => .inr ⟨h, k, rfl⟩⟩

variable {I : Interp α} {P : PowerExt I}

theorem IntegerPowers.definedF (hP : IntegerPowers I P) (ρ : String → α) (e : Expr)
    (h : Defined I ρ e) (hb : BasesNonzero I ρ e) : DefinedF I P ρ e := by
  have val : ∀ e, Defined I ρ e → evalF I P ρ e = eval I ρ e := evalF_eq_eval I P hP.pow ρ
  induction e with
  | var | int | const => trivial
  | app1 o a ih =>
    cases o <;> simp only [Defined, DefinedF, BasesNonzero] at * <;>
      first
      | exact ih h hb
      | exact ⟨ih h.1 hb, by rw [val a h.1]; exact h.2⟩
  | app2 o a b iha ihb =>
    cases o <;> simp only [Defined, DefinedF, BasesNonzero] at *
    case div => exact ⟨iha h.1 hb.1, ihb h.2.1 hb.2, by rw [val b h.2.1]; exact h.2.2⟩
    case root =>
      exact ⟨iha h.1 hb.1, ihb h.2.1 hb.2, by rw [val a h.1, val b h.2.1]; exact h.2.2⟩
    all_goals exact ⟨iha h.1 hb.1, ihb h.2 hb.2⟩
  | pow a e iha ihe =>
    obtain ⟨ha, he, n, hn, h0⟩ := h
    obtain ⟨h1, h2, h3⟩ := hb
    refine ⟨iha ha h1, ihe he h2, ?_⟩
    rw [val a ha, val e he]
    rcases h3 with h3 | h3
    · exact .inl ⟨h3, n, hn, h0⟩
    · refine .inr ?_
      rw [(I.toInt?_eq _ _).1 hn]
      exact hP.defined _ _ h3
  | _ => exact hb.elim

theorem IntegerPowers.condF (hP : IntegerPowers I P) (ρ : String → α) (c : Cond)
    (hc : closedPowersCond c = true) (h : c.Holds I ρ) : CondF I P ρ c := by
  have val : ∀ e, Defined I ρ e → evalF I P ρ e = eval I ρ e := evalF_eq_eval I P hP.pow ρ
  have dfd : ∀ e, closedPowers e = true → Defined I ρ e → DefinedF I P ρ e := fun e he h =>
    hP.definedF ρ e h (basesNonzero_of_closed I ρ e he)
  induction c with
  | or c d ihc ihd =>
    rw [closedPowersCond, Bool.and_eq_true] at hc
    exact h.imp (ihc hc.1) (ihd hc.2)
  | int a => exact ⟨dfd a hc h.1, by rw [val a h.1]; exact h.2⟩
  | ne a b | gt a b | eq a b | ge a b =>
    rw [closedPowersCond, Bool.and_eq_true] at hc
    refine ⟨dfd a hc.1 h.1, dfd b hc.2 h.2.1, ?_⟩
    rw [val a h.1, val b h.2.1]
    exact h.2.2
  | _ => simp [closedPowersCond] at hc

/-! ### Integer values of exponents -/

theorem exists_shift_iff [CharZero α] {k j : ℤ} {p : ℤ → Prop} :
    (∃ n : ℤ, (k : α) + j = n ∧ p n) ↔ p (k + j) := by
  simp [← Int.cast_add, Int.cast_inj]

theorem exists_shift_one_iff [CharZero α] {k : ℤ} {p : ℤ → Prop} :
    (∃ n : ℤ, (k : α) + 1 = n ∧ p n) ↔ p (k + 1) := by
  simpa using exists_shift_iff (α := α) (k := k) (j := 1) (p := p)

theorem exists_shift_mul_iff [CharZero α] {k i j : ℤ} {p : ℤ → Prop} :
    (∃ n : ℤ, (k : α) + i * j = n ∧ p n) ↔ p (k + i * j) := by
  simpa using exists_shift_iff (α := α) (k := k) (j := i * j) (p := p)

theorem defined_literal_iff [CharZero α] {k : ℤ} {p : ℤ → Prop} :
    (∃ n, I.toInt? (k : α) = some n ∧ p n) ↔ p k := by
  simp [I.toInt?_cast]

theorem exists_toInt?_iff {v : α} {p : ℤ → Prop} :
    (∃ n, I.toInt? v = some n ∧ p n) ↔ ∃ n : ℤ, v = n ∧ p n := by
  simp only [I.toInt?_eq]

theorem exists_cast_eq_iff [CharZero α] {k : ℤ} {p : ℤ → Prop} :
    (∃ n : ℤ, (k : α) = n ∧ p n) ↔ p k := by
  simp [Int.cast_inj]

theorem exists_zero_iff [CharZero α] {p : ℤ → Prop} :
    (∃ n : ℤ, (0 : α) = n ∧ p n) ↔ p 0 := by
  simpa using exists_cast_eq_iff (α := α) (k := 0) (p := p)

end Field

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A continuous function has a derivative at a point if its derivatives nearby have a limit. -/
def DerivativeExtends (𝕜 : Type) [NontriviallyNormedField 𝕜] : Prop :=
  ∀ (f g : 𝕜 → 𝕜) (t : 𝕜), (∀ᶠ v in 𝓝[≠] t, HasDerivAt f (g v) v) → ContinuousAt f t →
    ContinuousAt g t → HasDerivAt f (g t) t

theorem DerivativeExtends.real : DerivativeExtends ℝ := by
  intro f g t h hf hg
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1 h
  have key : ∀ v ∈ Metric.ball t ε, v ≠ t → HasDerivAt f (g v) v := fun v hv hn => hs ⟨hv, hn⟩
  have hr : HasDerivWithinAt f (g t) (Set.Ici t) t := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioo t (t + ε)) ?_
      hf.continuousWithinAt (Ioo_mem_nhdsGT (by linarith)) ?_
    · intro v hv
      exact (key v (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hv.1], hv.2⟩)
        hv.1.ne').differentiableAt.differentiableWithinAt
    · refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show t < t + ε by linarith)] with v hv
      exact (key v (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hv.1], hv.2⟩) hv.1.ne').deriv.symm
  have hl : HasDerivWithinAt f (g t) (Set.Iic t) t := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Set.Ioo (t - ε) t) ?_
      hf.continuousWithinAt (Ioo_mem_nhdsLT (by linarith)) ?_
    · intro v hv
      exact (key v (by rw [Real.ball_eq_Ioo]; exact ⟨hv.1, by linarith [hv.2]⟩)
        hv.2.ne).differentiableAt.differentiableWithinAt
    · refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show t - ε < t by linarith)] with v hv
      exact (key v (by rw [Real.ball_eq_Ioo]; exact ⟨hv.1, by linarith [hv.2]⟩) hv.2.ne).deriv.symm
  simpa using hl.union hr

theorem DerivativeExtends.complex : DerivativeExtends ℂ := by
  intro f g t h hf hg
  have ha := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (h.mono fun v hv => hv.differentiableAt) hf
  have hd : deriv f t = g t := by
    refine tendsto_nhds_unique ((ha.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (h.mono fun v hv => hv.deriv)) (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ)))
  exact hd ▸ ha.differentiableAt.hasDerivAt

/-- What the passage from fractional powers to integer exponents uses of the domain. -/
structure IntegerReading (I : Interp 𝕜) (P : PowerExt I) where
  derivatives : Calc I
  powers : IntegerPowers I P
  derivativeExtends : DerivativeExtends 𝕜
  sec : ∀ z, I.fnDefined .sec z → derivatives.fnOk .sec z
  csc : ∀ z, I.fnDefined .csc z → derivatives.fnOk .csc z
  cot : ∀ z, I.fnDefined .cot z → derivatives.fnOk .cot z

noncomputable def IntegerReading.real : IntegerReading Interp.real PowerExt.real :=
  ⟨Calc.real, .real, .real, fun _ h => h, fun _ h => h, fun _ h => h⟩

noncomputable def IntegerReading.complex : IntegerReading Interp.complex PowerExt.complex :=
  ⟨Calc.complex, .complex, .complex, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem IntegerReading.ok (R : IntegerReading I P) (x : String) (ρ : String → 𝕜) (e : Expr)
    (hs : trigShape x e = true) (h : Defined I ρ e) : Ok R.derivatives x ρ e := by
  induction e with
  | var | int | const => trivial
  | app1 o a ih =>
    cases o <;> simp only [trigShape, Bool.false_eq_true] at hs
    case sec => exact ⟨ih hs h.1, R.sec _ h.2⟩
    case csc => exact ⟨ih hs h.1, R.csc _ h.2⟩
    case cot => exact ⟨ih hs h.1, R.cot _ h.2⟩
    all_goals exact ih hs h
  | app2 o a b iha ihb =>
    cases o <;> simp only [trigShape, Bool.false_eq_true, Bool.and_eq_true] at hs
    all_goals exact ⟨iha hs.1 h.1, ihb hs.2 h.2⟩
  | pow a e iha ihe =>
    simp only [trigShape, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨h1, -, n, hn, h0⟩ := h
    exact ⟨iha hs.1 h1, hs.2, n, hn, (le_or_gt 0 n).symm.imp h0 id⟩
  | _ => simp [trigShape] at hs

/-- The identity between the integrands of `∫ F = E + K ∫ H`, for integer exponents. -/
theorem AntiderivRecHoldsF.integer_identity (R : IntegerReading I P) {cs : List Cond}
    {F E H K : Expr}
    (h : AntiderivRecHoldsF I P "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)])
    (hF : trigShape "x" F = true) (hE : trigShape "x" E = true) (hH : trigShape "x" H = true)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (env : String → 𝕜) (hc : ∀ c ∈ cs, CondF I P env c) (t : 𝕜)
    (dF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F)
    (dK : Defined I env K) (dE : Defined I (Function.update env "x" t) E)
    (dH : Defined I (Function.update env "x" t) H)
    (hb : ∀ᶠ v in 𝓝[≠] t, BasesNonzero I (Function.update env "x" v) F) :
    eval I (Function.update env "x" t) F = eval I (Function.update env "x" t) (d "x" E) +
      eval I env K * eval I (Function.update env "x" t) H := by
  have val : ∀ ρ e, Defined I ρ e → evalF I P ρ e = eval I ρ e :=
    evalF_eq_eval I P R.powers.pow
  have oE := R.ok "x" _ E hE dE
  have oH := R.ok "x" _ H hH dH
  have oF := R.ok "x" _ F hF dF.self_of_nhds
  have sE := hasStrictDerivAt_eval R.derivatives "x" env t E oE
  have sH := hasStrictDerivAt_eval R.derivatives "x" env t H oH
  have sF := hasStrictDerivAt_eval R.derivatives "x" env t F oF
  have eE := eventually_defined R.derivatives "x" env t E oE dE
  have eH := eventually_defined R.derivatives "x" env t H oH dH
  have hKρ : ∀ v Φ, eval I (recEnv env ["I1"] Φ "x" v) K = eval I env K ∧
      (Defined I (recEnv env ["I1"] Φ "x" v) K ↔ Defined I env K) := fun v Φ =>
    eval_recEnv_const hKx (by simpa using hKI) env Φ v
  have near : ∀ᶠ v in 𝓝[≠] t, HasDerivAt (fun w => eval I (Function.update env "x" w) E)
      (eval I (Function.update env "x" v) F -
        eval I env K * eval I (Function.update env "x" v) H) v := by
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2
      ((dF.filter_mono nhdsWithin_le_nhds).and hb),
      eventually_nhdsNE_eventually_nhds_iff.2 (eE.filter_mono nhdsWithin_le_nhds),
      eH.filter_mono nhdsWithin_le_nhds] with v h1 h2 h3
    obtain ⟨-, h4⟩ := h env hc v (h1.mono fun w hw => R.powers.definedF _ F hw.1 hw.2)
    set q := eval I (Function.update env "x" v) H with hq
    have h5 := (h4 (fun _ w => q * w) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      rw [val _ _ h3]
      simpa using (hasDerivAt_id' v).const_mul q)).2
    rw [val _ _ h1.self_of_nhds.1] at h5
    have h6 : HasDerivAt (fun w => eval I (Function.update env "x" w) E + eval I env K * (q * w))
        (eval I (Function.update env "x" v) F) v := by
      refine h5.congr_of_eventuallyEq (h2.mono fun w hw => ?_)
      have hEw := eval_recEnv_free (I := I) hEI env (fun _ w => q * w) w
      have hKw := hKρ w (fun _ w => q * w)
      have : Defined I (recEnv env ["I1"] (fun _ w => q * w) "x" w)
          (.app2 .add E (.app2 .mul K (.var "I1"))) := ⟨hEw.2.2 hw, hKw.2.2 dK, trivial⟩
      show _ = evalF I P (recEnv env ["I1"] (fun _ w => q * w) "x" w) _
      rw [val _ _ this]
      simp only [eval, hEw.1, hKw.1]
      simp [recEnv]
    refine ((h6.sub (((hasDerivAt_id' v).const_mul q).const_mul (eval I env K))).congr_deriv
      (by simp)).congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp
  have lim := R.derivativeExtends _ (fun v => eval I (Function.update env "x" v) F -
    eval I env K * eval I (Function.update env "x" v) H) t near sE.hasDerivAt.continuousAt
    (sF.hasDerivAt.continuousAt.sub (sH.hasDerivAt.continuousAt.const_mul _))
  linear_combination -(sE.hasDerivAt.unique lim)

/-- A rule `∫ F = E + K ∫ H` that holds under fractional powers holds for integer exponents, if
`E`, `K`, and `H` have a value where `F` has one, and either the bases in `F` have isolated zeros
or the identity between the integrands is known (as for a base that is 0 everywhere). -/
theorem AntiderivRecHoldsF.integer_or (R : IntegerReading I P) {cs new : List Cond} {F E H K : Expr}
    (h : AntiderivRecHoldsF I P "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)])
    (hF : trigShape "x" F = true) (hE : trigShape "x" E = true) (hH : trigShape "x" H = true)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (hcs : ∀ c ∈ cs, closedPowersCond c = true)
    (hobl : ∀ env : String → 𝕜, (∀ c ∈ cs ++ new, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧ Defined I (Function.update env "x" t) E ∧
        Defined I (Function.update env "x" t) H ∧
        ((∀ᶠ v in 𝓝[≠] t, BasesNonzero I (Function.update env "x" v) F) ∨
          eval I (Function.update env "x" t) F = eval I (Function.update env "x" t) (d "x" E) +
            eval I env K * eval I (Function.update env "x" t) H)) :
    AntiderivRecHolds I "x" (cs ++ new) F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] := by
  refine antiderivRec_open R.derivatives F E H K hEI hKx hKI fun env hc t dF => ?_
  obtain ⟨dK, dE, dH, hb⟩ := hobl env hc t dF
  exact ⟨dK, R.ok "x" _ E hE dE, dE, R.ok "x" _ H hH dH, dH,
    hb.elim (h.integer_identity R hF hE hH hEI hKx hKI env
      (fun c hm => R.powers.condF env c (hcs c hm) (hc c (List.mem_append_left _ hm))) t dF dK dE
      dH) id⟩

/-- A rule `∫ F = E + K ∫ H` that holds under fractional powers holds for integer exponents, if
`E`, `K`, and `H` have a value where `F` has one, and the bases in `F` have isolated zeros. -/
theorem AntiderivRecHoldsF.integer (R : IntegerReading I P) {cs new : List Cond} {F E H K : Expr}
    (h : AntiderivRecHoldsF I P "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)])
    (hF : trigShape "x" F = true) (hE : trigShape "x" E = true) (hH : trigShape "x" H = true)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (hcs : ∀ c ∈ cs, closedPowersCond c = true)
    (hobl : ∀ env : String → 𝕜, (∀ c ∈ cs ++ new, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧ Defined I (Function.update env "x" t) E ∧
        Defined I (Function.update env "x" t) H ∧
        ∀ᶠ v in 𝓝[≠] t, BasesNonzero I (Function.update env "x" v) F) :
    AntiderivRecHolds I "x" (cs ++ new) F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] :=
  h.integer_or R hF hE hH hEI hKx hKI hcs fun env hc t dF =>
    have ⟨dK, dE, dH, hb⟩ := hobl env hc t dF
    ⟨dK, dE, dH, .inl hb⟩

/-- The zeros of `csc (e + f x)` are isolated: it has none. -/
theorem FunCalc.csc_isolated (C : FunCalc I) (e : 𝕜) {f : 𝕜} (hf : f ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, I.fn .csc (e + f * v) ≠ 0 :=
  (C.sin_isolated e hf t).mono fun v hv => by
    rw [C.csc_eq]
    exact inv_ne_zero hv

/-- The zeros of `a + b csc (e + f x)` are isolated. -/
theorem FunCalc.csc_sum_isolated (C : FunCalc I) (a e : 𝕜) {b f : 𝕜} (hb : b ≠ 0) (hf : f ≠ 0)
    (t : 𝕜) : ∀ᶠ v in 𝓝[≠] t, a + b * I.fn .csc (e + f * v) ≠ 0 := by
  by_cases ha : a = 0
  · exact (C.csc_isolated e hf t).mono fun v hv => by
      simpa [ha] using ⟨hb, hv⟩
  · filter_upwards [C.sin_isolated e hf t, C.sine_sum_isolated b e ha hf t] with v hs hv
    exact C.csc_sum_of_sine hs hv

theorem FunCalc.csc_sum_isolated_or (C : FunCalc I) (e : 𝕜) {a b f : 𝕜} (h : ¬(a = 0 ∧ b = 0))
    (hf : f ≠ 0) (t : 𝕜) : ∀ᶠ v in 𝓝[≠] t, a + b * I.fn .csc (e + f * v) ≠ 0 := by
  by_cases hb : b = 0
  · exact .of_forall fun v => by simpa [hb] using h
  · exact C.csc_sum_isolated a e hb hf t

theorem FunCalc.sine_sum_isolated_or (C : FunCalc I) (e : 𝕜) {a b f : 𝕜} (h : ¬(a = 0 ∧ b = 0))
    (hf : f ≠ 0) (t : 𝕜) : ∀ᶠ v in 𝓝[≠] t, a + b * I.sin (e + f * v) ≠ 0 := by
  by_cases hb : b = 0
  · exact .of_forall fun v => by simpa [hb] using h
  · exact C.sine_sum_isolated a e hb hf t

/-- Unfold what `AntiderivRecHoldsF.integer` asks of a rule: the conditions `hc`, where the
integrand has a value (`h0`), and the goal, with `∃ n : ℤ, m = n ∧ …` for a power with exponent
`m`. -/
macro "integer_reading" "[" r:Lean.Parser.Tactic.simpLemma,* "]" "at" hc:ident h0:ident : tactic =>
  `(tactic| simp only [$r,*, List.append_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and,
    Cond.Holds, Defined, eval, exists_toInt?_iff, exists_cast_eq_iff, Interp.toInt?_cast,
    Option.some.injEq, exists_eq_left', Function.update_self,
    String.reduceEq, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne, BasesNonzero, Expr.closed,
    Bool.false_eq_true, false_or, Bool.and_true, Bool.true_and, Bool.and_self, true_or, or_true,
    Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, Int.cast_zero, Int.cast_one,
    Int.reduceNegSucc] at $hc:ident $h0:ident ⊢)

/-- Close what `integer_reading` leaves for a rule with sines or cosecants: the constants, the
shifted exponents, and the isolated zeros, for which `hs` lists the facts.  The exponents have to
be casts of integers already. -/
macro "integer_obligations" "[" hs:term,* "]" : tactic =>
  `(tactic| (
    try simp only [mul_one, exists_zero_iff, exists_cast_eq_iff, exists_shift_iff,
      exists_shift_one_iff, exists_shift_mul_iff]
    repeat' apply And.intro
    all_goals first
      | trivial
      | assumption
      | exact FunCalc.cot_of ‹_› _ (FunCalc.csc_ne ‹_› _ ‹_›)
      | (intro
         first | (apply_assumption; omega) | (exfalso; omega))
      | (filter_upwards [$hs,*] with v
         try simp only [mul_eq_zero, one_ne_zero, false_or]
         tauto)
      | (try simp only [mul_eq_zero, not_or]
         tauto)))

end OSR.FractionalPower
