module

public import OSR.Toolkit.LogarithmicDerivative
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# The logarithmic derivative of a product of powers, as an expression

`slopeE C` is the logarithmic derivative of `C`: a sum over the factors, in which a power `u ^ p`
counts `p u' / u`.  If it is zero, `C` is locally constant, and `C ∫ H` is an antiderivative of
`C H` (`Laws.slope_rule`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The logarithmic derivative of a factor that is not a product or a power. -/
def slopeLeaf (e : Expr) : Option Expr :=
  if constIn "x" [] e then some (.int 0)
  else (derivE "x" [] e).map fun d => mkMul d (.pow e (.int (-1)))

/-- The logarithmic derivative of `e` with respect to `x`. -/
def slopeE : Expr → Option Expr
  | .app2 .mul a b => (slopeE a).bind fun a' => (slopeE b).map fun b' => mkAdd a' b'
  | .app2 .root a b => if b = .int 2 then
      (slopeE a).map fun a' => mkMul (.pow (.int 2) (.int (-1))) a'
      else slopeLeaf (.app2 .root a b)
  | .pow a e => if constIn "x" [] e then (slopeE a).map fun a' => mkMul e a'
      else slopeLeaf (.pow a e)
  | e => slopeLeaf e

section
theorem recEnv_nil {𝕜 : Type} (ρ : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    recEnv ρ [] Φ "x" v = Function.update ρ "x" v := by simp [recEnv]

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

variable (I P) in
/-- What a factor that is not a product or a power needs to have a logarithmic derivative. -/
def LeafOk (ρ : String → 𝕜) (e : Expr) : Prop :=
  Dom I P ρ e ∧ val I P ρ e ≠ 0 ∧
    if constIn "x" [] e then True else Smooth I P "x" ρ e ∧ ExpSmooth I P "x" ρ e

variable (I P) in
/-- What `e` needs to have the logarithmic derivative `slopeE e`: every base has a value that is
not zero, and every power has a value. -/
def SlopeOk (ρ : String → 𝕜) : Expr → Prop
  | .app2 .mul a b => SlopeOk ρ a ∧ SlopeOk ρ b
  | .app2 .root a b => if b = .int 2 then SlopeOk ρ a ∧ I.rootDefined (val I P ρ a) 2
      else LeafOk I P ρ (.app2 .root a b)
  | .pow a e => if constIn "x" [] e then SlopeOk ρ a ∧ match e with
        | .int _ => True
        | _ => Dom I P ρ e ∧ P.powDefined (val I P ρ a) (val I P ρ e)
      else LeafOk I P ρ (.pow a e)
  | e => LeafOk I P ρ e

theorem slopeLeaf_spec (L : Laws I P) [CharZero 𝕜] {ρ : String → 𝕜} {e l : Expr}
    (h : slopeLeaf e = some l) (hk : LeafOk I P ρ e) :
    Dom I P ρ e ∧ HasLogDerivAt (fun v => val I P (Function.update ρ "x" v) e) (val I P ρ l)
      (ρ "x") := by
  obtain ⟨hd, h0, hk⟩ := hk
  have e0 : val I P (Function.update ρ "x" (ρ "x")) e = val I P ρ e := by
    rw [Function.update_eq_self]
  refine ⟨hd, ?_⟩
  unfold slopeLeaf at h
  split_ifs at h hk with hc
  · obtain rfl := Option.some_injective _ h
    refine ⟨by rwa [e0], ?_⟩
    have : (fun v => val I P (Function.update ρ "x" v) e) = fun _ => val I P ρ e := by
      funext v
      refine (L.val_congr e fun n hn => ?_).1
      have := List.all_eq_true.1 hc n hn
      exact Function.update_of_ne (by simpa using this) _ _
    rw [this]
    simpa [val] using hasDerivAt_const (ρ "x") (val I P ρ e)
  · obtain ⟨d, hd', rfl⟩ := Option.map_eq_some_iff.1 h
    have := (L.derivE_spec (holes := []) ρ (fun _ => id) (ρ "x") rfl (fun _ _ _ => rfl) (by simp)
      e d hd' hd hk.1 hk.2).1
    simp only [recEnv_nil] at this
    have := HasLogDerivAt.of_hasDerivAt (by rwa [e0]) this
    rw [e0] at this
    simpa [val_mkMul, val, zpow_neg_one] using this

/-- `slopeE` is the logarithmic derivative. -/
theorem slopeE_spec (L : Laws I P) [CharZero 𝕜] {ρ : String → 𝕜} :
    ∀ e l : Expr, slopeE e = some l → SlopeOk I P ρ e → Dom I P ρ e ∧
      HasLogDerivAt (fun v => val I P (Function.update ρ "x" v) e) (val I P ρ l) (ρ "x") := by
  have at_x : ∀ e, val I P (Function.update ρ "x" (ρ "x")) e = val I P ρ e := fun e => by
    rw [Function.update_eq_self]
  have const : ∀ e, constIn "x" [] e = true → ∀ v,
      val I P (Function.update ρ "x" v) e = val I P ρ e := fun e hc v =>
    (L.val_congr e fun n hn => Function.update_of_ne
      (by simpa using List.all_eq_true.1 hc n hn) _ _).1
  intro e
  induction e with
  | app2 o a b iha ihb =>
    intro l h hk
    by_cases ho : o = .mul
    · subst ho
      simp only [slopeE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      obtain ⟨h1, h2⟩ := iha a' ha hk.1
      obtain ⟨h3, h4⟩ := ihb b' hb hk.2
      refine ⟨⟨h1, h3⟩, ?_⟩
      rw [val_mkAdd]
      exact h2.mul h4
    by_cases hr : o = .root ∧ b = .int 2
    · obtain ⟨rfl, rfl⟩ := hr
      simp only [slopeE, ite_true, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      simp only [SlopeOk, ite_true] at hk
      obtain ⟨h1, h2⟩ := iha a' ha hk.1
      refine ⟨⟨h1, trivial, by simpa [val] using hk.2⟩, ?_⟩
      have := h2.root L (by rw [at_x]; exact hk.2)
      simpa [val_mkMul, val, zpow_neg_one] using this
    · have h' : slopeLeaf (.app2 o a b) = some l := by
        rw [← h]; cases o <;> simp_all [slopeE]
      have hk' : LeafOk I P ρ (.app2 o a b) := by
        cases o <;> simp_all [SlopeOk]
      exact slopeLeaf_spec L h' hk'
  | pow a e iha _ =>
    intro l h hk
    unfold slopeE at h
    unfold SlopeOk at hk
    split_ifs at h hk with hc
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := iha a' ha hk.1
      have h0 : val I P ρ a ≠ 0 := by have := h2.ne_zero; rwa [at_x] at this
      rw [val_mkMul]
      by_cases hz : ∃ z, e = .int z
      · obtain ⟨z, rfl⟩ := hz
        refine ⟨⟨h1, fun _ => h0⟩, ?_⟩
        have := h2.pow (p := (z : 𝕜)) L.pow (by rw [at_x]; exact L.pow.int_defined _ z h0)
          (by rw [at_x, L.pow.pow_int]; exact zpow_ne_zero z h0)
        simp only [L.pow.pow_int] at this
        exact this
      · have hv : ∀ ρ' : String → 𝕜, val I P ρ' (.pow a e) = P.pow (val I P ρ' a) (val I P ρ' e) := by
          intro ρ'; cases e <;> first | rfl | exact absurd ⟨_, rfl⟩ hz
        have hk2 : Dom I P ρ e ∧ P.powDefined (val I P ρ a) (val I P ρ e) := by
          revert hk; cases e <;> first | exact fun h => h.2 | exact absurd ⟨_, rfl⟩ hz
        refine ⟨?_, ?_⟩
        · cases e <;> first | exact ⟨h1, hk2.1, Or.inr hk2.2⟩ | exact absurd ⟨_, rfl⟩ hz
        · simp only [hv, const e hc]
          exact h2.pow L.pow (by rw [at_x]; exact hk2.2)
            (by rw [at_x]; exact L.alg.ne_zero _ _ hk2.2)
    · exact slopeLeaf_spec L h hk
  | _ => intro l h hk; exact slopeLeaf_spec L h hk

end

/-- **A locally constant factor.**  Where the integrand is defined, `H` and the powers in `C` are
defined, the logarithmic derivative `l` of `C` is zero, and `C H` is the integrand. -/
theorem Laws.slope_rule {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {cs : List Cond} {F C H : Expr} {n : String} (l : Expr) (hl : slopeE C = some l)
    (hn : (decide (n ≠ "x") && holeFree [n] C) = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) →
        Dom I P (Function.update env "x" x) H ∧ SlopeOk I P (Function.update env "x" x) C ∧
          val I P (Function.update env "x" x) l = 0 ∧
          val I P (Function.update env "x" x) C * val I P (Function.update env "x" x) H =
            val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  refine L.reduction_deriv hn fun env hc x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h env hc x hx
  obtain ⟨h5, h6⟩ := slopeE_spec L C l hl h2
  refine ⟨⟨h1, trivial⟩, h5, ?_, h4⟩
  have := h6.deriv
  rw [h3, zero_mul] at this
  simpa only [Function.update_idem, Function.update_self] using this

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A power with the exponent `p - j` for an integer `j`. -/
theorem Laws.pow_sub_int (L : Laws I P) {u p : 𝕜} (h : u ≠ 0) (j : ℤ) :
    P.pow u (p + -1 * j) = P.pow u p * (u ^ j)⁻¹ := by
  rw [show p + -1 * (j : 𝕜) = p + ((-j : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_add_int _ _ _ h,
    zpow_neg]

/-- A power with the exponent `2 (p - j)` for an integer `j`. -/
theorem Laws.pow_two_sub_int (L : Laws I P) {u p : 𝕜} (h : u ≠ 0) (j : ℤ) :
    P.pow u (2 * (p + -1 * j)) = P.pow u (2 * p) * ((u ^ j) ^ 2)⁻¹ := by
  rw [show 2 * (p + -1 * (j : 𝕜)) = 2 * p + ((-(j * 2) : ℤ) : 𝕜) by push_cast; ring,
    L.pow.pow_add_int _ _ _ h, zpow_neg, zpow_mul]
  norm_cast

theorem Laws.defined_sub_int (L : Laws I P) {u p : 𝕜} (j : ℤ) :
    P.powDefined u (p + -1 * j) ↔ P.powDefined u p := by
  have := L.dom_sub (u := u) (p := p) j
  rwa [neg_eq_neg_one_mul] at this

theorem Laws.defined_two_sub_int (L : Laws I P) {u p : 𝕜} (j : ℤ) :
    P.powDefined u (2 * (p + -1 * j)) ↔ P.powDefined u (2 * p) := by
  rw [show 2 * (p + -1 * (j : 𝕜)) = 2 * p + -1 * ((2 * j : ℤ) : 𝕜) by push_cast; ring]
  exact L.defined_sub_int _

end

/-- The values in the obligations of `Laws.slope_rule`, for the rule `r`. -/
macro "slope_values" "[" r:ident "]" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := {decide := true}) only [$r:ident, Conds, CondVal, SlopeOk, LeafOk, constIn,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, Smooth, ExpSmooth, constExps,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, Dom, val, Expr.closed,
    Expr.args, evalF, evalArgsF, DefinedF, DefinedArgsF, val_mkAdd, val_mkMul, val_mkPow,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] $(l)?)

end OSR.Toolkit
