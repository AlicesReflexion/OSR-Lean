module

public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.TwoLocalFactors
public import OSR.Toolkit.LinearCombinationNear

/-! # Substitutions with a computed derivative

RUBI's rules `∫ F dx = C (∫ H dy)[y = g(x)]`, where `g` and `H` are made of powers and roots. The derivative
of `g` is computed (`derivative% (inner r)`), and `H` has values near `g(t)` because it can be derived there
(`derivative% (transformed r)`).

* `Laws.subst_derived_near`: `C` is a number near each point.
* `Laws.subst_derived`: `C` does not contain the variable. -/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The rule whose result is the substitution `g` of `r`, for `derivative%`. -/
def inner (r : CRule) : CRule :=
  { r with result := (r.substs.headD ("", .int 0)).2, integrals := [] }

/-- The rule whose result is the new integrand `H` of `r`, for `derivative%`. -/
def transformed (r : CRule) : CRule :=
  { r with result := (r.integrals.headD ("", .int 0)).2, integrals := [] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- An expression that can be derived at `t`: its derivative, and its values near `t`. -/
theorem Laws.derived [CharZero 𝕜] (L : Laws I P) {G : Expr} (G' : Expr) (hG : derivE "x" [] G = some G')
    (hx : constExps "x" G = true) (env : String → 𝕜) (t : 𝕜) (h : Dom I P (Function.update env "x" t) G)
    (hs : Smooth I P "x" (Function.update env "x" t) G) :
    HasDerivAt (fun v => val I P (Function.update env "x" v) G) (val I P (Function.update env "x" t) G') t ∧
      ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) G := by
  have := L.derivE_spec (ρ := Function.update env "x" t) (holes := []) env (fun _ => id) t (by simp)
    (fun n hn _ => by simp [Function.update_of_ne hn]) (by simp) G G' hG h hs (.of_const _ hx)
  simpa [recEnv] using this

/-- **A substitution with a factor that is constant near each point.** -/
theorem Laws.subst_derived_near [CharZero 𝕜] (L : Laws I P) {n : String} {cs : List Cond} {F C H g : Expr}
    (g' H' : Expr) (hg : derivE "x" [] g = some g') (hH : derivE "x" [] H = some H')
    (hx : constExps "x" g = true ∧ constExps "x" H = true ∧ n ≠ "x" ∧ holeFree [n] C = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜, Dom I P (Function.update env "x" t) F →
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F) →
      (Dom I P (Function.update env "x" t) g ∧ Smooth I P "x" (Function.update env "x" t) g) ∧
      (Dom I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H ∧
        Smooth I P "x" (Function.update env "x" (val I P (Function.update env "x" t) g)) H) ∧
      ∃ K : 𝕜, (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F →
          Dom I P (Function.update env "x" v) C ∧ val I P (Function.update env "x" v) C = K) ∧
        val I P (Function.update env "x" t) F =
          K * (val I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H *
            val I P (Function.update env "x" t) g')) :
    AntiderivSubstHoldsF I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] [(n, g)] := by
  obtain ⟨cg, cH, hn, hC⟩ := hx
  refine L.subst_near fun env hc t hF => ?_
  obtain ⟨⟨g1, g2⟩, ⟨H1, H2⟩, K, hK, e⟩ := h env hc t hF.self_of_nhds hF
  obtain ⟨d1, d2⟩ := L.derived g' hg cg env t g1 g2
  refine ⟨_, _, K, d1, d2, fun v => rfl, (L.derived H' hH cH env _ H1 H2).2, e, ?_⟩
  filter_upwards [hF, hK] with v h1 h2 Φ
  obtain ⟨k1, k2⟩ := h2 h1
  have r := L.read_holeFree hC env (fun k _ => Φ k (val I P (Function.update env "x" v) g)) v
  refine ⟨⟨r.2.2 k1, trivial⟩, ?_⟩
  change _ * _ = _
  rw [← k2, ← r.1]
  congr 1
  simp [val, evalF, Function.update_of_ne hn]

/-- **A substitution with a constant factor.** -/
theorem Laws.subst_derived [CharZero 𝕜] (L : Laws I P) {n : String} {cs : List Cond} {F C H g : Expr}
    (g' H' : Expr) (hg : derivE "x" [] g = some g') (hH : derivE "x" [] H = some H')
    (hx : constExps "x" g = true ∧ constExps "x" H = true ∧ n ≠ "x" ∧ constIn "x" [n] C = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜, Dom I P (Function.update env "x" t) F →
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F) →
      (Dom I P (Function.update env "x" t) g ∧ Smooth I P "x" (Function.update env "x" t) g) ∧
      (Dom I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H ∧
        Smooth I P "x" (Function.update env "x" (val I P (Function.update env "x" t) g)) H) ∧
      Dom I P (Function.update env "x" t) C ∧
        val I P (Function.update env "x" t) F = val I P (Function.update env "x" t) C *
          (val I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H *
            val I P (Function.update env "x" t) g')) :
    AntiderivSubstHoldsF I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] [(n, g)] := by
  obtain ⟨cg, cH, hn, hC⟩ := hx
  have hf : ∀ m ∈ C.varList, m ≠ "x" ∧ m ∉ [n] := fun m hm => by
    simpa [constIn] using List.all_eq_true.1 hC m hm
  refine L.subst_derived_near g' H' hg hH ⟨cg, cH, hn, List.all_eq_true.2 fun m hm => by
    simpa using (hf m hm).2⟩ fun env hc t hF hN => ?_
  obtain ⟨h1, h2, h3, e⟩ := h env hc t hF hN
  refine ⟨h1, h2, _, .of_forall fun v _ => ?_, e⟩
  have := L.val_congr (ρ := Function.update env "x" v) (ρ' := Function.update env "x" t) C fun m hm => by
    simp [Function.update_of_ne (hf m hm).1]
  exact ⟨this.2.2 h3, this.1⟩

/-- **A substitution without a factor.** -/
theorem Laws.subst_derived_one [CharZero 𝕜] (L : Laws I P) {n : String} {cs : List Cond} {F H g : Expr}
    (g' H' : Expr) (hg : derivE "x" [] g = some g') (hH : derivE "x" [] H = some H')
    (hx : constExps "x" g = true ∧ constExps "x" H = true ∧ n ≠ "x")
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜, Dom I P (Function.update env "x" t) F →
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F) →
      (Dom I P (Function.update env "x" t) g ∧ Smooth I P "x" (Function.update env "x" t) g) ∧
      (Dom I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H ∧
        Smooth I P "x" (Function.update env "x" (val I P (Function.update env "x" t) g)) H) ∧
        val I P (Function.update env "x" t) F =
          val I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H *
            val I P (Function.update env "x" t) g') :
    AntiderivSubstHoldsF I P "x" cs F (.var n) [(n, H)] [(n, g)] := by
  obtain ⟨cg, cH, hn⟩ := hx
  refine L.subst_near fun env hc t hF => ?_
  obtain ⟨⟨g1, g2⟩, ⟨H1, H2⟩, e⟩ := h env hc t hF.self_of_nhds hF
  obtain ⟨d1, d2⟩ := L.derived g' hg cg env t g1 g2
  refine ⟨_, _, 1, d1, d2, fun v => rfl, (L.derived H' hH cH env _ H1 H2).2, by rw [e, one_mul],
    .of_forall fun v Φ => ⟨trivial, ?_⟩⟩
  simp [val, evalF, Function.update_of_ne hn]

/-- A radicand `a + b x ^ (n + 1)` is not 0 where the root has values around `t`, if `a ≠ 0`. -/
theorem NearLaws.radicand_constant [CharZero 𝕜] (O : NearLaws I P) {f : 𝕜 → 𝕜} {a b t : 𝕜} (n : ℕ)
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2) (hf : ∀ y, f y = a + b * y ^ (n + 1)) (ha : a ≠ 0) : f t ≠ 0 := by
  by_cases hb : b = 0
  · rwa [hf, hb, zero_mul, add_zero]
  · exact O.radicand_pow n hd hf ha hb

/-- A radicand `a + b x ^ 2` is not 0 where the root has values around `t ≠ 0`. -/
theorem NearLaws.radicand_square [CharZero 𝕜] (O : NearLaws I P) {f : 𝕜 → 𝕜} {a b t : 𝕜}
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2) (hf : ∀ y, f y = a + b * y ^ 2) (h : a ≠ 0 ∨ b ≠ 0) (ht : t ≠ 0) :
    f t ≠ 0 := by
  by_cases hb : b = 0
  · rw [hf, hb, zero_mul, add_zero]
    exact h.resolve_right (not_not.2 hb)
  · by_cases ha : a = 0
    · rw [hf, ha, zero_add]
      exact mul_ne_zero hb (pow_ne_zero 2 ht)
    · exact O.radicand_pow 1 hd hf ha hb

/-- The conditions, the integrand, and the goal of `Laws.subst_derived`, as statements about numbers. -/
macro "read_derived" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  read_rule $[$loc]?
  try simp only [Smooth, Expr.varList, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    String.reduceEq, or_false, false_or, or_true, true_or, forall_const, true_and, and_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, false_and, IsEmpty.forall_iff, reduceIte, ne_eq, zpow_neg_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, zpow_neg, zpow_ofNat, pow_one] $[$loc]?
  try read_rule $[$loc]?))

/-- An equation between rational expressions whose denominators are known not to be zero. -/
macro "rational" : tactic => `(tactic| first | ring1 | (field_simp <;> ring1))

/-- `rational`, where some factors have names. -/
macro "rational" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first
  | rational
  | (field_simp <;> simp only [$hs,*] <;> ring1)
  | (field_simp <;> simp only [$hs,*] <;> field_simp <;> ring1)
  | (simp only [$hs,*] <;> field_simp <;> ring1))

/-- Every conjunction among the hypotheses, in parts. -/
macro "split_hypotheses" : tactic => `(tactic| try casesm* _ ∧ _)

/-- What `Laws.subst_derived` asks for: the domains are among the hypotheses. In the equation that remains,
the denominators get their factors (`es`) and the radicands become squares (`hs`). -/
macro "substitution_goals" "[" es:Lean.Parser.Tactic.simpLemma,* "]" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => `(tactic| (
  repeat' apply And.intro
  any_goals first | assumption | trivial
  all_goals try simp only [$es,*]
  all_goals try simp only [$hs,*]))

end OSR.Toolkit
