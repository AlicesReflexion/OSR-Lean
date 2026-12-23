module

public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# A factor with derivative zero in front of an integral

Many of Rubi's results are `C(x) ∫ H(x) dx`, where `C` contains the variable but is locally
constant, for instance `C = (a sin x) ^ m (b csc x) ^ m`.  Such a rule holds if, wherever the
integrand is defined, `C` is defined and differentiable with derivative zero and `C H` is the
integrand (`Laws.reduction_factor`).
-/

namespace OSR.Toolkit.Laws

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The rule whose result is the factor in front of the integral of the result of `r`. -/
def factorRule (r : CRule) : CRule :=
  { r with result := match r.result with | .app2 .mul c _ => c | e => e, integrals := [] }

/-- **A locally constant factor.**  Wherever the integrand is defined, the derivative `C'` of the
factor `C` must be zero and `C H` must be the integrand.  Both are one equation: `C' ψ + C H = F`
for all `ψ`. -/
theorem reduction_factor [CharZero 𝕜] (L : Laws I P) {cs : List Cond} {F C H : Expr} {n : String}
    (C' : Expr) (hC : derivE "x" [] C = some C')
    (hn : n ≠ "x" ∧ holeFree [n] C = true ∧ constExps "x" C = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) →
        Doms I P (Function.update env "x" x) [(n, H)] ∧
          (Dom I P (Function.update env "x" x) C ∧
            Smooth I P "x" (Function.update env "x" x) C) ∧
          ∀ ψ : 𝕜, val I P (Function.update env "x" x) C' * ψ +
            val I P (Function.update env "x" x) C * val I P (Function.update env "x" x) H =
              val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  intro env hc t hF
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hN : ∀ᶠ v in 𝓝 t, ∀ᶠ w in 𝓝 v, Dom I P (Function.update env "x" w) F :=
    (hF.mono fun v hv => (L.read _ _).2.1 hv).eventually_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact (hF.and hN).mono fun v hv =>
      (L.read _ _).2.2 (h env (hc' cs hc) v ((L.read _ _).2.1 hv.1) hv.2).1.1
  obtain ⟨-, ⟨h2, h3⟩, h4⟩ :=
    h env (hc' cs hc) t ((L.read _ _).2.1 hF.self_of_nhds) hN.self_of_nhds
  obtain ⟨d1, d2⟩ := L.derivE_spec (holes := []) (ρ := Function.update env "x" t) env Φ t (by simp)
    (fun m hm _ => Function.update_of_ne hm _ _) (by simp) C C' hC h2 h3
    (ExpSmooth.of_const _ hn.2.2)
  have e : ∀ v, val I P (recEnv env [n] Φ "x" v) C = val I P (recEnv env [] Φ "x" v) C ∧
      (Dom I P (recEnv env [n] Φ "x" v) C ↔ Dom I P (recEnv env [] Φ "x" v) C) := fun v => by
    refine L.val_congr C fun m hm => ?_
    have hm' := List.all_eq_true.1 hn.2.1 m hm
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm'
    by_cases hx : m = "x"
    · subst hx
      simp [recEnv]
    · simp only [recEnv, Function.update_of_ne hx, hm', List.not_mem_nil, ite_false]
  have hv : ∀ v, recEnv env [n] Φ "x" v n = Φ n v := fun v => by
    simp [recEnv, Function.update_of_ne hn.1]
  refine ⟨d2.mono fun v hv => (L.read _ _).2.2 ⟨(e v).2.2 hv, trivial⟩, ?_⟩
  have hd := d1.mul (hΦ (n, H) (by simp))
  have hf : (fun v => evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n))) =
      fun v => val I P (recEnv env [] Φ "x" v) C * Φ n v := funext fun v => by
    rw [(L.read _ _).1, ← (e v).1, ← hv v]
    rfl
  have h0 : val I P (recEnv env [] Φ "x" t) C = val I P (Function.update env "x" t) C := by
    refine (L.val_congr C fun m hm => ?_).1
    simp [recEnv]
  show HasDerivAt (fun v => evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n))) _ t
  rw [hf]
  refine hd.congr_deriv ?_
  rw [h0, (L.read _ _).1, (L.read _ _).1]
  exact h4 _

end OSR.Toolkit.Laws
