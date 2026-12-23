module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Integration by parts with an integral in the next integrand

Some of Rubi's rules set `u = ∫ A B dx` and return
`∫ U ^ m A B dx = U ^ m u - k m ∫ U ^ (m - 1) u dx` for a linear `U` with derivative `k`.  The
second integrand contains the first integral.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The value and the domain of an expression without integrals. -/
theorem read_holeFree {holes : List String} {e : Expr} (he : holeFree holes e = true)
    (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    evalF I P (recEnv env holes Φ "x" v) e = evalF I P (Function.update env "x" v) e ∧
      (DefinedF I P (recEnv env holes Φ "x" v) e ↔
        DefinedF I P (Function.update env "x" v) e) := by
  have h : ∀ n ∈ e.varList, recEnv env holes Φ "x" v n = Function.update env "x" v n := by
    intro n hn
    have h' := List.all_eq_true.1 he n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [recEnv]
    · simp only [recEnv, Function.update_of_ne hx, h', ite_false]
  exact ⟨evalF_congr I P e h, definedF_congr I P e h⟩

/-- `∫ U ^ m A B = U ^ m u + T` with `u = ∫ A B` and `T = -k m ∫ U ^ (m - 1) u`. -/
theorem shared_by_parts (K : PowerCalc I P) {cs : List Cond} {U A B T : Expr}
    (k : (String → 𝕜) → 𝕜)
    (hU : holeFree ["I1", "I2"] U = true) (hA : holeFree ["I1", "I2"] A = true)
    (hB : holeFree ["I1", "I2"] B = true)
    (dU : ∀ (env : String → 𝕜) (t : 𝕜),
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) U) (k env) t)
    (hT : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜),
      evalF I P (recEnv env ["I1", "I2"] Φ "x" v) T = -(k env * env "m") * Φ "I2" v ∧
        DefinedF I P (recEnv env ["I1", "I2"] Φ "x" v) T) :
    AntiderivSharedHoldsF I P "x" cs (.app2 .mul (.app2 .mul (.pow U (.var "m")) A) B)
      (.app2 .add (.app2 .mul (.pow U (.var "m")) (.var "I1")) T)
      [("I1", .app2 .mul A B),
        ("I2", .app2 .mul (.pow U (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))
          (.var "I1"))] := by
  intro env _ t hF Φ hΦ
  have h1 := hΦ ("I1", _) (List.mem_cons_self ..)
  have h2 := hΦ ("I2", _) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  have em : ∀ v, recEnv env ["I1", "I2"] Φ "x" v "m" = env "m" := fun v => by simp [recEnv]
  have e1 : ∀ v, recEnv env ["I1", "I2"] Φ "x" v "I1" = Φ "I1" v := fun v => by simp [recEnv]
  have em' : ∀ v, Function.update env "x" v "m" = env "m" := fun v => by simp
  have rU := fun v => read_holeFree (I := I) (P := P) hU env Φ v
  have rA := fun v => read_holeFree (I := I) (P := P) hA env Φ v
  have rB := fun v => read_holeFree (I := I) (P := P) hB env Φ v
  have en : (env "m" + ((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [List.map_cons, List.map_nil, evalF, Expr.closed, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ite_false, em, e1, (rU _).1, (rA _).1, (rB _).1, en] at h1 h2
  simp only [DefinedF, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, evalF,
    em'] at hF
  simp only [List.map_cons, List.map_nil]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rcases List.mem_cons.1 hi with rfl | hi
    · filter_upwards [hF] with v hv
      simp only [DefinedF]
      exact ⟨(rA v).2.2 hv.1.2, (rB v).2.2 hv.2⟩
    · rw [List.mem_singleton.1 hi]
      filter_upwards [hF] with v hv
      simp only [DefinedF, Expr.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        false_and, false_or, true_and, and_true, evalF, em, (rU v).1, en]
      exact ⟨(rU v).2.2 hv.1.1.1, K.shift_defined _ _ (-1) hv.1.1.2⟩
  · filter_upwards [hF] with v hv
    simp only [DefinedF, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and,
      and_true, evalF, em, (rU v).1]
    exact ⟨⟨(rU v).2.2 hv.1.1.1, hv.1.1.2⟩, (hT env Φ v).2⟩
  · have hd := hF.self_of_nhds.1.1.2
    have h3 := ((K.deriv _ _ hd).comp t (dU env t)).mul h1
    have h4 := h3.add (h2.const_mul (-(k env * env "m")))
    simp only [evalF, Expr.closed, Bool.false_eq_true, ite_false, em, e1, (rU _).1, em',
      (hT env Φ _).1]
    refine h4.congr_deriv ?_
    have es : env "m" + ((-1 : ℤ) : 𝕜) = env "m" - 1 := by
      push_cast
      ring
    rw [es]
    simp only [Function.comp_def]
    ring

/-- The derivative of a linear function. -/
theorem hasDerivAt_linear_factor (env : String → 𝕜) (t : 𝕜) :
    HasDerivAt (fun v => evalF I P (Function.update env "x" v)
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (env "d") t := by
  simpa [evalF] using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")

/-- The derivative of a multiple of the variable. -/
theorem hasDerivAt_multiple (env : String → 𝕜) (t : 𝕜) :
    HasDerivAt (fun v => evalF I P (Function.update env "x" v)
      (.app2 .mul (.var "f") (.var "x"))) (env "f") t := by
  simpa [evalF] using (hasDerivAt_id t).const_mul (env "f")

/-- The second term of Rubi's result, with its two spellings. -/
theorem shared_term (n : String) (hn : n ≠ "x" ∧ n ≠ "I1" ∧ n ≠ "I2") (env : String → 𝕜)
    (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    (evalF I P (recEnv env ["I1", "I2"] Φ "x" v)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var n)) (.var "m")) (.var "I2")) =
          -(env n * env "m") * Φ "I2" v ∧
      DefinedF I P (recEnv env ["I1", "I2"] Φ "x" v)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var n)) (.var "m")) (.var "I2"))) ∧
    (evalF I P (recEnv env ["I1", "I2"] Φ "x" v)
        (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var n) (.var "m")) (.var "I2"))) =
          -(env n * env "m") * Φ "I2" v ∧
      DefinedF I P (recEnv env ["I1", "I2"] Φ "x" v)
        (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var n) (.var "m")) (.var "I2")))) := by
  obtain ⟨h1, h2, h3⟩ := hn
  simp only [evalF, DefinedF, recEnv, Function.update_of_ne h1, List.mem_cons, h2, h3,
    List.not_mem_nil, or_false, ite_false]
  simp

/-- `shared_reduction`, where `T` is any term that is differentiated as a multiple of `∫ K`.  The result is
`V u + T` with `u = ∫ H`, and `K` contains `u`. -/
theorem Laws.shared_core [CharZero 𝕜] (L : Laws I P) {cs : List Cond}
    {F V V' H K T R : Expr}
    (hR : R = .app2 .add (.app2 .mul V (.var "I1")) T ∨
      R = .app2 .add (.app2 .mul (.var "I1") V) T)
    (hV : derivE "x" [] V = some V')
    (hx : constExps "x" V = true ∧
      holeFree ["I1", "I2"] V = true ∧ holeFree ["I1", "I2"] H = true ∧
        holeFree ["I2"] K = true ∧ holeFree ["I1"] T = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) → ∀ y z : 𝕜,
        z = val I P (Function.update (Function.update env "x" x) "I1" y) K →
        (Dom I P (Function.update env "x" x) H ∧
          Dom I P (Function.update (Function.update env "x" x) "I1" y) K) ∧
        (Dom I P (Function.update env "x" x) V ∧ Smooth I P "x" (Function.update env "x" x) V) ∧
        val I P (Function.update env "x" x) V * val I P (Function.update env "x" x) H =
          val I P (Function.update env "x" x) F ∧
        ∃ w, val I P (Function.update env "x" x) V' * y + w = 0 ∧
          ∀ Φ : String → 𝕜 → 𝕜, HasDerivAt (Φ "I2") z x →
            HasDerivAt (fun v => val I P (recEnv env ["I2"] Φ "x" v) T) w x ∧
              ∀ᶠ v in 𝓝 x, Dom I P (recEnv env ["I2"] Φ "x" v) T) :
    AntiderivSharedHoldsF I P "x" cs F R [("I1", H), ("I2", K)] := by
  obtain ⟨xV, fV, fH, fK, fT⟩ := hx
  intro env hc t hF Φ hΦ
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.read _ _).2.1 hv
  have key := fun v h1 h2 => h env (hc' cs hc) v h1 h2 (Φ "I1" v) _ rfl
  have near : ∀ {e : Expr}, holeFree ["I1", "I2"] e = true → ∀ v,
      val I P (recEnv env ["I1", "I2"] Φ "x" v) e = val I P (Function.update env "x" v) e ∧
        (Dom I P (recEnv env ["I1", "I2"] Φ "x" v) e ↔ Dom I P (Function.update env "x" v) e) := by
    intro e he v
    refine L.val_congr e fun n hn => ?_
    have h' := List.all_eq_true.1 he n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [recEnv]
    · simp only [recEnv, Function.update_of_ne hx, h', ite_false]
  have rK : ∀ v, val I P (recEnv env ["I1", "I2"] Φ "x" v) K =
        val I P (Function.update (Function.update env "x" v) "I1" (Φ "I1" v)) K ∧
      (Dom I P (recEnv env ["I1", "I2"] Φ "x" v) K ↔
        Dom I P (Function.update (Function.update env "x" v) "I1" (Φ "I1" v)) K) := by
    intro v
    refine L.val_congr K fun n hn => ?_
    have h' := List.all_eq_true.1 fK n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_singleton] at h'
    by_cases h1 : n = "I1"
    · subst h1
      simp [recEnv]
    · by_cases hx : n = "x"
      · subst hx
        simp [recEnv]
      · simp [recEnv, Function.update_of_ne hx, Function.update_of_ne h1, h1, h']
  have rT : ∀ v, val I P (recEnv env ["I1", "I2"] Φ "x" v) T =
        val I P (recEnv env ["I2"] Φ "x" v) T ∧
      (Dom I P (recEnv env ["I1", "I2"] Φ "x" v) T ↔ Dom I P (recEnv env ["I2"] Φ "x" v) T) := by
    intro v
    refine L.val_congr T fun n hn => ?_
    have h' := List.all_eq_true.1 fT n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_singleton] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [recEnv]
    · simp [recEnv, Function.update_of_ne hx, h']
  have r1 : ∀ v, recEnv env ["I1", "I2"] Φ "x" v "I1" = Φ "I1" v := fun v => by simp [recEnv]
  have h1 := hΦ ("I1", H) (List.mem_cons_self ..)
  have h2 := hΦ ("I2", K) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  simp only [List.map_cons, List.map_nil, (L.read _ _).1, (near fH t).1, (rK t).1] at h1 h2
  obtain ⟨-, ⟨v1, v2⟩, e1, w, e2, hw⟩ := key t hF'.self_of_nhds hF'
  obtain ⟨a1, a2⟩ := L.derivE_spec (holes := []) (ρ := Function.update env "x" t) env Φ t (by simp)
    (fun n hn _ => Function.update_of_ne hn _ _) (by simp) V V' hV v1 v2 (ExpSmooth.of_const _ xV)
  obtain ⟨b1, b2⟩ := hw Φ h2
  have rV : ∀ v, recEnv env [] Φ "x" v = Function.update env "x" v := fun v => by simp [recEnv]
  simp only [rV] at a1 a2
  simp only [List.map_cons, List.map_nil]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · filter_upwards [hF'.eventually_nhds] with v hv
    have hk := (key v hv.self_of_nhds hv).1
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (L.read _ _).2.2 ((near fH v).2.2 hk.1)
    · rw [List.mem_singleton.1 hi]
      exact (L.read _ _).2.2 ((rK v).2.2 hk.2)
  · filter_upwards [a2, b2] with v hv hw
    refine (L.read _ _).2.2 ?_
    rcases hR with rfl | rfl
    · exact ⟨⟨(near fV v).2.2 hv, trivial⟩, (rT v).2.2 hw⟩
    · exact ⟨⟨trivial, (near fV v).2.2 hv⟩, (rT v).2.2 hw⟩
  · have h3 := (a1.mul h1).add b1
    have e : ∀ v, evalF I P (recEnv env ["I1", "I2"] Φ "x" v) R =
        val I P (Function.update env "x" v) V * Φ "I1" v +
          val I P (recEnv env ["I2"] Φ "x" v) T := by
      intro v
      rw [(L.read _ _).1]
      rcases hR with rfl | rfl
      · change val I P _ V * recEnv env ["I1", "I2"] Φ "x" v "I1" + val I P _ T = _
        rw [(near fV v).1, (rT v).1, r1]
      · change recEnv env ["I1", "I2"] Φ "x" v "I1" * val I P _ V + val I P _ T = _
        rw [(near fV v).1, (rT v).1, r1, mul_comm]
    simp only [e, (L.read _ _).1]
    refine h3.congr_deriv ?_
    linear_combination e1 + e2

/-- **Integration by parts with an integral in the next integrand.**  The result is
`V u + T` with `u = ∫ H` and `T` a multiple of `∫ K`, where `K` contains `u`.  At every point where
the integrand is defined, `V H` must be the integrand, and `V' y + T' = 0` for every value `y`
of `u`. -/
theorem Laws.shared_reduction [CharZero 𝕜] (L : Laws I P) {cs : List Cond}
    {F V V' H K T T' R : Expr}
    (hR : R = .app2 .add (.app2 .mul V (.var "I1")) T ∨
      R = .app2 .add (.app2 .mul (.var "I1") V) T)
    (hV : derivE "x" [] V = some V') (hT : derivE "x" ["I2"] T = some T')
    (hx : (constExps "x" V = true ∧ constExps "x" T = true) ∧
      holeFree ["I1", "I2"] V = true ∧ holeFree ["I1", "I2"] H = true ∧
        holeFree ["I2"] K = true ∧ holeFree ["I1"] T = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) → ∀ y z : 𝕜,
        z = val I P (Function.update (Function.update env "x" x) "I1" y) K →
        (Dom I P (Function.update env "x" x) H ∧
          Dom I P (Function.update (Function.update env "x" x) "I1" y) K) ∧
        (Dom I P (Function.update env "x" x) V ∧ Smooth I P "x" (Function.update env "x" x) V) ∧
        (Dom I P (Function.update (Function.update env "x" x) "I2" z) T ∧
          Smooth I P "x" (Function.update (Function.update env "x" x) "I2" z) T) ∧
        val I P (Function.update env "x" x) V * val I P (Function.update env "x" x) H =
          val I P (Function.update env "x" x) F ∧
        val I P (Function.update env "x" x) V' * y +
          val I P (Function.update (Function.update env "x" x) "I2" z) T' = 0) :
    AntiderivSharedHoldsF I P "x" cs F R [("I1", H), ("I2", K)] := by
  refine L.shared_core hR hV ⟨hx.1.1, hx.2⟩ fun env hc x hF hN y z hz => ?_
  obtain ⟨a1, a2, ⟨t1, t2⟩, a3, a4⟩ := h env hc x hF hN y z hz
  refine ⟨a1, a2, a3, _, a4, fun Φ h2 => ?_⟩
  exact L.derivE_spec (holes := ["I2"])
    (ρ := Function.update (Function.update env "x" x) "I2" z) env Φ x (by simp)
    (fun n hn hn' => by
      rw [Function.update_of_ne (by simpa using hn'), Function.update_of_ne hn])
    (by simpa using h2) T T' hT t1 t2 (ExpSmooth.of_const _ hx.1.2)

/-- `shared_reduction`, where the coefficient `C` of the last integral contains the variable and
has the derivative `C' = 0`; it is constant between two points where it is not defined. -/
theorem Laws.shared_factor [CharZero 𝕜] (L : Laws I P) {cs : List Cond}
    {F V V' H K C C' T R : Expr}
    (hR : R = .app2 .add (.app2 .mul V (.var "I1")) T ∨
      R = .app2 .add (.app2 .mul (.var "I1") V) T)
    (hV : derivE "x" [] V = some V') (hT : derivE "x" [] C = some C')
    (hx : (constExps "x" V = true ∧ constExps "x" C = true ∧ holeFree ["I2"] C = true) ∧
      holeFree ["I1", "I2"] V = true ∧ holeFree ["I1", "I2"] H = true ∧
        holeFree ["I2"] K = true ∧ holeFree ["I1"] T = true)
    (s : 𝕜) (hs : s = 1 ∧ T = .app2 .mul C (.var "I2") ∨
      s = -1 ∧ T = .app2 .mul (.int (-1)) (.app2 .mul C (.var "I2")))
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) → ∀ y z : 𝕜,
        z = val I P (Function.update (Function.update env "x" x) "I1" y) K →
        (Dom I P (Function.update env "x" x) H ∧
          Dom I P (Function.update (Function.update env "x" x) "I1" y) K) ∧
        (Dom I P (Function.update env "x" x) V ∧ Smooth I P "x" (Function.update env "x" x) V) ∧
        (Dom I P (Function.update env "x" x) C ∧ Smooth I P "x" (Function.update env "x" x) C) ∧
        val I P (Function.update env "x" x) V * val I P (Function.update env "x" x) H =
          val I P (Function.update env "x" x) F ∧
        val I P (Function.update env "x" x) C' = 0 ∧
        val I P (Function.update env "x" x) V' * y +
          s * (val I P (Function.update env "x" x) C * z) = 0) :
    AntiderivSharedHoldsF I P "x" cs F R [("I1", H), ("I2", K)] := by
  refine L.shared_core hR hV ⟨hx.1.1, hx.2⟩ fun env hc x hF hN y z hz => ?_
  obtain ⟨a1, a2, ⟨t1, t2⟩, a3, a4, a5⟩ := h env hc x hF hN y z hz
  refine ⟨a1, a2, a3, _, a5, fun Φ h2 => ?_⟩
  obtain ⟨b1, b2⟩ := L.derivE_spec (holes := []) (ρ := Function.update env "x" x) env Φ x
    (by simp) (fun n hn _ => Function.update_of_ne hn _ _) (by simp) C C' hT t1 t2
    (ExpSmooth.of_const _ hx.1.2.1)
  have rC : ∀ v, recEnv env [] Φ "x" v = Function.update env "x" v := fun v => by simp [recEnv]
  simp only [rC, a4] at b1 b2
  have near : ∀ v, val I P (recEnv env ["I2"] Φ "x" v) C = val I P (Function.update env "x" v) C ∧
      (Dom I P (recEnv env ["I2"] Φ "x" v) C ↔ Dom I P (Function.update env "x" v) C) := by
    intro v
    refine L.val_congr C fun n hn => ?_
    have h' := List.all_eq_true.1 hx.1.2.2 n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [recEnv]
    · simp only [recEnv, Function.update_of_ne hx, h', ite_false]
  have r2 : ∀ v, recEnv env ["I2"] Φ "x" v "I2" = Φ "I2" v := fun v => by simp [recEnv]
  have b3 := b1.mul h2
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, b2.mono fun v hv => ⟨(near v).2.2 hv, trivial⟩⟩
    have e : (fun v => val I P (recEnv env ["I2"] Φ "x" v) (.app2 .mul C (.var "I2"))) =
        fun v => val I P (Function.update env "x" v) C * Φ "I2" v := by
      funext v
      change val I P _ C * recEnv env ["I2"] Φ "x" v "I2" = _
      rw [(near v).1, r2]
    rw [e]
    exact b3.congr_deriv (by ring)
  · refine ⟨?_, b2.mono fun v hv => ⟨trivial, (near v).2.2 hv, trivial⟩⟩
    have e : (fun v => val I P (recEnv env ["I2"] Φ "x" v)
          (.app2 .mul (.int (-1)) (.app2 .mul C (.var "I2")))) =
        fun v => -1 * (val I P (Function.update env "x" v) C * Φ "I2" v) := by
      funext v
      change ((-1 : ℤ) : 𝕜) * (val I P _ C * recEnv env ["I2"] Φ "x" v "I2") = _
      rw [(near v).1, r2]
      push_cast
      ring
    rw [e]
    exact (b3.const_mul (-1)).congr_deriv (by ring)

/-- If a rule by parts holds, its second integrand is defined near every point where the integrand
is: at one point, both integrands always have an antiderivative, a linear function.  With this a
condition on a function `u` of the rule is shown to be necessary. -/
theorem shared_defined {cs : List Cond} {F G H K : Expr}
    (h : AntiderivSharedHoldsF I P "x" cs F G [("I1", H), ("I2", K)])
    (hH : holeFree ["I1", "I2"] H = true) (hK : holeFree ["I2"] K = true) (env : String → 𝕜)
    (hc : ∀ c ∈ cs, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) F) :
    ∃ Φ : String → 𝕜 → 𝕜, ∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env ["I1", "I2"] Φ "x" v) K := by
  have line : ∀ c : 𝕜, HasDerivAt (fun v => c * v) c t := fun c => by
    simpa using (hasDerivAt_id t).const_mul c
  let Ψ : String → 𝕜 → 𝕜 := fun _ v => evalF I P (Function.update env "x" t) H * v
  let k := evalF I P (recEnv env ["I1", "I2"] Ψ "x" t) K
  let Φ : String → 𝕜 → 𝕜 := fun n => if n = "I2" then fun v => k * v else Ψ n
  have e : evalF I P (recEnv env ["I1", "I2"] Φ "x" t) K = k := by
    refine evalF_congr I P K fun n hn => ?_
    have h' := List.all_eq_true.1 hK n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_singleton] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [recEnv]
    · simp [recEnv, Function.update_of_ne hx, Φ, h']
  refine ⟨Φ, (h env hc t hF Φ fun i hi => ?_).1 ("I2", K) (by simp)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · simp only [List.map_cons, List.map_nil, (read_holeFree hH env Φ t).1]
    exact line _
  · simp only [List.map_cons, List.map_nil, e]
    exact line k

end OSR.Toolkit
