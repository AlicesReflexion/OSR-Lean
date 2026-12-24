module

public import OSR.Rubi.C5.S5_1_6.Proofs12
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: `arcsin (a x² + b √(c + d x²))` and the arccosine, over ℂ

With `y = a x² + b √(c + d x²)`, `B = b² d + a² x² + 2 a b √(c + d x²)`, and `b² c = 1`:
`1 - y² = -x² B`, and `x √B/√(-x² B)` is locally constant off the branch cut of `√B`. -/

namespace OSR.Rubi.S5_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `v² = k` holds at isolated points. -/
theorem eventually_sq_ne (k t : ℂ) : ∀ᶠ v in 𝓝[≠] t, v ^ 2 ≠ k := by
  by_cases h : t = 0
  · subst h
    by_cases hk : k = 0
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with v hv using pow_ne_zero 2 hv
    · exact ((continuous_pow 2).continuousAt.eventually_ne (by simpa using Ne.symm hk)).filter_mono nhdsWithin_le_nhds
  · exact (hasDerivAt_pow 2 t).eventually_ne (by simpa using h)

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivatives of `√(c + d x²)`, `y`, and `B`. -/
theorem hasDerivAt_root_argument [CharZero 𝕜] (L : Laws I P) {a b c d t : 𝕜} (h : I.rootDefined (c + d * t ^ 2) 2) (h0 : c + d * t ^ 2 ≠ 0) :
    HasDerivAt (fun v => a * v ^ 2 + b * I.root (c + d * v ^ 2) 2)
      (t * (b * d + 2 * a * I.root (c + d * t ^ 2) 2) * (I.root (c + d * t ^ 2) 2)⁻¹) t ∧
    HasDerivAt (fun v => b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * I.root (c + d * v ^ 2) 2)
      (2 * a * t * (a * I.root (c + d * t ^ 2) 2 + b * d) * (I.root (c + d * t ^ 2) 2)⁻¹) t := by
  have hs : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h1 := (L.deriv_root ((hs.const_mul d).const_add c) h h0).1
  have r0 := L.root_ne h h0
  have e : (c + d * t ^ 2)⁻¹ = (I.root (c + d * t ^ 2) 2 ^ 2)⁻¹ := by rw [L.root_sq _ h]
  rw [e] at h1
  generalize I.root (c + d * t ^ 2) 2 = r at *
  refine ⟨((hs.const_mul a).fun_add (h1.const_mul b)).congr_deriv ?_,
    (((hs.const_mul (a ^ 2)).const_add (b ^ 2 * d)).fun_add (h1.const_mul (2 * a * b))).congr_deriv ?_⟩
  · field_simp
    ring
  · field_simp

/-- `x √B/√(-x² B)` is locally constant. -/
theorem hasDerivAt_root_factor [CharZero 𝕜] (L : Laws I P) {B : 𝕜 → 𝕜} {B' t : 𝕜} (hB : HasDerivAt B B' t) (t0 : t ≠ 0)
    (B0 : B t ≠ 0) (h : I.rootDefined (B t) 2) (h1 : I.rootDefined (-1 * t ^ 2 * B t) 2) :
    HasDerivAt (fun v => v * I.root (B v) 2 * (I.root (-1 * v ^ 2 * B v) 2)⁻¹) 0 t := by
  have w0 : -1 * t ^ 2 * B t ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero 2 t0)) B0
  have hs : HasDerivAt (fun v : 𝕜 => -1 * v ^ 2) (-1 * (2 * t)) t := by simpa using (hasDerivAt_pow 2 t).const_mul (-1)
  have d1 := (L.deriv_root hB h B0).1
  have d2 := (L.deriv_root (hs.fun_mul hB) h1 w0).1
  have r1 := L.root_ne h1 w0
  refine (((hasDerivAt_id' t).fun_mul d1).fun_mul (d2.fun_inv r1)).congr_deriv ?_
  generalize I.root (-1 * t ^ 2 * B t) 2 = q at *
  generalize I.root (B t) 2 = r at *
  generalize B t = β at *
  field_simp
  ring

end

/-- `B` is a negative real number only on curves. -/
theorem cutThin_radicand {E : Ext ℂ} {cs : List Cond} {F : Expr}
    (hF : ∀ (env : String → ℂ) (v : ℂ), Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) F →
      (Interp.complex.withExt E).rootDefined (env "c" + env "d" * v ^ 2) 2)
    (hcs : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs → env "b" ^ 2 * env "c" = 1 ∧
      (env "a" ≠ 0 ∨ (Interp.complex.withExt E).rootDefined (env "b" ^ 2 * env "d") 2))
    (hy : ∀ (env : String → ℂ) (v : ℂ), Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) F →
      1 - (env "a" * v ^ 2 + env "b" * (Interp.complex.withExt E).root (env "c" + env "d" * v ^ 2) 2) ^ 2 ≠ 0) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F [rule36_real_form.radicand] := by
  have L := Laws.complexWith E
  refine cutThin_mixed fun env hc t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨hb, ha⟩ := hcs env (L.conds hc)
  have c0 : env "c" ≠ 0 := fun h => by simp [h] at hb
  have hd := ht.mono fun v hv => hF env v ((L.read _ _).2.1 hv)
  have he : ∀ v : ℂ, evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) rule36_real_form.radicand =
      env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 +
        2 * env "a" * env "b" * (Interp.complex.withExt E).root (env "c" + env "d" * v ^ 2) 2 := fun v => by
    rw [(L.read _ _).1]
    simp only [rule36_real_form.radicand, rule36_real_form.root]
    read_rule
  refine ⟨hd.mono fun v hv => (L.read _ _).2.2 ?_, ?_⟩
  · simp only [rule36_real_form.radicand, rule36_real_form.root]
    read_rule
    tauto
  simp only [he]
  by_cases a0 : env "a" = 0
  · refine .inr (.of_forall fun v => ?_)
    have h := (ha.resolve_left (not_not.2 a0)).2
    have h1 := hy env t ((L.read _ _).2.1 ht.self_of_nhds)
    simp only [a0, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine h.resolve_right fun h0 => h1 ?_
    have d0 : env "d" = 0 := (mul_eq_zero.1 h0).resolve_left fun h => by simp [h] at hb
    have hs := L.root_sq _ hd.self_of_nhds
    simp only [d0, a0, zero_mul, zero_add, add_zero] at hs ⊢
    linear_combination -env "b" ^ 2 * hs - hb
  refine .inl ?_
  have g1 : ∀ᶠ v in 𝓝[≠] t, env "c" + env "d" * v ^ 2 ≠ 0 := by
    by_cases d0 : env "d" = 0
    · simp [d0, c0]
    · filter_upwards [eventually_sq_ne (-env "c" * (env "d")⁻¹) t] with v hv h
      exact hv (by field_simp; linear_combination h)
  have g2 : ∀ᶠ v in 𝓝[≠] t, env "d" ≠ 0 → env "a" ^ 2 * (env "c" + env "d" * v ^ 2) ≠ (env "b" * env "d") ^ 2 := by
    by_cases d0 : env "d" = 0
    · simp [d0]
    · filter_upwards [eventually_sq_ne (((env "b" * env "d") ^ 2 * (env "a" ^ 2)⁻¹ - env "c") * (env "d")⁻¹) t] with v hv _ h
      exact hv (by field_simp; linear_combination h)
  refine ⟨fun t => 2 * env "a" * t * (env "a" * (Interp.complex.withExt E).root (env "c" + env "d" * t ^ 2) 2 + env "b" * env "d") *
    ((Interp.complex.withExt E).root (env "c" + env "d" * t ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [g1, g2, eventually_sq_ne 0 t, hd.filter_mono nhdsWithin_le_nhds] with v h1 h2 h3 h4
  refine ⟨(hasDerivAt_root_argument L h4 h1).2, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero a0) fun h => h3 (by simp [h])) fun h => ?_) (inv_ne_zero (L.root_ne h4 h1))⟩
  have hr := L.root_sq _ h4
  by_cases d0 : env "d" = 0
  · exact mul_ne_zero a0 (L.root_ne h4 h1) (by simpa [d0] using h)
  · refine h2 d0 ?_
    rw [← hr]
    linear_combination (env "a" * (Interp.complex.withExt E).root (env "c" + env "d" * v ^ 2) 2 - env "b" * env "d") * h

/-- Off the branch cut of `√B`. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule36.heads]) (fun E _ => cutThin_radicand
    (fun env v h => by simp only [rule36] at h; read_rule at h; tauto) (fun env h => by
      simp only [rule36] at h; read_rule at h; simp only [(PowerCalc.complexWith E).pow_two] at h; tauto)
    fun env v h => Complex.slitPlane_ne_zero (by simp only [rule36] at h; read_rule at h; exact h.2))
    fun E _ env hc t hF => ?_
  have L := Laws.offLog E
  have ic := invCalc_offLog E
  simp only [rule36, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, -⟩ := hc
  have ht := hF.self_of_nhds
  have hS : (offLog E).rootDefined (env "c" + env "d" * t ^ 2) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => by simp [h] at hb
  have hs : HasStrictDerivAt (fun v : ℂ => env "c" + env "d" * v ^ 2) (env "d" * (2 * t)) t := by
    simpa using ((hasStrictDerivAt_pow 2 t).const_mul (env "d")).const_add (env "c")
  have S0 : env "c" + env "d" * t ^ 2 ≠ 0 := by
    intro h
    have k : env "d" * t ^ 2 ≠ 0 := fun h' => c0 (by simpa [h'] using h)
    refine (RootEdge.offLog E).ne_zero hs (fun _ => mul_ne_zero (left_ne_zero_of_mul k) (mul_ne_zero two_ne_zero fun h' => k (by simp [h'])))
      (hF.mono fun v hv => by tauto) h
  obtain ⟨hy, hB⟩ := hasDerivAt_root_argument L (a := env "a") (b := env "b") hS S0
  have hf : (offLog E).fnDefined .arcsin (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) := ht.1.2
  have hg : (offLog E).fnDefined .arcsin (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) := hf
  have e1 : 1 - (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) ^ 2 = -1 * t ^ 2 *
      (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 + 2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) := by
    linear_combination -env "b" ^ 2 * L.root_sq _ hS - hb
  have z0 : 1 - (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) ^ 2 ≠ 0 :=
    Complex.slitPlane_ne_zero hg
  have hr := ic.arcsin_root _ hg
  have hd := (ic.arcsin _ hf z0).comp t hy
  have w0 := z0
  rw [e1] at hr w0 hd
  have t0 : t ≠ 0 := by rintro rfl; simp at w0
  have B0 := right_ne_zero_of_mul w0
  have hBr : (offLog E).rootDefined (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) 2 := ⟨intValue?_two_complex, .inl ht.2⟩
  have hφ := hasDerivAt_root_factor L hB t0 B0 hBr hr
  have k1 := L.root_ne hS S0
  have k2 := L.root_ne hBr B0
  have k3 := L.root_ne hr w0
  have k4 := mul_ne_zero k1 k2
  refine ⟨_, fun v => -1 * (v * (offLog E).root (env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 + 2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * v ^ 2) 2) 2 *
      ((offLog E).root (-1 * v ^ 2 * (env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 + 2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * v ^ 2) 2)) 2)⁻¹), _, fun v z => congrArg (_ + ·) (mul_assoc _ _ _).symm, (hasDerivAt_id' t).fun_mul hd, by simpa using hφ.const_mul (-1), by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (offLog E).fn .arcsin (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) = N at *
  generalize (offLog E).root (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) 2 = r at *
  generalize (offLog E).root (-1 * t ^ 2 * (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2)) 2 = q at *
  generalize (offLog E).root (env "c" + env "d" * t ^ 2) 2 = s at *
  field_simp
  ring

/-- Off the branch cut of `√B`. -/
theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule37.heads]) (fun E _ => cutThin_radicand
    (fun env v h => by simp only [rule37] at h; read_rule at h; tauto) (fun env h => by
      simp only [rule37] at h; read_rule at h; simp only [(PowerCalc.complexWith E).pow_two] at h; tauto)
    fun env v h => Complex.slitPlane_ne_zero (by simp only [rule37] at h; read_rule at h; exact ((InvCalc.complexWith E).arccos_iff _).1 h.2))
    fun E _ env hc t hF => ?_
  have L := Laws.offLog E
  have ic := invCalc_offLog E
  simp only [rule37, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, -⟩ := hc
  have ht := hF.self_of_nhds
  have hS : (offLog E).rootDefined (env "c" + env "d" * t ^ 2) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => by simp [h] at hb
  have hs : HasStrictDerivAt (fun v : ℂ => env "c" + env "d" * v ^ 2) (env "d" * (2 * t)) t := by
    simpa using ((hasStrictDerivAt_pow 2 t).const_mul (env "d")).const_add (env "c")
  have S0 : env "c" + env "d" * t ^ 2 ≠ 0 := by
    intro h
    have k : env "d" * t ^ 2 ≠ 0 := fun h' => c0 (by simpa [h'] using h)
    refine (RootEdge.offLog E).ne_zero hs (fun _ => mul_ne_zero (left_ne_zero_of_mul k) (mul_ne_zero two_ne_zero fun h' => k (by simp [h'])))
      (hF.mono fun v hv => by tauto) h
  obtain ⟨hy, hB⟩ := hasDerivAt_root_argument L (a := env "a") (b := env "b") hS S0
  have hf : (offLog E).fnDefined .arccos (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) := ht.1.2
  have hg : (offLog E).fnDefined .arcsin (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) := (ic.arccos_iff _).1 hf
  have e1 : 1 - (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) ^ 2 = -1 * t ^ 2 *
      (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 + 2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) := by
    linear_combination -env "b" ^ 2 * L.root_sq _ hS - hb
  have z0 : 1 - (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) ^ 2 ≠ 0 :=
    Complex.slitPlane_ne_zero hg
  have hr := ic.arcsin_root _ hg
  have hd := (ic.arccos _ hg z0).comp t hy
  have w0 := z0
  rw [e1] at hr w0 hd
  have t0 : t ≠ 0 := by rintro rfl; simp at w0
  have B0 := right_ne_zero_of_mul w0
  have hBr : (offLog E).rootDefined (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) 2 := ⟨intValue?_two_complex, .inl ht.2⟩
  have hφ := hasDerivAt_root_factor L hB t0 B0 hBr hr
  have k1 := L.root_ne hS S0
  have k2 := L.root_ne hBr B0
  have k3 := L.root_ne hr w0
  have k4 := mul_ne_zero k1 k2
  refine ⟨_, fun v => v * (offLog E).root (env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 + 2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * v ^ 2) 2) 2 *
      ((offLog E).root (-1 * v ^ 2 * (env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 + 2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * v ^ 2) 2)) 2)⁻¹, _, fun v z => rfl, (hasDerivAt_id' t).fun_mul hd, hφ, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (offLog E).fn .arccos (env "a" * t ^ 2 + env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) = N at *
  generalize (offLog E).root (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2) 2 = r at *
  generalize (offLog E).root (-1 * t ^ 2 * (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (offLog E).root (env "c" + env "d" * t ^ 2) 2)) 2 = q at *
  generalize (offLog E).root (env "c" + env "d" * t ^ 2) 2 = s at *
  field_simp
  ring

end OSR.Rubi.S5_1_6
