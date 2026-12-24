module

public import OSR.Rubi.C5.S5_3_4.Proofs2
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Toolkit.ArctanPolyLog
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: a locally constant factor -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The factor `√(1 + c² x²)/√(d + e x²)` with `e = c² d` is locally constant. -/
theorem rule27_source_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule27_source.conditions rule27_source.body F' [((.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
      (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule27_source.conditions F' rule27_source.result rule27_source.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule27_source] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  subst hc
  obtain ⟨hl, hr, r0⟩ := hF
  have u0 := L.of_root_ne hr r0
  have w0 := L.pow.ne_zero _ _ hz
  have hw := L.root_of_half _ _ 1 hz (by norm_num)
  have hw0 := L.root_ne hw w0
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have e1 : d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) := by ring
    have d0 : d ≠ 0 := fun h => u0 (by rw [h]; ring)
    rw [e1]
    field_simp
    ring
  · generalize I.root (1 + c ^ 2 * x ^ 2) 2 = r at *
    field_simp

theorem rule27_source_v2fractional_real : rule27_source.HoldsFX rule27_source.heads .real :=
  ⟨by simp [Supported, rule27_source.heads], fun E _ => rule27_source_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env _ x _ _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rule27_source]
      exact .inl (by positivity))⟩

/-- Off the branch cut of `√(1 + c² x²)`, over ℂ. -/
theorem rule27_source_v2fractional_complex : rule27_source.HoldsFX rule27_source.heads .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule27_source.heads])
    (fun E => cutThin_of_condition (.ne (.var "c") (.int 0))
      (cutThin_bases fun env hc t _ _ e he => by
        slope_values [rule27_source] at hc
        obtain rfl := List.mem_singleton.1 he
        refine ⟨.of_forall fun v => ?_, (varies_one_add_mul_sq (t := t) hc.1).congr fun v => ?_⟩ <;>
          slope_values [Conds]
        ring)
      fun env _ h t _ v e he => by
        obtain rfl := List.mem_singleton.1 he
        slope_values [Conds] at h ⊢
        simp [not_not.1 h]) (.inl rfl)
    fun E => rule27_source_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp))

/-- The factor `√(1 + c² x²)/√(d + e x²)` with `e = c² d` is locally constant. -/
theorem rule95_source_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule95_source.conditions rule95_source.body F' [((.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
      (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule95_source.conditions F' rule95_source.result rule95_source.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule95_source] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  subst hc
  obtain ⟨hl, hr, w0⟩ := hF
  have t0 : x ≠ 0 := left_ne_zero_of_mul w0
  have r0 := right_ne_zero_of_mul w0
  have u0 := L.of_root_ne hr r0
  have w0 := L.pow.ne_zero _ _ hz
  have hw := L.root_of_half _ _ 1 hz (by norm_num)
  have hw0 := L.root_ne hw w0
  have wx : ¬x * I.root (1 + c ^ 2 * x ^ 2) 2 = 0 := mul_ne_zero t0 hw0
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have e1 : d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) := by ring
    have d0 : d ≠ 0 := fun h => u0 (by rw [h]; ring)
    rw [e1]
    field_simp
    ring
  · generalize I.root (1 + c ^ 2 * x ^ 2) 2 = r at *
    field_simp

theorem rule95_source_v2fractional_real : rule95_source.HoldsFX rule95_source.heads .real :=
  ⟨by simp [Supported, rule95_source.heads], fun E _ => rule95_source_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env _ x _ _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rule95_source]
      exact .inl (by positivity))⟩

/-- Off the branch cut of `√(1 + c² x²)`, over ℂ. -/
theorem rule95_source_v2fractional_complex : rule95_source.HoldsFX rule95_source.heads .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule95_source.heads])
    (fun E => cutThin_of_condition (.ne (.var "c") (.int 0))
      (cutThin_bases fun env hc t _ _ e he => by
        slope_values [rule95_source] at hc
        obtain rfl := List.mem_singleton.1 he
        refine ⟨.of_forall fun v => ?_, (varies_one_add_mul_sq (t := t) hc.1).congr fun v => ?_⟩ <;>
          slope_values [Conds]
        ring)
      fun env _ h t _ v e he => by
        obtain rfl := List.mem_singleton.1 he
        slope_values [Conds] at h ⊢
        simp [not_not.1 h]) (.inl rfl)
    fun E => rule95_source_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp))

end OSR.Rubi.S5_3_4
