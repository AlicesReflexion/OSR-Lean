module

public import OSR.Rubi.C3.S3_1_2.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 3.1.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule12_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule12.conditions rule12.body F'
      [((.var "x"), (.var "q1")), ((.var "x"), (.var "q2")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "m1") (.var "q1"))),
        ((.var "x"), (.app2 .mul (.var "m2") (.var "q2")))]) :
    AntiderivRecHoldsF I P "x" rule12.conditions F' rule12.result rule12.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule12] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1', env "d2" = d2', env "m1" = m1',
      env "m2" = m2', env "n" = n, env "p" = p, env "q1" = q1', env "q2" = q2' at *
  have a0 : PowerValue P x (q1') (P.pow x (q1')) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (q2') (P.pow x (q2')) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a3 : PowerValue P x ((m1' * q1')) (P.pow x ((m1' * q1'))) := ⟨by grind, rfl⟩
  have a4 : PowerValue P x ((m2' * q2')) (P.pow x ((m2' * q2'))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have na4 := a4.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := (a3.add L a4).congr (b := ((m1' * q1') + (m2' * q2'))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (q1' + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (q2' + (-1)))
      (by push_cast; ring)
  have e0 : (d1' * P.pow (x) (q1')) = (d1') * P.pow x (q1') := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (q1') = y0 at *
    all_goals try generalize P.pow x (q2') = y1 at *
    all_goals try generalize P.pow x (n) = y2 at *
    all_goals try generalize P.pow x ((m1' * q1')) = y3 at *
    all_goals try generalize P.pow x ((m2' * q2')) = y4 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((d1' * P.pow (x) (q1'))) (m1') (P.pow ((d1' * P.pow (x) (q1'))) (m1')) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d7 := u00.1
  have k_d1 : d1' ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (d2' * P.pow (x) (q2')) = (d2') * P.pow x (q2') := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (q1') = y0 at *
    all_goals try generalize P.pow x (q2') = y1 at *
    all_goals try generalize P.pow x (n) = y2 at *
    all_goals try generalize P.pow x ((m1' * q1')) = y3 at *
    all_goals try generalize P.pow x ((m2' * q2')) = y4 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P ((d2' * P.pow (x) (q2'))) (m2') (P.pow ((d2' * P.pow (x) (q2'))) (m2')) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d8 := u10.1
  have k_d2 : d2' ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d1' * P.pow (x) (q1')) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (d2' * P.pow (x) (q2')) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    try simp only [w4, w5, w6, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (q1') = y0 at *
    try generalize P.pow x (q2') = y1 at *
    try generalize P.pow x (n) = y2 at *
    try generalize P.pow x ((m1' * q1')) = y3 at *
    try generalize P.pow x ((m2' * q2')) = y4 at *
    try generalize P.pow u0b (m1') = yv0 at *
    try generalize P.pow u1b (m2') = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule12_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule12.conditions rule12.body rule12.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule12] at hc'
  simp only [rule12, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule12] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule12]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule12.heads]) rule12_cut (.inl rfl)
    fun E => rule12_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule12]))

end OSR.Rubi.S3_1_2
