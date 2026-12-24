module

public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.OppositeArguments

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `(k z) ^ p = k ^ p z ^ p` for an integer `p`, or for `k > 0`. -/
theorem cpow_scale {k z p : ℂ} (h : (∃ m : ℤ, p = m) ∨ 0 < k.re ∧ k.im = 0) :
    (k * z) ^ p = k ^ p * z ^ p := by
  rcases h with ⟨m, rfl⟩ | ⟨h1, h2⟩
  · simp only [Complex.cpow_intCast, mul_zpow]
  · refine Complex.mul_cpow ?_ p
    rw [Complex.arg_eq_zero_iff.2 ⟨h1.le, h2⟩, zero_add]
    exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

/-- `exp (n arctanh w) = (1 + w) ^ (n / 2) (1 - w) ^ (- n / 2)`. -/
theorem exp_mul_arctanh {w : ℂ} (n : ℂ) (h : 1 + w ≠ 0 ∧ 1 - w ≠ 0) :
    Complex.exp (n * FnC.arctanh w) = (1 + w) ^ (n * 2⁻¹) * ((1 - w) ^ (n * 2⁻¹))⁻¹ := by
  rw [Complex.cpow_def_of_ne_zero h.1, Complex.cpow_def_of_ne_zero h.2, ← Complex.exp_neg,
    ← Complex.exp_add]
  congr 1
  simp only [FnC.arctanh]
  ring

/-- 7.3.6 #44 over `ℂ` off the branch cuts of `arctanh (a + b x)`. -/
def rule44_off_cut : CRule := {rule44 with
  id := rule44.id ++ "_off_cut"
  conditions := rule44.conditions.take 3 ++ [.ne (.var "b") (.int 0), .ne (.var "c") (.int 0)]
  offCutComplex := [.app2 .add (.int 1) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
    .app2 .sub (.int 1) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]}

def rule44_off_cut.heads : List OSR.HeadSem := []

theorem rule44_off_cut_v2fractional_complex :
    CRule.HoldsFX rule44_off_cut.heads rule44_off_cut .complex := by
  refine holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule44_off_cut.heads])
    (fun E _ => cutThin_of_varies fun env hcs t _ e he => ?_) fun E _ env hcs t hF hD => ?_
  · have hb : env "b" ≠ 0 := by
      have h := hcs _ (List.mem_of_getElem? (i := 3) rfl)
      simpa [CondF, DefinedF, evalF] using h
    simp only [rule44_off_cut, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨.of_forall fun v => by simp [DefinedF],
        (((Varies.var t).const_mul hb).const_add (1 + env "a")).congr fun v => ?_⟩
      simp [evalF, rule44_off_cut, rule44]
      ring
    · refine ⟨.of_forall fun v => by simp [DefinedF],
        (((Varies.var t).const_mul (neg_ne_zero.2 hb)).const_add (1 - env "a")).congr fun v => ?_⟩
      simp [evalF, rule44_off_cut, rule44]
      ring
  have L := Laws.offLog E
  have c1 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 0) rfl))
  have c2 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 1) rfl))
  have c3 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 2) rfl))
  have c4 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 3) rfl))
  have c5 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 4) rfl))
  clear hcs
  simp only [rule44_off_cut, rule44, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, forall_eq_or_imp, L.read] at hF hD ⊢
  simp [Dom, val, CondVal, Expr.closed, recEnv] at c1 c2 c3 c4 c5 hF hD ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  have hB : ¬1 + -a ^ 2 = 0 := fun h => mul_ne_zero (pow_ne_zero 2 c4) c5 <| by
    rw [h] at c2
    linear_combination c2
  have hκ := mul_ne_zero c5 (inv_ne_zero hB)
  have hd : d * (1 + -a ^ 2) = -(2 * a * b * c) := by
    apply mul_left_cancel₀ c4
    linear_combination (1 + -a ^ 2) * c1 + 2 * a * c2
  have hp : (∃ k : ℤ, p = k) ∨ 0 < (c * (1 + -a ^ 2)⁻¹).re ∧ (c * (1 + -a ^ 2)⁻¹).im = 0 := by
    refine c3.imp_right fun h => ?_
    have h := h.2
    simp only [offLog, Interp.withExt, Interp.complex] at h
    simpa [and_comm, eq_comm] using h
  have slit : ∀ᶠ v in 𝓝 t, 1 + -a + -(b * v) ∈ Complex.slitPlane ∧
      1 + a + b * v ∈ Complex.slitPlane := by
    filter_upwards [hD.1, hD.2] with v h1 h2
    exact ⟨by convert h2 using 1; ring, by convert h1 using 1; ring⟩
  have hκp : (offLogPower E).powDefined (c * (1 + -a ^ 2)⁻¹) p :=
    hp.symm.imp (fun h => .inl h.1) fun h => ⟨hκ, h⟩
  refine ⟨⟨slit.mono fun v h => .inl h.1, slit.mono fun v h => .inl h.2⟩, fun Φ hΦ => ⟨⟨hB, hκp⟩, ?_⟩⟩
  refine (hΦ.const_mul _).congr_deriv ?_
  obtain ⟨sA, sB⟩ := slit.self_of_nhds
  have hA0 := Complex.slitPlane_ne_zero sA
  have hB0 := Complex.slitPlane_ne_zero sB
  have eQ : c + d * t + e * t ^ 2 =
      c * (1 + -a ^ 2)⁻¹ * ((1 + -a + -(b * t)) * (1 + a + b * t)) := by
    field_simp
    linear_combination t * hd + t ^ 2 * c2
  have f1 : 1 - (a + b * t) = 1 + -a + -(b * t) := by ring
  have f2 : 1 + (a + b * t) = 1 + a + b * t := by ring
  have eS : ((1 + -a + -(b * t)) * (1 + a + b * t)) ^ p =
      (1 + -a + -(b * t)) ^ p * (1 + a + b * t) ^ p := by
    refine cpow_mul_of_im p sA sB ?_
    have : (1 + -a + -(b * t)).im = -(1 + a + b * t).im := by simp; ring
    rw [this]
    rcases le_total 0 (1 + a + b * t).im with h | h
    · exact .inr ⟨by linarith, h⟩
    · exact .inl ⟨by linarith, h⟩
  have key := exp_mul_arctanh (w := a + b * t) n ⟨by rwa [f2], by rwa [f1]⟩
  rw [f1, f2] at key
  change (c * (1 + -a ^ 2)⁻¹) ^ p * (u * (1 + -a + -(b * t)) ^ (p + -(n * 2⁻¹)) *
      (1 + a + b * t) ^ (p + n * 2⁻¹)) =
    u * (c + d * t + e * t ^ 2) ^ p * Complex.exp (n * FnC.arctanh (a + b * t))
  rw [key, eQ, cpow_scale hp, eS, Complex.cpow_add _ _ hA0, Complex.cpow_neg,
    Complex.cpow_add _ _ hB0]
  ring

end OSR.Rubi.S7_3_6
