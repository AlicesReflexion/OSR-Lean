module

public import OSR.Rubi.C7.S7_3_6.Proofs2
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.NoCommonDomain
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6, rule 47: `exp (n arccoth (a x))` for an even integer `n`

Over `ℝ` the two sides never both have a value.  Over `ℂ` the rule holds off the branch cuts of
`arctanh (a x)`. -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `arctanh (1/(a x))` is real for `|a x| > 1` and `arctanh (a x)` for `|a x| < 1`. -/
theorem arccoth_no_common_real_domain :
    CRule.NoCommonRealDomain [] {rule47 with conditions := []} := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, -, hI⟩ := hO
  have hI := hI _ (List.mem_singleton_self _)
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule47])]; simp [rule47]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule47])]; simp [rule47]
  simp only [rule47, List.lookup] at hF hI
  simp only [DefinedF, evalF, ha, hx, ↓evalF_neg_one, ↓definedF_neg_one] at hF hI
  simp [Interp.real, Interp.withExt] at hF hI
  have h3 : env "a" * v ≠ 0 := mul_ne_zero hF.1.1 hF.1.2
  rw [← mul_inv_rev] at hF
  generalize env "a" * v = z at *
  have h1 : z ^ 2 < 1 := by nlinarith [hI.1, hI.2]
  have h2 : (z⁻¹) ^ 2 < 1 := by nlinarith [hF.2.1, hF.2.2]
  have h4 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_nonneg z, sq_nonneg z⁻¹]

/-- No point has a real value of both sides. -/
theorem rule47_no_common_real_domain : rule47.NoCommonRealDomain [] :=
  arccoth_no_common_real_domain.variant ⟨rfl, rfl, rfl, rfl, rfl⟩ (List.nil_subset _)

/-- `exp (2 k arctanh u) = ((1 + u)/(1 - u)) ^ k` for an integer `k`. -/
theorem exp_two_mul_arctanh {u : ℂ} (h : 1 + u ≠ 0 ∧ 1 - u ≠ 0) (k : ℤ) :
    Complex.exp (2 * k * FnC.arctanh u) = ((1 + u) / (1 - u)) ^ k := by
  have e : 2 * (k : ℂ) * FnC.arctanh u = k * (Complex.log (1 + u) - Complex.log (1 - u)) := by
    simp only [FnC.arctanh]
    ring
  rw [e, Complex.exp_int_mul, Complex.exp_sub, Complex.exp_log h.1, Complex.exp_log h.2]

/-- `exp (2 k arccoth z) = (-1)^k exp (2 k arctanh z)` for an integer `k`. -/
theorem exp_two_mul_arccoth {z : ℂ} (hz : z ≠ 0) (h : 1 + z ≠ 0 ∧ 1 - z ≠ 0) (k : ℤ) :
    Complex.exp (2 * k * FnC.arctanh z⁻¹) = (-1) ^ k * Complex.exp (2 * k * FnC.arctanh z) := by
  have h1 : 1 + z⁻¹ = (1 + z) / z := by field_simp; ring
  have h2 : 1 - z⁻¹ = -(1 - z) / z := by field_simp; ring
  rw [exp_two_mul_arctanh h, exp_two_mul_arctanh, ← mul_zpow, h1, h2]
  · congr 1
    have := h.2
    field_simp
  · rw [h1, h2]
    exact ⟨div_ne_zero h.1 hz, div_ne_zero (neg_ne_zero.2 h.2) hz⟩

/-- 7.3.6 #47 over `ℂ` off the branch cuts of `arctanh (a x)`. -/
def rule47_off_cut : CRule := {rule47 with
  id := rule47.id ++ "_off_cut"
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0)]
  offCutComplex := [.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x")),
    .app2 .sub (.int 1) (.app2 .mul (.var "a") (.var "x"))]}

def rule47_off_cut.heads : List OSR.HeadSem := []

theorem rule47_off_cut_v2fractional_complex :
    CRule.HoldsFX rule47_off_cut.heads rule47_off_cut .complex := by
  refine holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule47_off_cut.heads])
    (fun E _ => cutThin_of_varies fun env hcs t _ e he => ?_) fun E _ env hcs t hF hD => ?_
  · have ha : env "a" ≠ 0 := by
      have h := hcs _ (List.mem_of_getElem? (i := 1) rfl)
      simpa [CondF, DefinedF, evalF] using h
    simp only [rule47_off_cut, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨.of_forall fun v => by simp [DefinedF],
        (((Varies.var t).const_mul ha).const_add 1).congr fun v => ?_⟩
      simp [evalF, rule47_off_cut, rule47]
    · refine ⟨.of_forall fun v => by simp [DefinedF],
        (((Varies.var t).const_mul (neg_ne_zero.2 ha)).const_add 1).congr fun v => ?_⟩
      simp [evalF, rule47_off_cut, rule47, sub_eq_add_neg]
  have L := Laws.offLog E
  have c0 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 0) rfl))
  clear hcs
  simp only [rule47_off_cut, rule47, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, forall_eq_or_imp, L.read] at hF hD ⊢
  simp [Dom, val, CondVal, Expr.closed, recEnv] at c0 hF hD ⊢
  generalize env "a" = a, env "n" = n, env "u" = u at *
  obtain ⟨k, hk⟩ := c0
  obtain ⟨⟨ha, hx⟩, -⟩ := hF
  have hn : n = 2 * k := by rw [← hk]; ring
  have hk' : (offLogPower E).pow (-1) (n * 2⁻¹) = (-1) ^ k := by
    rw [hk]
    exact Complex.cpow_intCast _ _
  have m1 : (-1 : ℂ) ≠ 0 := by norm_num
  refine ⟨hD.1.and hD.2, fun Φ hΦ => ⟨.inr ⟨m1, k, hk⟩, ?_⟩⟩
  rw [hk']
  refine (hΦ.const_mul _).congr_deriv ?_
  have key := exp_two_mul_arccoth (mul_ne_zero ha hx.self_of_nhds)
    ⟨Complex.slitPlane_ne_zero hD.1.self_of_nhds, Complex.slitPlane_ne_zero hD.2.self_of_nhds⟩ k
  change (-1) ^ k * (u * Complex.exp (n * FnC.arctanh (a * t))) =
    u * Complex.exp (n * FnC.arctanh (t⁻¹ * a⁻¹))
  rw [← mul_inv_rev, hn, key]
  ring

theorem rule47_off_cut_no_common_real_domain :
    rule47_off_cut.NoCommonRealDomain rule47_off_cut.heads :=
  arccoth_no_common_real_domain.variant ⟨rfl, rfl, rfl, rfl, rfl⟩ (List.nil_subset _)

end OSR.Rubi.S7_3_6
