module

public import OSR.Rubi.C3.S3_1_2.Stated
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: the substitution `ln (c x)` over ℂ off the branch cut -/

namespace OSR.Rubi.S3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 3.1.2 #9 over `ℂ` where `c x` is not on the branch cut of the logarithm. -/
def rule9_off_cut : CRule := {rule9 with
  id := rule9.id ++ "_off_cut"
  conditions := rule9.conditions ++ [.ne (.var "c") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.var "x")]}

def rule9_off_cut.heads : List OSR.HeadSem := []

theorem rule9_off_cut_v2fractional_complex :
    CRule.HoldsFX rule9_off_cut.heads rule9_off_cut .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule9_off_cut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => antiderivSubstHoldsF_near (by decide) fun env H₀ => by
      have L := Laws.offLog E
      have c1 := (L.cond env _).1 (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
      simp [CondVal, Dom, val] at c1
      obtain ⟨m, hm⟩ := c1
      refine ⟨((env "c") ^ (m + 1))⁻¹, fun v => Complex.log (env "c" * v), fun v hF => ?_⟩
      have hF := hF.self_of_nhds
      simp only [L.read] at hF ⊢
      simp [rule9_off_cut, rule9, Toolkit.Statements.lp46LogSubstitution_v, Dom, val, Expr.closed,
        Toolkit.Statements.lp46LogSubstitution_mul, Toolkit.Statements.lp46LogSubstitution_pow,
        Toolkit.Statements.lp46LogSubstitution_affine, Toolkit.Statements.coordinate,
        Toolkit.Statements.shift] at hF ⊢
      obtain ⟨-, h1, h2⟩ := hF
      have h0 := Complex.slitPlane_ne_zero h1
      have hc := left_ne_zero_of_mul h0
      have hv := right_ne_zero_of_mul h0
      have hp : ∀ u : ℂ, (offLogPower E).pow u (env "m" + 1) = u ^ (m + 1) := fun u => by
        rw [hm, show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; rfl]
        exact Complex.cpow_intCast u (m + 1)
      refine ⟨⟨h1, rfl⟩, fun F hE hx => ?_, h2, _,
        (Complex.hasStrictDerivAt_log h1).comp v ((hasStrictDerivAt_id v).const_mul _), ?_, ?_⟩
      · rw [hE "c" (by decide) (by decide), hE "m" (by decide) (by decide), hp]
        exact ⟨⟨.inr ⟨hc, m + 1, by rw [hm]; push_cast; rfl⟩, zpow_ne_zero _ hc⟩, rfl⟩
      · simp [hc, hv]
      · have e : (offLog E).exp ((env "m" + 1) * Complex.log (env "c" * v)) =
            env "c" ^ (m + 1) * (v ^ m * v) := by
          rw [hm, show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; rfl]
          refine (Complex.exp_int_mul _ _).trans ?_
          rw [Complex.exp_log h0, mul_zpow, zpow_add_one₀ hv]
        have ev : (offLogPower E).pow v (env "m") = v ^ m := by
          rw [hm]
          exact Complex.cpow_intCast v m
        have hC := zpow_ne_zero (m + 1) hc
        rw [e, ev]
        change v ^ m * (offLogPower E).pow (env "a" + env "b" * Complex.log (env "c" * v))
          (env "p") = _
        generalize (offLogPower E).pow _ _ = T
        generalize env "c" ^ (m + 1) = C at hC ⊢
        field_simp

end OSR.Rubi.S3_1_2
