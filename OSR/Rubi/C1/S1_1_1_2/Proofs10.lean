module

public import OSR.Rubi.C1.S1_1_1_2.Proofs2
public import OSR.Rubi.C1.S1_1_1_2.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.1.2 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_1_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `rule34` with a change: the condition b c ≠ a d. Without it: for b c = a d the substituted
integrand divides by b - d y², which is 0 there. -/
def rule34_nondegenerate : CRule := {rule34 with
  id := rule34.id ++ "_nondegenerate"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)]}

theorem rule34_nondegenerate_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    AntiderivSubstHoldsF I P "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
      rule34_nondegenerate.result rule34_nondegenerate.integrals rule34_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule34_nondegenerate, rule34, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hR, hC⟩, hD⟩ := hF
  have hne : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 ≠ 0 ∧ I.root (c + d * v) 2 ≠ 0 :=
    hD.mono fun v h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hR0, hC0⟩ := hne.self_of_nhds
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  obtain ⟨hs2, ds⟩ := root _ hC.self_of_nhds hC0
  have di : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dj : HasDerivAt (fun v => c + d * v) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have dr' : HasDerivAt (fun v => I.root (a + b * v) 2) (1 / (2 * I.root (a + b * t) 2) * b) t :=
    HasDerivAt.comp (h₂ := fun w => I.root w 2) t dr di
  have ds' : HasDerivAt (fun v => I.root (c + d * v) 2) (1 / (2 * I.root (c + d * t) 2) * d) t :=
    HasDerivAt.comp (h₂ := fun w => I.root w 2) t ds dj
  have dy : HasDerivAt (fun v => I.root (a + b * v) 2 * (I.root (c + d * v) 2)⁻¹) _ t :=
    dr'.mul (ds'.fun_inv hC0)
  have hy : b + -(d * (I.root (a + b * t) 2 * (I.root (c + d * t) 2)⁻¹) ^ 2) =
      (b * c + -(a * d)) * (I.root (c + d * t) 2 ^ 2)⁻¹ := by
    field_simp
    linear_combination b * hs2 - d * hr2
  have hy0 : b + -(d * (I.root (a + b * t) 2 * (I.root (c + d * t) 2)⁻¹) ^ 2) ≠ 0 := by
    rw [hy]
    exact mul_ne_zero hcs (inv_ne_zero (pow_ne_zero 2 hC0))
  have hc : ContinuousAt (fun u : 𝕜 => b + -(d * u ^ 2))
    (I.root (a + b * t) 2 * (I.root (c + d * t) 2)⁻¹) := by fun_prop
  have hH := hc.eventually_ne hy0
  refine ⟨⟨⟨hR, hC, hne.mono fun v h => Or.inl h.2⟩, hH.mono fun u h => Or.inl h⟩,
    fun Φ hΦ => ?_⟩
  refine ((hΦ.comp t dy).const_mul 2).congr_deriv ?_
  rw [hy]
  have hD0 : b * (c + d * t) - d * (a + b * t) ≠ 0 := fun h => hcs (by linear_combination h)
  generalize I.root (c + d * t) 2 = s at *
  generalize I.root (a + b * t) 2 = r at *
  field_simp
  linear_combination b * hs2 - d * hr2

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  rule34_nondegenerate_holdsF Interp.real PowerExt.real PowerCalc.real real_root real_near

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  rule34_nondegenerate_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root
    complex_near

end

end OSR.Rubi.S1_1_1_2
