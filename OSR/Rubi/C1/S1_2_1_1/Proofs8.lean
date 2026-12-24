module

public import OSR.Rubi.C1.S1_1_1_2.Proofs2
public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.2.1.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_2_1_1

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `rule20` with a change: the condition b² ≠ 4 a c. Without it: for b² = 4 a c the substituted
integrand 1/(4 c - y²) has no value at y = (b + 2 c x)/√(a + b x + c x²), where y² = 4 c. The 4.16.1
list has the test b² - 4 a c ≠ 0, the release does not. -/
def rule20_nondegenerate : CRule := {rule20 with
  id := rule20.id ++ "_nondegenerate"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1))
    (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0)]}

theorem rule20_nondegenerate_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    AntiderivSubstHoldsF I P "x" rule20_nondegenerate.conditions rule20_nondegenerate.body
      rule20_nondegenerate.result rule20_nondegenerate.integrals rule20_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule20_nondegenerate, rule20, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hR, hD⟩ := hF
  have hne : ∀ᶠ v in 𝓝 t, I.root (a + b * v + c * v ^ 2) 2 ≠ 0 :=
    hD.mono fun v h => h.elim id fun h => K.ne_zero _ _ h
  have hR0 := hne.self_of_nhds
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have di : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add
      ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have dj : HasDerivAt (fun v => b + 2 * c * v) (2 * c) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * c)).const_add b
  have dr' : HasDerivAt (fun v => I.root (a + b * v + c * v ^ 2) 2)
      (1 / (2 * I.root (a + b * t + c * t ^ 2) 2) * (b + 2 * c * t)) t :=
    HasDerivAt.comp (h₂ := fun w => I.root w 2) t dr di
  have dy : HasDerivAt (fun v => (b + 2 * c * v) * (I.root (a + b * v + c * v ^ 2) 2)⁻¹) _ t :=
    dj.mul (dr'.fun_inv hR0)
  have hy : 4 * c + -((b + 2 * c * t) * (I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 =
      -(b ^ 2 + -(4 * a * c)) * (I.root (a + b * t + c * t ^ 2) 2 ^ 2)⁻¹ := by
    field_simp
    linear_combination 4 * c * hr2
  have hy0 : 4 * c + -((b + 2 * c * t) * (I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 := by
    rw [hy]
    exact mul_ne_zero (neg_ne_zero.2 hcs) (inv_ne_zero (pow_ne_zero 2 hR0))
  have hc : ContinuousAt (fun u : 𝕜 => 4 * c + -u ^ 2)
    ((b + 2 * c * t) * (I.root (a + b * t + c * t ^ 2) 2)⁻¹) := by fun_prop
  have hH := hc.eventually_ne hy0
  refine ⟨⟨⟨hR, hne.mono fun v h => Or.inl h⟩, hH.mono fun u h => Or.inl h⟩,
    fun Φ hΦ => ?_⟩
  refine ((hΦ.comp t dy).const_mul 2).congr_deriv ?_
  rw [hy]
  generalize I.root (a + b * t + c * t ^ 2) 2 = r at *
  field_simp
  linear_combination (-4 * c) * hr2

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rule20_nondegenerate_holdsF Interp.real PowerExt.real PowerCalc.real S1_1_1_2.real_root
    S1_1_1_2.real_near

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rule20_nondegenerate_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    S1_1_1_2.complex_root S1_1_1_2.complex_near

end

end OSR.Rubi.S1_2_1_1
