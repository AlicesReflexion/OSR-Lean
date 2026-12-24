module

public import OSR.Rubi.C1.S1_2_1_3.Proofs3
public import OSR.Toolkit.OppositeArguments

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs for every exponent -/

namespace OSR.Rubi.S1_2_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 1.2.1.3 #66 over `ℂ`: `p` is an integer, or `e` is real. -/
def rule66_nondegenerate : CRule := {rule66 with
  id := rule66.id ++ "_nondegenerate"
  conditions := rule66.conditions ++ [.or (.int (.var "p")) (.gt (.pow (.var "e") (.int 2))
      (.int 0))]}

theorem rule66_nondegenerate_fractional_complex : rule66_nondegenerate.HoldsF .complex := by
  refine Laws.complex.linear (by decide) fun env hc x hF => ?_
  simp [rule66_nondegenerate, rule66, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed] at hc hF ⊢
  obtain ⟨hq, ha, hd, hc, he⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hm, hn⟩, hp⟩ := hF
  have real : ∀ {z : ℂ}, z.im = 0 → ∃ r : ℝ, z = r := fun {z} h => ⟨z.re, Complex.ext rfl
      (by simpa using h)⟩
  have hd0 : d ≠ 0 := fun h => by have := hd.2.2; simp [h] at this
  have hc0 : c ≠ 0 := fun h => by have := hc.2.2; simp [h] at this
  have he0 : e ≠ 0 := fun h => mul_ne_zero hc0 (pow_ne_zero 2 hd0) (by rw [h] at hq; simpa using hq)
  have e1 : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hq
  rw [e1] at hp ⊢
  have key : PowerExt.complex.powDefined (d + e * x) p ∧
      PowerExt.complex.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      PowerExt.complex.pow ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p =
        PowerExt.complex.pow (d + e * x) p * PowerExt.complex.pow (a * d⁻¹ + c * e⁻¹ * x) p := by
    by_cases hi : ∃ k : ℤ, p = k
    · obtain ⟨k, rfl⟩ := hi
      have h0 := mul_ne_zero_iff.1 (PowerCalc.complex.ne_zero _ _ hp)
      refine ⟨PowerCalc.complex.int_defined _ k h0.1, PowerCalc.complex.int_defined _ k h0.2, ?_⟩
      simp only [PowerCalc.complex.pow_int, mul_zpow]
    · have he := he.resolve_left hi
      obtain ⟨a, rfl⟩ := real (by simpa using ha.2.1)
      obtain ⟨c, rfl⟩ := real (by simpa using hc.1)
      obtain ⟨d, rfl⟩ := real (by simpa using hd.2.1)
      have hei : e.im = 0 := by
        have h1 := he.2.1
        have h2 := he.2.2
        simp [pow_two] at h1 h2
        by_contra h
        have : e.re = 0 := by
          have : e.re * e.im = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right h
        rw [this] at h2
        nlinarith [mul_self_pos.2 h]
      obtain ⟨e, rfl⟩ := real hei
      have ha : 0 < a := by simpa using ha.2.2
      have hc : c < 0 := by simpa using hc.2.2
      have hd : 0 < d := by simpa using hd.2.2
      obtain ⟨h1, h2, h3⟩ := split_opposite ha hc hd (by exact_mod_cast he0) x p
        (hp.resolve_right fun h => hi h.2)
      exact ⟨.inl h1, .inl h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := key
  have h4 := PowerAlg.complex.add _ _ _ hm h1
  refine ⟨⟨⟨h4.1, hn⟩, ⟨hd0, he0⟩, h2⟩, ?_⟩
  rw [h4.2, h3]
  ring

end OSR.Rubi.S1_2_1_3
