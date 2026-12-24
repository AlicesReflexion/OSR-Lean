module

public import OSR.Rubi.C3.S3_2_2.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: integration by parts for a linear factor -/

namespace OSR.Rubi.S3_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Rubi 4.17.3.0, 3.2.2 #2, where the logarithm is differentiable. -/
theorem rule2_holdsF (K : PowerCalc I P) (A' : PowerAlg I P) (L : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := fun env hcs t hF => by
  simp [rule2, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h', env "i" = i, env "n" = n, env "m" = m, env "mn" = m' at *
  obtain ⟨hmn, h0, hq, hr, hm, hb, hd, hg, hn⟩ := hcs
  have hm2 : m + 2 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have hM := fun v (h : P.powDefined (f + g * v) m ∧ (P.powDefined (a + b * v) n ∧ P.powDefined (c + d * v) m') ∧
    I.lnDefined (e * P.pow (a + b * v) n * P.pow (c + d * v) m')) => quotient_defined A' hmn h.2.1 h.2.2
  refine ⟨hF.mono fun v h => ⟨h.1, hM v h⟩, fun Φ hΦ => ⟨hF.mono fun v h =>
    ⟨⟨⟨by simpa using K.shift_defined _ _ 1 h.1, hM v h⟩, .inl ⟨hg, hm2⟩⟩, .inl ⟨⟨hb, hd⟩, hm2⟩⟩, ?_⟩⟩
  have h := hF.self_of_nhds
  have hu := K.ne_zero _ _ h.2.1.1
  have hv := K.ne_zero _ _ h.2.1.2
  have hf := K.ne_zero _ _ h.1
  have h1 : P.powDefined (f + g * t) (m + 1) := by simpa using K.shift_defined _ _ 1 h.1
  have hV := ((deriv_ln_quotient K A' L (hM t h).1.1 (hM t h).1.2.1 (hM t h).2).const_mul B).const_add A
  have hG := (((logDeriv_pow K (logDeriv_linear hf) h1).fun_mul
    (((hasDerivAt_id' t).const_mul i).const_add h')).fun_mul hV).mul_const (g * (m + 2))⁻¹
  refine (hG.fun_add (hΦ.const_mul _)).congr_deriv ?_
  rw [(pow_of_add_eq_zero A' hmn h.2.1.2).2, ratio_difference hu hv]
  have h2 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) := by
    simpa using K.pow_add_int (f + g * t) m 1 hf
  rw [h2]
  generalize P.pow (f + g * t) m = X
  generalize I.ln _ = l
  rw [linear_multiple t hb hq] at hf ⊢
  rw [linear_multiple t hd hr]
  have h3 : b * c + -(a * d) = b * (c + d * t) - d * (a + b * t) := by ring
  rw [h3]
  generalize a + b * t = u at *
  generalize c + d * t = v at *
  field_simp
  ring

theorem rule2_v2fractional_real : rule2.HoldsFX rule2.heads .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ =>
    rule2_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (LogCalc.realWith E)⟩

theorem rule2_v2fractional_complex : rule2.HoldsFX rule2.heads .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule2.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      obtain rfl := List.mem_singleton.1 he
      simp [rule2, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF ⊢
      exact ⟨hF.2.1, varies_two_powers hcs.2.1 hcs.2.2.2.2.2.2.2.2 hcs.1
        (((hF.2.1.1.and hF.2.1.2).and hF.2.2).mono fun _ h => h)⟩)
    fun E _ => rule2_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (LogCalc.offLog E)

end OSR.Rubi.S3_2_2
