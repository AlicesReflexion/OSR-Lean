module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C8.S8_10.Stated
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.10: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
Bessel function of natural order (`BesselCalc`); the statements over ℝ and over ℂ are its instances. -/

namespace OSR.Rubi.S8_10

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} {J : 𝕜 → 𝕜 → 𝕜}

/-- `I` reads `BesselJ[n, z]` as `J n z`, defined everywhere for a natural number `n`. -/
structure BesselCalc (I : Interp 𝕜) (J : 𝕜 → 𝕜 → 𝕜) : Prop where
  head : ∀ n z, I.ext.head ⟨"rubi1", "BesselJ"⟩ [n, z] = J n z
  dom : ∀ (n : ℕ) z, I.ext.headDefined ⟨"rubi1", "BesselJ"⟩ [(n : 𝕜), z]
  zero : ∀ z, HasDerivAt (J 0) (-J 1 z) z
  succ : ∀ (n : ℕ) z, HasDerivAt (J (n + 1)) ((J n z - J (n + 2) z) / 2) z

theorem supported_real : Supported HeadSem.real [Heads.besselJ] := by
  simp [Supported, Heads.besselJ]

theorem supported_complex : Supported HeadSem.complex [Heads.besselJ] := by
  simp [Supported, Heads.besselJ]

theorem BesselCalc.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.besselJ]) :
    BesselCalc (Interp.real.withExt E) realBesselJ := by
  have h := hE Heads.besselJ (.head _) _ rfl
  simp only [Ext.Gives, Heads.besselJ] at h
  exact ⟨fun n z => (h [n, z]).1, fun n z => (h [(n : ℝ), z]).2.2 (.inr ⟨n, by simp⟩),
    hasDerivAt_realBesselJ_zero, hasDerivAt_realBesselJ_succ⟩

theorem BesselCalc.complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.besselJ]) :
    BesselCalc (Interp.complex.withExt E) Complex.besselJ := by
  have h := hE Heads.besselJ (.head _) _ rfl
  simp only [Ext.Gives, Heads.besselJ] at h
  exact ⟨fun n z => (h [n, z]).1, fun n z => (h [(n : ℂ), z]).2.2 (.inr ⟨n, by simp⟩),
    hasDerivAt_besselJ_zero, hasDerivAt_besselJ_succ⟩

theorem hasDerivAt_linear (a b t : 𝕜) : HasDerivAt (fun v => a + b * v) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem listRule1_holdsF (K : PowerCalc I P) (jc : BesselCalc I J) :
    AntiderivHoldsUnderF I P "x" listRule1.conditions listRule1.body listRule1.result := by
  intro env hcs t hF
  have h0 := fun z => jc.dom 0 z
  rw [Nat.cast_zero] at h0
  simp [listRule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, jc.head, h0,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  refine ⟨.inl hcs, ?_⟩
  have H := (((jc.zero _).comp t (hasDerivAt_linear a b t)).fun_neg).mul_const b⁻¹
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by simp)
  field_simp

theorem listRule1_v2fractional_real : CRule.HoldsFX listRule1.heads listRule1 .real :=
  ⟨supported_real, fun E hE => listRule1_holdsF (PowerCalc.realWith E) (BesselCalc.real hE)⟩

theorem listRule1_v2fractional_complex : CRule.HoldsFX listRule1.heads listRule1 .complex :=
  ⟨supported_complex, fun E hE =>
    listRule1_holdsF (PowerCalc.complexWith E) (BesselCalc.complex hE)⟩

theorem listRule2_holdsF (K : PowerCalc I P) (jc : BesselCalc I J) (h2 : (2 : 𝕜) ≠ 0)
    (pos : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 < k) :
    AntiderivRecHoldsF I P "x" listRule2.conditions listRule2.body listRule2.result
      listRule2.integrals := by
  intro env hcs t hF
  simp [listRule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, jc.head,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨-, k, hk⟩, ⟨-, hpos⟩, hb⟩ := hcs
  have hk' := (I.toInt?_eq _ _).1 hk
  rw [hk'] at hpos
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * k = j + 1 := ⟨(2 * k - 1).toNat, by have := pos k hpos; omega⟩
  have hn : n = j + 2 := by
    have h3 : (2 : 𝕜) * k = j + 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝕜) hj
    rw [← hk'] at h3
    field_simp at h3
    linear_combination h3
  have e1 : n + -1 = (j : 𝕜) + 1 := by rw [hn]; ring
  have e2 : n + -2 = j := by rw [hn]; ring
  have d1 := fun z => jc.dom (j + 1) z
  rw [Nat.cast_succ] at d1
  rw [e1, e2, hn]
  refine ⟨.of_forall fun v => jc.dom j _, fun Φ hΦ => ⟨⟨.of_forall fun v => d1 _, .inl hb⟩, ?_⟩⟩
  have H := ((((jc.succ j _).comp t (hasDerivAt_linear a b t)).const_mul 2).mul_const
    b⁻¹).fun_neg.fun_add hΦ
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by simp)
  field_simp
  ring

theorem listRule2_v2fractional_real : CRule.HoldsFX listRule2.heads listRule2 .real :=
  ⟨supported_real, fun E hE => listRule2_holdsF (PowerCalc.realWith E) (BesselCalc.real hE)
    two_ne_zero fun k (h : (0 : ℝ) < k) => by exact_mod_cast h⟩

theorem listRule2_v2fractional_complex : CRule.HoldsFX listRule2.heads listRule2 .complex :=
  ⟨supported_complex, fun E hE => listRule2_holdsF (PowerCalc.complexWith E) (BesselCalc.complex hE)
    two_ne_zero fun k h => by
      have h1 : (0 : ℂ).re < (k : ℂ).re := h.2.2
      simpa using h1⟩

end

end OSR.Rubi.S8_10
