module

public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_2_2_3.Proofs5
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #88: splitting into two integrals. -/
theorem r1223c88_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule88.conditions
      rule88.body rule88.result
      rule88.integrals := by
  intro env hcs t hF
  simp [rule88, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule88_fractional_real : rule88.HoldsF .real :=
  r1223c88_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule88_fractional_complex : rule88.HoldsF .complex :=
  r1223c88_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #89: splitting into two integrals. -/
theorem r1223c89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule89.conditions
      rule89.body rule89.result
      rule89.integrals := by
  intro env hcs t hF
  simp [rule89, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule89_fractional_real : rule89.HoldsF .real :=
  r1223c89_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule89_fractional_complex : rule89.HoldsF .complex :=
  r1223c89_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1223c95` with the condition `d ≠ 0`. -/
def rule95_nondegenerate : CRule :=
  { Toolkit.r1223c95 with
    id := Toolkit.r1223c95.id ++ "_nondegenerate"
    conditions := Toolkit.r1223c95.conditions ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #95: raising `q` by 1. -/
theorem r1223c95Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule95_nondegenerate.conditions
      rule95_nondegenerate.body
        rule95_nondegenerate.result
      rule95_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule95_nondegenerate, Toolkit.r1223c95, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, hl1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbcu0 := ic.radicand_ne hbb.self_of_nhds (K.ne_of_closed_neg_one hbc.self_of_nhds)
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + e * v ^ 2) hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _))).fun_mul (chain (f := fun v => a + c * v ^ 4)
    (ic.root _ hbb.self_of_nhds hbcu0) ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule95_nondegenerate_fractional_real : rule95_nondegenerate.HoldsF .real :=
  r1223c95Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule95_nondegenerate_fractional_complex : rule95_nondegenerate.HoldsF .complex
  :=
  r1223c95Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #96: partial fractions in `x²`. -/
theorem rule83_fractional_real : rule83.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule83.conditions
    rule83.body rule83.result
      rule83.integrals
  intro env hcs t hF
  simp [rule83, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, hD, ha, hl⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  have a0 : a ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id ha
  have q2 := Real.sq_sqrt hl.le
  have hc : c = a * √(c * a⁻¹) ^ 2 := by
    rw [q2]
    field_simp
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl hD⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  field_simp
  linear_combination (d * e * t ^ 2) * hc

/-- 1.2.2.3 #97: partial fractions in `x²`. -/
theorem rule84_fractional_real : rule84.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule84.conditions
    rule84.body rule84.result
      rule84.integrals
  intro env hcs t hF
  simp [rule84, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, hD, ha, hl⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  have a0 : a ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id ha
  have q2 := Real.sq_sqrt hl.le
  have hc : c = a * √(c * a⁻¹) ^ 2 := by
    rw [q2]
    field_simp
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl hD⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  field_simp
  linear_combination (d * e * t ^ 2) * hc

/-- 1.2.2.3 #r1223c82: partial fractions in `x²`. -/
theorem rule82_fractional_real : rule82.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule82.conditions
    rule82.body rule82.result
      rule82.integrals
  intro env hcs t hF
  simp [rule82, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hE, hl, -⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  have q2 := Real.sq_sqrt hl.le
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at hl
  have hD : c * d + e * √(-(a * c)) ≠ 0 := by
    intro h
    apply hE
    refine (mul_eq_zero.1 (?_ : c * (c * d ^ 2 + a * e ^ 2) = 0)).resolve_left c0
    linear_combination (c * d - e * √(-(a * c))) * h + e ^ 2 * q2
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.2⟩, hl.le, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨hl.le, Or.inl hD⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  clear q2
  generalize √(-(a * c)) = q at *
  field_simp
  ring

end

end OSR.Rubi.S1_2_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_3.rule94_real : OSR.Rubi.S1_2_2_3.rule94.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_3.listRule39_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_3.rule94, OSR.Rubi.S1_2_2_3.listRule39_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h2 := h (.int (.var "q")) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h3 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h7 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_3.listRule39_nondegenerate_real

theorem OSR.Rubi.S1_2_2_3.rule95_fractional_complex : OSR.Rubi.S1_2_2_3.rule95.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.rule95_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.rule95, OSR.Rubi.S1_2_2_3.rule95_nondegenerate, OSR.Toolkit.r1223c95]) (by simp)
    OSR.Rubi.S1_2_2_3.rule95_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.rule95_fractional_real : OSR.Rubi.S1_2_2_3.rule95.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.rule95_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.rule95, OSR.Rubi.S1_2_2_3.rule95_nondegenerate, OSR.Toolkit.r1223c95]) (by simp)
    OSR.Rubi.S1_2_2_3.rule95_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_3.rule95_real : OSR.Rubi.S1_2_2_3.rule95.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_3.listRule40_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_3.rule95, OSR.Rubi.S1_2_2_3.listRule40_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h1 := h (.int (.var "q")) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_3.listRule40_nondegenerate_real
