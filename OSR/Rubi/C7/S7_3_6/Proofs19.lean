module

public import OSR.Rubi.C7.S7_3_6.StatedConstantFactor
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.LocallyConstantPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: a power of a quadratic polynomial with the zeros of `1 - (a + b x)^2`

In the rules 45 and 87 RUBI prints `arctanh(a x)` and `arctanh(1/(a x))` in the remaining integral.  With `a + b x` for `a x` the
rules hold; RUBI's own `Int` gives results that agree with the corrected form. -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- `rule45` with `a + b x` for `a x` in the remaining integral.  The function `u` can be any function of `x`. -/
def rule45_corrected : CRule := {rule45 with
  id := rule45.id ++ "_corrected"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))))) (.int 0),
    .ne (.var "b") (.int 0)]}

/-- The heads `rule45_corrected` uses. -/
noncomputable def rule45_corrected.heads : List OSR.HeadSem := []

/-- `rule87` with `a + b x` for `a x` in the remaining integral.  The function `u` can be any function of `x`. -/
def rule87_corrected : CRule := {rule87 with
  id := rule87.id ++ "_corrected"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))]}

/-- The heads `rule87_corrected` uses. -/
noncomputable def rule87_corrected.heads : List OSR.HeadSem := []

/-- `rule87_corrected` with `|1 - (a + b x)^2|`, which is negative inside, over ℝ. -/
def rule87_corrected_real_form : CRule := {rule87_corrected with
  id := rule87_corrected.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `rule87_corrected_real_form` uses. -/
noncomputable def rule87_corrected_real_form.heads : List OSR.HeadSem := []

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `c + d x + e x²` and `1 - (a + b x)²` have the same zeros, so their logarithmic derivatives agree. -/
private theorem quadratic_slopes {a b c d e t : 𝕜} (h1 : b * d + -1 * 2 * a * e = 0) (h2 : b ^ 2 * c + e * (1 + -1 * a ^ 2) = 0) (b0 : b ≠ 0)
    (u0 : c + d * t + e * t ^ 2 ≠ 0) : ∃ l, SlopeAt (fun v => c + d * v + e * v ^ 2) l t ∧
      SlopeAt (fun v => 1 + -1 * a ^ 2 + -1 * 2 * a * b * v + -1 * b ^ 2 * v ^ 2) l t := by
  have eU : ∀ v, c + d * v + e * v ^ 2 = -(e * (b ^ 2)⁻¹) * (1 + -1 * a ^ 2 + -1 * 2 * a * b * v + -1 * b ^ 2 * v ^ 2) := fun v => by
    field_simp
    linear_combination b * v * h1 + h2
  rw [eU] at u0
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + -1 * a ^ 2 + -1 * 2 * a * b * v + -1 * b ^ 2 * v ^ 2)
    ((((hasDerivAt_id' t).const_mul (-1 * 2 * a * b)).const_add (1 + -1 * a ^ 2)).add ((hasDerivAt_pow 2 t).const_mul (-1 * b ^ 2)))
    (right_ne_zero_of_mul u0)
  exact ⟨_, (((SlopeAt.const (left_ne_zero_of_mul u0) t).mul sZ).congr (.of_forall eU)).congr_slope (zero_add _), sZ⟩

theorem rule45_corrected_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule45_corrected.conditions rule45_corrected.body rule45_corrected.result rule45_corrected.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule45_corrected, rule45] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, hs⟩ := ht
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨l, sU, sZ⟩ := quadratic_slopes h1 h2 b0 (L.pow.ne_zero _ _ hU)
  obtain ⟨C, -⟩ := conjugatePowers_arctanh F J hs
  have dZ := (C.prod (env "p")).1
  rw [show 1 + -(env "a" + env "b" * t) ^ 2 = 1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * t + -1 * env "b" ^ 2 * t ^ 2 by ring] at dZ
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => P.pow (env "c" + env "d" * v + env "e" * v ^ 2) (env "p") *
    (P.pow (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * v + -1 * env "b" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring,
    hasDerivAt_const _ _, L.deriv_ratio sU sZ hU dZ (by ring), ⟨⟨hu, dZ⟩, hs⟩, ?_, ?_⟩
  · simp only [hU, dZ, Z0, ne_eq, not_false_eq_true, and_self, true_and, and_true, implies_true]
  · exact ratio_cancel Z0

theorem rule45_corrected_v2fractional_real : CRule.HoldsFX rule45_corrected.heads rule45_corrected .real :=
  ⟨by simp [Supported, rule45_corrected.heads], fun E _ => rule45_corrected_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule45_corrected_v2fractional_complex : CRule.HoldsFX rule45_corrected.heads rule45_corrected .complex :=
  ⟨by simp [Supported, rule45_corrected.heads], fun E _ => rule45_corrected_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

/-- Off the cut of `1 - (a + b x)²`, over ℂ. -/
theorem rule87_corrected_v2fractional_complex : CRule.HoldsFX rule87_corrected.heads rule87_corrected .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule87_corrected.heads])
    (fun E => cutThin_cons_of_deriv (cutThin_of_moves (by decide)) fun env hc t hF =>
      ⟨fun v => -2 * env "b" * (env "a" + env "b" * v), hF.mono fun v hv => by
        replace hv := hv.1
        simp only [rule87_corrected, rule87] at hc hv ⊢
        read_rule at hc hv ⊢
        refine ⟨?_, mul_ne_zero (mul_ne_zero (by norm_num) hc.2.2) hv.2.1⟩
        refine ((((hasDerivAt_id' v).const_mul (-1 * 2 * env "a" * env "b")).const_add (1 + -1 * env "a" ^ 2)).add
          ((hasDerivAt_pow 2 v).const_mul (-1 * env "b" ^ 2))).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring⟩)
    fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.complexWith E
  simp only [rule87_corrected, rule87, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, w0, hs⟩, hz⟩ := ht
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨l, sU, sZ⟩ := quadratic_slopes h1 h2 b0 (L.pow.ne_zero _ _ hU)
  have dZ : (PowerExt.complexWith E).powDefined (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * t + -1 * env "b" ^ 2 * t ^ 2) (env "p") := .inl hz
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.complexWith E).pow (env "c" + env "d" * v + env "e" * v ^ 2) (env "p") *
    ((PowerExt.complexWith E).pow (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * v + -1 * env "b" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring,
    hasDerivAt_const _ _, L.deriv_ratio sU sZ hU dZ (by ring), ⟨⟨hu, dZ⟩, w0, hs⟩, ?_, ?_⟩
  · simp only [hU, dZ, Z0, ne_eq, not_false_eq_true, and_self, true_and, and_true, implies_true]
  · exact ratio_cancel Z0

theorem rule87_corrected_real_form_v2fractional_real : CRule.HoldsFX rule87_corrected_real_form.heads rule87_corrected_real_form .real := by
  refine ⟨by simp [Supported, rule87_corrected_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule87_corrected_real_form, rule87_corrected, rule87] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hs⟩ := ht
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨l, sU, sZ⟩ := quadratic_slopes h1 h2 b0 (L.pow.ne_zero _ _ hU)
  have dZ : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs
    (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * t + -1 * env "b" ^ 2 * t ^ 2)) (env "p") := .inl (abs_pos.2 sZ.1)
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "c" + env "d" * v + env "e" * v ^ 2) (env "p") *
    ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs
      (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * v + -1 * env "b" ^ 2 * v ^ 2)) (env "p"))⁻¹, 0, fun v z => by ring,
    hasDerivAt_const _ _, L.deriv_ratio sU (sZ.abs E) hU dZ (by ring), ?_, ?_, ?_⟩
  · simp only [absDefined_real, hu, hU, dZ, Z0, w0, hs, ne_eq, not_false_eq_true, and_self, true_and, and_true, implies_true]
  · simp only [absDefined_real, hu, hU, dZ, Z0, w0, hs, ne_eq, not_false_eq_true, and_self, true_and, and_true, implies_true]
  · exact ratio_cancel Z0

end OSR.Rubi.S7_3_6
