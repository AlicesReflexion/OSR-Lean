module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three

theorem readNegPred : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_6_r60 with non-degeneracy conditions (numerically checked) -/
def rule62_nondegenerate : CRule where
  id := "integration.rubi_5_3_6_r60_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.var "a")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int (-1))))
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .eq (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int 0)]
  priority := 15612
  description := "RUBI 5.3.6 #60"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:60" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#60"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readNegPred

set_option maxHeartbeats 1400000 in
theorem rule62_nondegenerate_real : rule62_nondegenerate.Holds .real := by
  refine antideriv_open Calc.real rule62_nondegenerate.body rule62_nondegenerate.result ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rule62_nondegenerate, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g3
  have hDom := hF.self_of_nhds
  invSimp [rule62_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp < 0 → env "c"+env "d"*t^2 ≠0 := by assumption
  have ha : env "a" ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by assumption
  have ht : t ≠ 0 := by assumption
  have hG : env "c"+env "d"*t^2≠0 := by
    rw [g0, show env "c" + env "a"^2*env "c"*t^2 = env "c"*(1+(env "a"*t)^2) by ring]
    exact mul_ne_zero hc (by positivity)
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rule62_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', ep]
  case refine_3 =>
    rw [Toolkit.real_zpow_add_one_of hP]
    generalize (env "c"+env "d"*t^2)^kp=P
    generalize Real.exp (env "n"*Real.arctan (t⁻¹*(env "a")⁻¹))=E
    have hD : 1+(t⁻¹*(env "a")⁻¹)^2≠0 := by positivity
    have hD' : (env "a")^2*t^2+1≠0 := by positivity
    have pp : (kp:ℝ)=(env "n")^2/2-1 := by linarith only [g1]
    simp only [g0,pp]
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_6_r55 with non-degeneracy conditions (numerically checked) -/
def rule57_nondegenerate : CRule where
  id := "integration.rubi_5_3_6_r55_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:55"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int (-1))))
  independent := ["a", "c", "d", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0)]
  priority := 15606
  description := "RUBI 5.3.6 #55"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:55" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#55"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule57_nondegenerate_real : rule57_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule57_nondegenerate.conditions rule57_nondegenerate.body
    rule57_nondegenerate.result
  intro env hc t hF
  have hW : env "a" * env "c" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0))
      (by simp [rule57_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "d" = env "a" ^ 2 * env "c" := by
    have h := hc (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")))
      (by simp [rule57_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨ha, hcz⟩, hn⟩ := hW'
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule57_nondegenerate.body →
      w ≠ 0 := by
    intro w h
    simp [rule57_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule57_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, ha, hcz, hn, hD w hw]
  · have ht := hD t hF.self_of_nhds
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule57_nondegenerate.result) =
        fun w => -Real.exp (env "n" * Real.arctan (env "a" * w)⁻¹) *
          (env "a" * env "c" * env "n")⁻¹ := by
      funext w; simp [rule57_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one]
    have hE : eval Interp.real (Function.update env "x" t) rule57_nondegenerate.body =
        Real.exp (env "n" * Real.arctan (env "a" * t)⁻¹) * (env "c" + env "d" * t ^ 2)⁻¹ := by
      simp [rule57_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hE]
    have hat : env "a" * t ≠ 0 := mul_ne_zero ha ht
    have hA := ((Real.hasDerivAt_arctan' _).comp t
      (((hasDerivAt_id' t).const_mul (env "a")).inv hat)).const_mul (env "n")
    refine ((hA.exp).neg.mul_const _).congr_deriv ?_
    rw [hrel]
    simp only [Function.comp_apply, Pi.inv_apply]
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.6 #60: closed form. -/
theorem rubi536r60Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule62_nondegenerate.conditions
      rule62_nondegenerate.body rule62_nondegenerate.result := by
  intro env hcs t hF
  simp [rule62_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, he2, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (a * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (a * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + a ^ 2 * c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + a ^ 2 * c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => n * I.arctan ((a * v)⁻¹)) (fc.exp _)
    ((chain (f := fun v => (a * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).congr_deriv
    ?_
  have hp1 : P.pow (c + a ^ 2 * c * t ^ 2) (p + 1) = P.pow (c + a ^ 2 * c * t ^ 2) p *
    (c + a ^ 2 * c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 hp1
  generalize P.pow (c + a ^ 2 * c * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.arctan ((a * t)⁻¹))
  generalize I.exp (n * I.arctan ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + a ^ 2 * c * t ^ 2) p = W2 at *
  generalize I.arctan ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (a * t)⁻¹ ^ 2 = (1 + a ^ 2 * t ^ 2) * ((a * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : c + a ^ 2 * c * t ^ 2 = c * (1 + a ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + a ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + a ^ 2 * t ^ 2 = zW at *
  generalize hw1 : n ^ 2 + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule62_nondegenerate_fractional_real : rule62_nondegenerate.HoldsF .real :=
  rubi536r60Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real FunCalc.real

end

end OSR.Rubi.S5_3_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_3_6.rule57_real : OSR.Rubi.S5_3_6.rule57.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_6.rule57_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S5_3_6.rule57, OSR.Rubi.S5_3_6.rule57_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c"))) (by simp [OSR.Rubi.S5_3_6.rule57])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule57])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule57])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule57])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_6.rule57_nondegenerate_real

theorem OSR.Rubi.S5_3_6.rule62_fractional_real : OSR.Rubi.S5_3_6.rule62.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_3_6.rule62_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_3_6.rule62, OSR.Rubi.S5_3_6.rule62_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c"))) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h1 := h (.eq (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h2 := h (.ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_6.rule62_nondegenerate_fractional_real

theorem OSR.Rubi.S5_3_6.rule62_real : OSR.Rubi.S5_3_6.rule62.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_6.rule62_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_3_6.rule62, OSR.Rubi.S5_3_6.rule62_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c"))) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h1 := h (.eq (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h2 := h (.ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule62])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_6.rule62_nondegenerate_real
