module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Lemmas
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Exponential
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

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

/-- rubi_2_3_r11 with NeQ[d, 0]; GtQ[F, 0] -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_2_3_r11_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:11"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .ln (.var "F"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "d") (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9351
  description := "rubi_2_3_r11 with NeQ[d, 0]; GtQ[F, 0]"
  provenance := Helpers.migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:11" "2 Exponentials/2.3 Miscellaneous exponentials.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi23r11Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    AntiderivRecHolds I "x" rule12_nondegenerate.conditions rule12_nondegenerate.body rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule12_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rule12_nondegenerate])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have gn := hc (.gt (.int 0) (.var "n")) (by simp [rule12_nondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule12_nondegenerate, Defined, eval, hk_n] at h
  have h_n : env "n" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : k < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule12_nondegenerate.body →
      (env "c" + env "d" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w) ^ k) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rule12_nondegenerate, Defined, eval, hk_n, hk] at h
    first | exact h | exact ⟨h.1, h.2⟩ | tauto | (trace_state; sorry)
  obtain ⟨hc0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  -- the exponent is a locally constant integer
  have hgd : HasDerivAt (fun w => env "a" + env "b" * (env "c" + env "d" * w) ^ k)
      (env "b" * ((k : 𝕜) * (env "c" + env "d" * t) ^ (k - 1) * env "d")) t := by
    have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    exact ((hasDerivAt_zpow k _ (Or.inl hc0)).comp t hl).const_mul _ |>.const_add _
  have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w) ^ k = n := by
    filter_upwards [hF] with w hw
    obtain ⟨-, N, hN, -⟩ := hBody w hw
    exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
  have hb0 : env "b" = 0 := by
    have h0 := Toolkit.deriv_eq_zero_of_eventually hgd (Toolkit.eventually_eq_of_int hint hgd.continuousAt hev)
    have hk0 : (k : 𝕜) ≠ 0 := by
      intro h; have := hint k (by omega); rw [h, norm_zero] at this; linarith
    have hz : (env "c" + env "d" * t) ^ (k - 1) ≠ 0 := zpow_ne_zero _ hc0
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exfalso; exact mul_ne_zero (mul_ne_zero hk0 hz) hd0 h
  have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
    simp [Defined, eval, hk_n, hk, h1]
    first | exact ⟨N, hN, hNF'⟩ | exact ⟨fun _ => h1, N, hN, hNF'⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
    simp [rule12_nondegenerate, Defined, eval, recEnv, hk_n, hk, h1, hd0, Toolkit.toInt_neg_one, hFl]
    first | exact ⟨N, hN, hNF'⟩ | tauto | (trace_state; sorry)
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule12_nondegenerate.integrals.map (·.1)) Φ "x" w) rule12_nondegenerate.result) =
        fun w => (env "c" + env "d" * w) * env "F" ^ N0 * (env "d")⁻¹ + 0 * Φ "I1" w := by
      funext w
      simp [rule12_nondegenerate, eval, recEnv, hk_n, hb0, hNa, Toolkit.toInt_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    have hEF : eval I (Function.update env "x" t) rule12_nondegenerate.body = env "F" ^ N0 := by
      simp [rule12_nondegenerate, eval, hk_n, hb0, hNa]
    rw [hfun, hEF]
    have hl : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    refine (((hl.mul_const (env "F" ^ N0)).mul_const (env "d")⁻¹).add ((hΦ.const_mul 0))).congr_deriv ?_
    field_simp
    ring

theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real :=
  rubi23r11Nondeg_holds Interp.real Interp.real_lt_rat Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rule12_nondegenerate_complex : rule12_nondegenerate.Holds .complex :=
  rubi23r11Nondeg_holds Interp.complex Interp.complex_lt_rat Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S2_3.rule36 _root_.OSR.Rubi.S2_3.rule37
  _root_.OSR.Rubi.S2_3.rule12_listRule11
  _root_.OSR.Rubi.S2_3.rule27_listRule23 _root_.OSR.Rubi.S2_3.rule28_listRule24 _root_.OSR.Rubi.S2_3.rule30
  _root_.OSR.Rubi.S2_3.rule39 _root_.OSR.Rubi.S2_3.rule41 _root_.OSR.Rubi.S2_3.rule65
  _root_.OSR.Rubi.S2_3.rule83
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: integration by parts for `F^(a + b (c + d x)^n)`. -/
theorem rubi23r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions
      rule12_nondegenerate.body
      rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule12_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, hd, hF0⟩ := hcs
  obtain ⟨hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  refine ⟨⟨hC, hU⟩, fun Φ h1 => ⟨⟨⟨⟨hC, hU⟩, Or.inl hd⟩, hL⟩, ?_⟩⟩
  refine ((((Toolkit.hasDerivAt_linear_of c d t).mul (Toolkit.hasDerivAt_expo hD
    (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  generalize P.pow F _ = U
  generalize P.pow (c + d * t) n = V
  generalize c + d * t = z at hC0 ⊢
  field_simp
  ring

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  rubi23r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex :=
  rubi23r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

end OSR.Rubi.S2_3
