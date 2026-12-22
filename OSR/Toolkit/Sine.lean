module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_4_2.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the sine sections. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Trig4142

section

/-- Polynomial cancellation used when the first sine factor can vanish. -/
theorem cosineWeight {a b S : ℝ} (m : ℤ) (ha : a^2-b^2=0) (hb : b ≠ 0) :
    (b*(m:ℝ)*(a+b*S)^(m-1))*(1-S^2) =
      (m:ℝ)*(a+b*S)^m*(a-b*S)/b := by
  apply (eq_div_iff hb).2
  have hf : (1-S^2)*b^2 = (a-b*S)*(a+b*S) := by linear_combination -ha
  calc
    _ = ((m:ℝ)*(a+b*S)^(m-1)) * ((1-S^2)*b^2) := by ring
    _ = ((m:ℝ)*(a+b*S)^(m-1)*(a+b*S))*(a-b*S) := by rw [hf]; ring
    _ = _ := by rw [Toolkit.intCast_mul_zpow_sub_one_mul]

/-- Derivative of cos(e+fx) · U^m · V^(n+1), with U and V affine in sin(e+fx). -/
theorem primitive {a b c d e f t : ℝ} {m n : ℤ}
    (hU : m < 0 → a+b*Real.sin (e+f*t) ≠ 0)
    (hV : n < 0 → c+d*Real.sin (e+f*t) ≠ 0) :
    let S := Real.sin (e+f*t)
    let U := a+b*S
    let V := c+d*S
    HasDerivAt (fun z : ℝ => Real.cos (e+f*z)*(a+b*Real.sin (e+f*z))^m*
      (c+d*Real.sin (e+f*z))^(n+1))
      (f*V^n*((-S)*U^m*V + (b*(m:ℝ)*U^(m-1))*(1-S^2)*V +
        d*((n:ℝ)+1)*U^m*(1-S^2))) t := by
  dsimp only
  have hA : HasDerivAt (fun z : ℝ => e+f*z) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have hs := hA.sin
  have hc := hA.cos
  have hu := (hs.const_mul b).const_add a
  have hv := (hs.const_mul d).const_add c
  have hum := (hasDerivAt_zpow m _ (by by_cases h : m<0 <;> grind)).comp t hu
  have hvn := (hasDerivAt_zpow (n+1) _ (by by_cases h : n<0 <;> grind)).comp t hv
  apply (hc.mul hum |>.mul hvn).congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply, add_sub_cancel_right, Int.cast_add,
    Int.cast_one, Toolkit.real_zpow_add_one_of hV]
  have htrig := Real.sin_sq_add_cos_sq (e+f*t)
  generalize Real.sin (e+f*t) = S at htrig ⊢
  generalize Real.cos (e+f*t) = T at htrig ⊢
  generalize (a+b*S)^(m-1) = P'
  generalize (a+b*S)^m = P
  generalize (c+d*S)^n = Q
  linear_combination f*Q*(b*(m:ℝ)*P'*(c+d*S)+d*((n:ℝ)+1)*P)*htrig

end

end OSR.Trig4142

namespace OSR.TrigComplexPrimitive

section

theorem weightedPred (z : ℂ) (m : ℤ) :
    (m:ℂ)*z^(m-1)*z = m*z^m := by
  by_cases hz : z = 0
  · subst z
    by_cases hm : m = 0 <;> simp [hm, zero_zpow_eq]
  · have h := zpow_add_one₀ hz (m-1)
    rw [show m-1+1=m by omega] at h
    linear_combination -(m:ℂ)*h

/-- Polynomial cancellation used when the first sine factor can vanish. -/
theorem cosineWeight {a b S : ℂ} (m : ℤ) (ha : a^2-b^2=0) (hb : b ≠ 0) :
    (b*(m:ℂ)*(a+b*S)^(m-1))*(1-S^2) =
      (m:ℂ)*(a+b*S)^m*(a-b*S)/b := by
  apply (eq_div_iff hb).2
  have hf : (1-S^2)*b^2 = (a-b*S)*(a+b*S) := by linear_combination -ha
  calc
    _ = ((m:ℂ)*(a+b*S)^(m-1)) * ((1-S^2)*b^2) := by ring
    _ = ((m:ℂ)*(a+b*S)^(m-1)*(a+b*S))*(a-b*S) := by rw [hf]; ring
    _ = _ := by rw [weightedPred]

/-- Derivative of cos(e+fx) · U^m · V^(n+1), with U and V affine in sin(e+fx). -/
theorem primitive {a b c d e f t : ℂ} {m n : ℤ}
    (hU : m < 0 → a+b*Complex.sin (e+f*t) ≠ 0)
    (hV : n < 0 → c+d*Complex.sin (e+f*t) ≠ 0) :
    let S := Complex.sin (e+f*t)
    let U := a+b*S
    let V := c+d*S
    HasDerivAt (fun z : ℂ => Complex.cos (e+f*z)*(a+b*Complex.sin (e+f*z))^m*
      (c+d*Complex.sin (e+f*z))^(n+1))
      (f*V^n*((-S)*U^m*V + (b*(m:ℂ)*U^(m-1))*(1-S^2)*V +
        d*((n:ℂ)+1)*U^m*(1-S^2))) t := by
  dsimp only
  have hA : HasDerivAt (fun z : ℂ => e+f*z) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have hs := hA.csin
  have hc := hA.ccos
  have hu := (hs.const_mul b).const_add a
  have hv := (hs.const_mul d).const_add c
  have hum := (hasDerivAt_zpow m _ (by by_cases h : m<0 <;> grind)).comp t hu
  have hvn := (hasDerivAt_zpow (n+1) _ (by by_cases h : n<0 <;> grind)).comp t hv
  apply (hc.mul hum |>.mul hvn).congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply, add_sub_cancel_right, Int.cast_add,
    Int.cast_one, Toolkit.complex_zpow_add_one_of hV]
  have htrig := Complex.sin_sq_add_cos_sq (e+f*t)
  generalize Complex.sin (e+f*t) = S at htrig ⊢
  generalize Complex.cos (e+f*t) = T at htrig ⊢
  generalize (a+b*S)^(m-1) = P'
  generalize (a+b*S)^m = P
  generalize (c+d*S)^n = Q
  linear_combination f*Q*(b*(m:ℂ)*P'*(c+d*S)+d*((n:ℂ)+1)*P)*htrig

end

end OSR.TrigComplexPrimitive

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `binom_core` with `x^(-n)` written `(x^n)⁻¹`, as `simp` leaves it. -/
theorem binom_core_inv (w a b : 𝕜) (n p : ℤ) (hw : w ≠ 0) :
    w ^ (n * p) * (b + a * (w ^ n)⁻¹) ^ p = (a + b * w ^ n) ^ p := by
  simpa using binom_core w a b n p hw

end

section
open OSR OSR.Calculus Filter Topology

theorem real_sin_one_ne_zero : Real.sin 1 ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'

end

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 10. -/
def r4111c10 : CRule where
  id := "integration.release4173_4_1_1_1_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")) (.pow (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))]
  independent := ["b", "c", "d", "n"]
  conditions := [(.gt (.var "n") (.int (-1))), (.gt (.int 1) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))]
  priority := 3205
  description := "Rubi 4.17.3.0 4.1.1.1 #10"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

end OSR.Toolkit

namespace OSR.Trig4Proofs

section
open OSR

theorem consecutive_mul {K : Type*} [Field K] (x : K) (k : ℤ) :
    x^(k+1) * x = x^k*x*x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [consecutive x k (Or.inl hx)]

end

end OSR.Trig4Proofs

namespace OSR.SymDeriv

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem antiderivRec_open3 (C : Calc I) {cs : List Cond} (F E H₁ H₂ H₃ K₁ K₂ K₃ : Expr)
    (hE : ∀ h ∈ ["I1", "I2", "I3"], h ∉ E.varList)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1", "I2", "I3"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1", "I2", "I3"], h ∉ K₂.varList)
    (hK₃ : "x" ∉ K₃.varList ∧ ∀ h ∈ ["I1", "I2", "I3"], h ∉ K₃.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K₁ ∧ Defined I env K₂ ∧ Defined I env K₃ ∧ Ok C "x" (Function.update env "x" t) E ∧
      Defined I (Function.update env "x" t) E ∧ Ok C "x" (Function.update env "x" t) H₁ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Ok C "x" (Function.update env "x" t) H₂ ∧
      Defined I (Function.update env "x" t) H₂ ∧ Ok C "x" (Function.update env "x" t) H₃ ∧
      Defined I (Function.update env "x" t) H₃ ∧
      eval I (Function.update env "x" t) F =
        eval I (Function.update env "x" t) (d "x" E) +
          eval I env K₁ * eval I (Function.update env "x" t) H₁ +
          eval I env K₂ * eval I (Function.update env "x" t) H₂ + eval I env K₃ * eval I (Function.update env "x" t) H₃) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2"))) (.app2 .mul K₃ (.var "I3")))
      [("I1", H₁), ("I2", H₂), ("I3", H₃)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hk₃, hokE, hdE, hok₁, hd₁, hok₂, hd₂, hok₃, hd₃, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact eventually_defined C "x" env t H₁ hok₁ hd₁
    · exact eventually_defined C "x" env t H₂ hok₂ hd₂
    · exact eventually_defined C "x" env t H₃ hok₃ hd₃
  · have hΦ₁ : HasDerivAt (Φ "I1") (eval I (Function.update env "x" t) H₁) t := hΦ ("I1", H₁) (by simp)
    have hΦ₂ : HasDerivAt (Φ "I2") (eval I (Function.update env "x" t) H₂) t := hΦ ("I2", H₂) (by simp)
    have hΦ₃ : HasDerivAt (Φ "I3") (eval I (Function.update env "x" t) H₃) t := hΦ ("I3", H₃) (by simp)
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_defined C "x" env t E hokE hdE] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_free' hE env Φ v).2,
        (eval_recEnv_const hK₁.1 hK₁.2 env Φ v).2, (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).2, (eval_recEnv_const hK₃.1 hK₃.2 env Φ v).2,
        hk₁, hk₂, hk₃, hv, true_and]
    · have hfun : (fun v => eval I (recEnv env
          (([("I1", H₁), ("I2", H₂), ("I3", H₃)] : List (String × Expr)).map (·.1)) Φ "x" v)
          (.app2 .add (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2"))) (.app2 .mul K₃ (.var "I3")))) =
          fun v => eval I (Function.update env "x" v) E + eval I env K₁ * Φ "I1" v +
            eval I env K₂ * Φ "I2" v + eval I env K₃ * Φ "I3" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_free' hE env Φ v).1,
          (eval_recEnv_const hK₁.1 hK₁.2 env Φ v).1, (eval_recEnv_const hK₂.1 hK₂.2 env Φ v).1, (eval_recEnv_const hK₃.1 hK₃.2 env Φ v).1]
        simp [recEnv]
      rw [hfun, heq]
      exact (((hasStrictDerivAt_eval C "x" env t E hokE).hasDerivAt.add
        (hΦ₁.const_mul _)).add (hΦ₂.const_mul _)).add (hΦ₃.const_mul _)

end

end OSR.SymDeriv

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400

theorem sqrt_sin_one_ne : √(Real.sin 1) ≠ 0 :=
  (Real.sqrt_pos.mpr real_sin_one_pos).ne'

end

section
open OSR OSR.Calculus Filter Topology

def r152 : CRule where
  id := "integration.release4173_4_1_2_1_r33"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:33"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "n")) (.int (2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .ge (.int (0)) (.var "n"), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.eq (.var "c") (.int (0))), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.eq (.var "c") (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3329
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#33", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r153 : CRule where
  id := "integration.release4173_4_1_2_1_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:35"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")) (.app2 .add (.app2 .mul (.var "a") (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int (1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (0)) (.var "n"), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.eq (.var "c") (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "f", "n"]
  priority := 3331
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r159 : CRule where
  id := "integration.release4173_4_1_2_1_r92"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:92"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1)))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "m"), .gt (.var "m") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3385
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#92", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r174 : CRule where
  id := "integration.release4173_4_1_3_1_r13"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m:13"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int (1)))))) (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.var "n")) (.int (2))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m"), .ge (.int (0)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.eq (.var "c") (.int (0)))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3541
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r175 : CRule where
  id := "integration.release4173_4_1_3_1_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d"))) (.pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f"]
  priority := 3569
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r176 : CRule where
  id := "integration.release4173_4_1_4_2_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))), ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "d"))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["A", "B", "C", "a", "b", "c", "d", "e", "f"]
  priority := 3622
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r180 : CRule where
  id := "integration.release4173_4_1_5_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0))]
  independent := ["a", "b", "c", "d"]
  priority := 3664
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r181 : CRule where
  id := "integration.release4173_4_1_5_r38"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))) (.var "I2")))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int (2)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))), ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int (1)))))), ("I3", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int (2))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0)), .gt (.int (-1)) (.var "n"), .gt (.int (-1)) (.var "m")]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 3671
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r198 : CRule where
  id := "integration.release4173_4_1_13_r19"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m:19"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int (2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d"))) (.int (0)), .gt (.var "m") (.int (1))]
  independent := ["a", "b", "c", "d", "e", "m"]
  priority := 4034
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#19", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem cancel_reciprocal_denominator {𝕜 : Type} [Field 𝕜] (a b c u v : 𝕜) (hu : u ≠ 0)
    (hd : a + b * u⁻¹ + c * (v / u) ≠ 0) :
    b + a * u + c * v ≠ 0 ∧
      (a + b * u⁻¹ + c * (v / u))⁻¹ = u * (b + a * u + c * v)⁻¹ := by
  have eq : b + a*u + c*v = (a + b*u⁻¹ + c*(v/u))*u := by field_simp; ring
  rw [eq]
  exact ⟨mul_ne_zero hd hu, by field_simp⟩

end

end OSR.Toolkit

namespace OSR.FinalRadicalChart

section
open Filter Topology

noncomputable def radicand (a b θ : ℝ) := a+b*Real.sin θ

noncomputable def coordinate (a b θ : ℝ) := b*Real.cos θ*(Real.sqrt (radicand a b θ))⁻¹

theorem chart {a b e f t : ℝ} (hab : a^2=b^2) (hp : 0 < radicand a b (e+f*t)) :
    let θ := e+f*t
    coordinate a b θ ^ 2 = a-b*Real.sin θ ∧
    HasDerivAt (fun x => coordinate a b (e+f*x)) (-(f*Real.sqrt (radicand a b θ)/2)) t := by
  let θ := e+f*t
  let S := Real.sqrt (radicand a b θ)
  have hS : S ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have sq : S^2 = a+b*Real.sin θ := Real.sq_sqrt hp.le
  have trig := Real.sin_sq_add_cos_sq θ
  constructor
  · change (b*Real.cos θ*S⁻¹)^2 = a-b*Real.sin θ
    field_simp [hS]
    linear_combination b^2*trig - hab - (a-b*Real.sin θ)*sq
  · have dt := ((hasDerivAt_id' t).const_mul f).const_add e
    have ds := ((Real.hasDerivAt_sin θ).comp t dt).const_mul b
    have dc := ((Real.hasDerivAt_cos θ).comp t dt).const_mul b
    have root := (ds.const_add a).sqrt hp.ne'
    apply (dc.mul (root.inv hS)).congr_deriv
    change (b*(-Real.sin θ*(f*1)))*S⁻¹ + (b*Real.cos θ)*(-(b*(Real.cos θ*(f*1))/(2*S))/S^2) = -(f*S/2)
    field_simp [hS]
    grobner

end

end OSR.FinalRadicalChart

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FinalSubst Filter Topology
open OSR.IntegrationNum1
open Lean.Parser.Tactic

theorem proj (X C : ℝ) (hc : C≠0) (h : X^2+C^2=1) :
    1+(X/C)^2=(C^2)⁻¹ := by field_simp [hc]; linear_combination h

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

theorem anglePower {K : Type} [Field K] {S C : K} {m n j : ℤ} 
    (sm : m<0 → S≠0) (sn : n<0 → S/C≠0) (parity : m+n=2*j+1) :
    (j<0 → S ≠ 0) ∧ S^m*(S/C)^n = ((S^2)^j*(C^n)⁻¹)*S := by
  by_cases hS : S=0
  · subst S
    have hm : 0 ≤ m := by by_contra! h; exact sm h rfl
    have hn : 0 ≤ n := by by_contra! h; exact sn h (by simp)
    constructor
    · omega
    · by_cases mz : m=0
      · have nn : n≠0 := by omega
        simp [mz, zero_zpow n nn]
      · simp [zero_zpow m mz]
  · refine ⟨fun _ => hS, ?_⟩
    rw [div_zpow, div_eq_mul_inv]
    have hs : S^m*S^n=(S^2)^j*S := by
      rw [←zpow_add₀ hS,parity,zpow_add_one₀ hS, zpow_mul]
      norm_num
    linear_combination (C^n)⁻¹*hs

end

section
open OSR OSR.Calculus Filter Topology

theorem sin3_2 : Complex.sin (3/2) ≠ 0 := by
  have h : 0 < Real.sin (3/2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin ((3/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem cos3_2 : Complex.cos (3/2) ≠ 0 := by
  have h : 0 < Real.cos (3/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos ((3/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def lp37Three_product (a b : Expr) := Expr.app2 .mul a b

def sum (a b : Expr) := Expr.app2 .add a b

def lp37Three_holes := ["osrIntegral1","osrIntegral2","osrIntegral3"]

end

section
open OSR OSR.Calculus Filter Topology

noncomputable def lp37TrigSineChart_phase (env : String → ℝ) (w : ℝ) := env "e" + env "f"*w

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

abbrev lp43ElementaryTriple_holes := ["I1","I2","I3"]

abbrev minusTerm (k : Expr) (h : String) := Expr.app2 .mul (.int (-1)) (.app2 .mul k (.var h))

abbrev sum3 (A B C : Expr) :=
  Expr.app2 .add (.app2 .add (.app2 .mul A (.var "I1")) (minusTerm B "I2")) (minusTerm C "I3")

theorem result3_defined (F G X Y Z : Expr) (cs : List Cond)
    (h : AntiderivRecHolds Interp.real "x" cs F G [("I1",X),("I2",Y),("I3",Z)])
    (env : String → ℝ) (gs : ∀ g ∈ cs, g.Holds .real env) (t : ℝ)
    (source : ∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) F) :
    ∃ Φ, Defined .real (recEnv env lp43ElementaryTriple_holes Φ "x" t) G := by
  let Φ : String → ℝ → ℝ := fun k x => eval .real (Function.update env "x" t)
    (if k="I1" then X else if k="I2" then Y else Z) * x
  refine ⟨Φ,((h env gs t source).2 Φ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simpa [Φ] using (hasDerivAt_id' t).const_mul _

/-- A zero of the radicand on the interior would have zero derivative.
For a moving phase this would force the excluded equality a² = b². -/
theorem sine_radicand_pos {a b e f t : ℝ}
    (hab : a^2 + -b^2 ≠ 0) (hg : f ≠ 0 ∨ a+b*Real.sin e ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*Real.sin (e+f*x)) :
    0 < a+b*Real.sin (e+f*t) := by
  apply lt_of_le_of_ne h.self_of_nhds
  intro hz
  by_cases hf : f = 0
  · obtain he := hg.resolve_left (not_not.mpr hf)
    subst f
    exact he (by simpa using hz.symm)
  · have hp := ((hasDerivAt_id t).const_mul f).const_add e
    have hd := (hp.sin.const_mul b).const_add a
    have hmin : IsLocalMin (fun x => a+b*Real.sin (e+f*x)) t := by
      change ∀ᶠ x in 𝓝 t, a+b*Real.sin (e+f*t) ≤ a+b*Real.sin (e+f*x)
      simpa only [hz.symm] using h
    have hd0 := hmin.hasDerivAt_eq_zero hd
    simp only [id_eq, mul_one] at hd0
    have circ := Real.sin_sq_add_cos_sq (e+f*t)
    apply hab
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_1_2_r33 with non-degeneracy conditions (numerically checked) -/
def rubi4112r33xNondeg : CRule where
  id := "integration.rubi_4_1_1_2_r33_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .gt (.int 0) (.var "p")]
  priority := 13010
  description := "RUBI 4.1.1.2 #33"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:33" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#33"

/-- integration.rubi_4_1_2_1_r40 with non-degeneracy conditions (numerically checked) -/
def rubi4121r40Nondeg : CRule where
  id := "integration.rubi_4_1_2_1_r40_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19609
  description := "RUBI 4.1.2.1 #40"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:40" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#40"

/-- integration.rubi_4_1_2_1_r42 with non-degeneracy conditions (numerically checked) -/
def rubi4121r42Nondeg : CRule where
  id := "integration.rubi_4_1_2_1_r42_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:42"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19099
  description := "RUBI 4.1.2.1 #42"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:42" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#42"

/-- integration.rubi_4_1_2_1_r90 with non-degeneracy conditions (numerically checked) -/
def rubi4121r90Nondeg : CRule where
  id := "integration.rubi_4_1_2_1_r90_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .or (.gt (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.eq (.var "a") (.int 0))]
  priority := 13111
  description := "RUBI 4.1.2.1 #90"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:90" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#90"

/-- integration.rubi_4_1_2_2_r38 with non-degeneracy conditions (numerically checked) -/
def rubi4122r38Nondeg : CRule where
  id := "integration.rubi_4_1_2_2_r38_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "f")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.pow (.var "g") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "f")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 12802
  description := "RUBI 4.1.2.2 #38"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:38" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#38"

/-- integration.rubi_4_1_2_3_r8 with non-degeneracy conditions (numerically checked) -/
def rubi4123r8Nondeg : CRule where
  id := "integration.rubi_4_1_2_3_r8_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0))]
  priority := 13796
  description := "RUBI 4.1.2.3 #8"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#8"

/-- integration.rubi_4_1_3_1_r5 with non-degeneracy conditions (numerically checked) -/
def rubi4131r5Nondeg : CRule where
  id := "integration.rubi_4_1_3_1_r5_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0),
    .ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13113
  description := "RUBI 4.1.3.1 #5"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):5" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#5"

/-- integration.rubi_4_1_5_r17 with non-degeneracy conditions (numerically checked) -/
def rubi415r17Nondeg : CRule where
  id := "integration.rubi_4_1_5_r17_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .int (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "n") (.int (-1)),
    .or (.ge (.int 0) (.var "n")) (.ge (.int 1) (.var "m")),
    .ne (.var "d") (.int 0)]
  priority := 19611
  description := "RUBI 4.1.5 #17"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:17" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#17"

/-- integration.rubi_4_1_5_r18 with non-degeneracy conditions (numerically checked) -/
def rubi415r18Nondeg : CRule where
  id := "integration.rubi_4_1_5_r18_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .int (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "n") (.int (-1)),
    .or (.ge (.int 0) (.var "n")) (.ge (.int 1) (.var "m")),
    .ne (.var "d") (.int 0)]
  priority := 19355
  description := "RUBI 4.1.5 #18"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:18" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#18"

end

section
open OSR OSR.Calculus Filter Topology

abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.v (s : String) : Expr := .var s

abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.mul (a b : Expr) : Expr := .app2 .mul a b

abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.add (a b : Expr) : Expr := .app2 .add a b

end

end OSR.Toolkit

namespace OSR.FinalRadicalChart

section
open Filter Topology

/-- The two-root coordinate and the three residual denominators used by the sine rules. -/
theorem double_chart {a b c d e f t : ℝ} (hab : a^2=b^2) (hbc : b*c-a*d≠0)
    (hcd : c^2-d^2≠0) (hp : 0<radicand a b (e+f*t)) (hq : 0<radicand c d (e+f*t)) :
    let θ := e+f*t
    let S := Real.sqrt (radicand a b θ)
    let T := Real.sqrt (radicand c d θ)
    let U := coordinate a b θ * T⁻¹
    b ≠ 0 ∧ a ≠ 0 ∧ b*c+a*d ≠ 0 ∧
    (b+d*U^2)*T^2 = b*c+a*d ∧
    (2*b^2-(a*c-b*d)*U^2)*b*T^2 = a*S^2*(b*c+a*d) ∧
    HasDerivAt (fun x => coordinate a b (e+f*x)*(Real.sqrt (radicand c d (e+f*x)))⁻¹)
      (-(f*S*(b*c+a*d)/(2*b*T^3))) t := by
  let θ := e+f*t
  let S := Real.sqrt (radicand a b θ)
  let T := Real.sqrt (radicand c d θ)
  let V := coordinate a b θ
  let U := V*T⁻¹
  have sn : S≠0 := (Real.sqrt_pos.mpr hp).ne'
  have tn : T≠0 := (Real.sqrt_pos.mpr hq).ne'
  have ss : S^2=a+b*Real.sin θ := Real.sq_sqrt hp.le
  have tt : T^2=c+d*Real.sin θ := Real.sq_sqrt hq.le
  have bn : b≠0 := by
    intro hz
    have az : a=0 := by nlinarith [hab]
    exact hbc (by simp [hz,az])
  have an : a≠0 := by intro hz; apply bn; nlinarith [hab]
  have nondeg : b*c+a*d≠0 := by
    intro hz
    apply hcd
    apply (mul_eq_zero.mp (show b^2*(c^2-d^2)=0 by
      linear_combination (b*c-a*d)*hz+d^2*hab)).resolve_left (pow_ne_zero _ bn)
  obtain ⟨vv,dV⟩ := chart (f:=f) (t:=t) (e:=e) hab hp
  change V^2=a-b*Real.sin θ at vv
  change b≠0 ∧ a≠0 ∧ b*c+a*d≠0 ∧ (b+d*U^2)*T^2 = _ ∧
    (2*b^2-(a*c-b*d)*U^2)*b*T^2 = _ ∧ _
  refine ⟨bn,an,nondeg,?_,?_,?_⟩
  · dsimp only [U]
    field_simp [tn]
    clear * - tt vv
    grobner
  · dsimp only [U]
    field_simp [tn]
    clear * - hab tt vv ss
    grobner
  · have dt := ((hasDerivAt_id' t).const_mul f).const_add e
    have dsin := ((Real.hasDerivAt_sin θ).comp t dt).const_mul d
    have ds := (dsin.const_add c).sqrt hq.ne'
    apply (dV.mul (ds.inv tn)).congr_deriv
    change -(f*S/2)*T⁻¹+V*(-(d*(Real.cos θ*(f*1))/(2*T))/T^2) = -(f*S*(b*c+a*d)/(2*b*T^3))
    have vcos : V*S=b*Real.cos θ := by change b*Real.cos θ*S⁻¹*S = _; field_simp [sn]
    have trig := Real.sin_sq_add_cos_sq θ
    field_simp [tn,bn,sn]
    apply mul_left_cancel₀ sn
    clear * - vcos trig tt ss hab
    grobner

end

end OSR.FinalRadicalChart

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def lp43ElementaryWitnesses_AdmitsNonzero (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds .real env) ∧ (∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r.body) ∧
  eval .real (Function.update env "x" t) r.body ≠ 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.2 #24 -/
def rubi4112r24 : CRule where
  id := "integration.rubi_4_1_1_2_r24"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m")),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))]
  priority := 203893
  description := "RUBI 4.1.1.2 #24"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:24" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#24"

end

section
open OSR OSR.Calculus Filter Topology

def lp40ElementaryExamples_Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule)
    (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I env) ∧ ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp43PhaseShift_necessary (I : Interp K) (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) Rubi.S4_1_1_1.rule5.result ↔ env "d" ≠ 0 := by
  simp [Rubi.S4_1_1_1.rule5,Defined,eval,toInt_neg_one]

theorem source_domain (I : Interp K) [CharZero K] (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) Rubi.S4_1_1_1.rule5.body := by
  simp [Rubi.S4_1_1_1.rule5, Defined, eval, toInt_neg_one]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem r4101c7_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_1.rule7.conditions ++ extra) Rubi.S4_1_0_1.rule7.body Rubi.S4_1_0_1.rule7.result Rubi.S4_1_0_1.rule7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_1.rule7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_1.rule7.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_1.rule7.body Rubi.S4_1_0_1.rule7.result Rubi.S4_1_0_1.rule7.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_1.rule7, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4101c8_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_1.rule8.conditions ++ extra) Rubi.S4_1_0_1.rule8.body Rubi.S4_1_0_1.rule8.result Rubi.S4_1_0_1.rule8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_1.rule8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_1.rule8.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_1.rule8.body Rubi.S4_1_0_1.rule8.result Rubi.S4_1_0_1.rule8.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_1.rule8, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4101c9_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_1.rule9.conditions ++ extra) Rubi.S4_1_0_1.rule9.body Rubi.S4_1_0_1.rule9.result Rubi.S4_1_0_1.rule9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_1.rule9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_1.rule9.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_1.rule9.body Rubi.S4_1_0_1.rule9.result Rubi.S4_1_0_1.rule9.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_1.rule9, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4101c10_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_1.rule10.conditions ++ extra) Rubi.S4_1_0_1.rule10.body Rubi.S4_1_0_1.rule10.result Rubi.S4_1_0_1.rule10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_1.rule10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_1.rule10.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_1.rule10.body Rubi.S4_1_0_1.rule10.result Rubi.S4_1_0_1.rule10.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_1.rule10, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4102c11_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_2.rule11.conditions ++ extra) Rubi.S4_1_0_2.rule11.body Rubi.S4_1_0_2.rule11.result Rubi.S4_1_0_2.rule11.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_2.rule11.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_2.rule11.body) :
    env "b" ≠ 0 ∨ env "n" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_2.rule11.body Rubi.S4_1_0_2.rule11.result Rubi.S4_1_0_2.rule11.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [Rubi.S4_1_0_2.rule11, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h

theorem r4102c24_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_2.rule24.conditions ++ extra) Rubi.S4_1_0_2.rule24.body Rubi.S4_1_0_2.rule24.result Rubi.S4_1_0_2.rule24.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_2.rule24.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_2.rule24.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_2.rule24.body Rubi.S4_1_0_2.rule24.result Rubi.S4_1_0_2.rule24.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_2.rule24, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4102c25_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_2.rule25.conditions ++ extra) Rubi.S4_1_0_2.rule25.body Rubi.S4_1_0_2.rule25.result Rubi.S4_1_0_2.rule25.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_2.rule25.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_2.rule25.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_2.rule25.body Rubi.S4_1_0_2.rule25.result Rubi.S4_1_0_2.rule25.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_2.rule25, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4103c7_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_3.rule7.conditions ++ extra) Rubi.S4_1_0_3.rule7.body Rubi.S4_1_0_3.rule7.result Rubi.S4_1_0_3.rule7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_3.rule7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_3.rule7.body) :
    env "b" ≠ 0 ∨ env "n" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_3.rule7.body Rubi.S4_1_0_3.rule7.result Rubi.S4_1_0_3.rule7.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [Rubi.S4_1_0_3.rule7, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h

theorem r4103c8_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_3.rule8.conditions ++ extra) Rubi.S4_1_0_3.rule8.body Rubi.S4_1_0_3.rule8.result Rubi.S4_1_0_3.rule8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_3.rule8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_3.rule8.body) :
    env "a" ≠ 0 ∨ env "m" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_3.rule8.body Rubi.S4_1_0_3.rule8.result Rubi.S4_1_0_3.rule8.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [Rubi.S4_1_0_3.rule8, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h

theorem r4103c9_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_3.rule9.conditions ++ extra) Rubi.S4_1_0_3.rule9.body Rubi.S4_1_0_3.rule9.result Rubi.S4_1_0_3.rule9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_3.rule9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_3.rule9.body) :
    env "b" ≠ 0 ∨ env "n" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_3.rule9.body Rubi.S4_1_0_3.rule9.result Rubi.S4_1_0_3.rule9.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [Rubi.S4_1_0_3.rule9, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h

theorem r4103c10_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_3.rule10.conditions ++ extra) Rubi.S4_1_0_3.rule10.body Rubi.S4_1_0_3.rule10.result Rubi.S4_1_0_3.rule10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_3.rule10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_3.rule10.body) :
    env "a" ≠ 0 ∨ env "m" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_1_0_3.rule10.body Rubi.S4_1_0_3.rule10.result Rubi.S4_1_0_3.rule10.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [Rubi.S4_1_0_3.rule10, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h

theorem r4511c20_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_1_1.rule20.conditions ++ extra) Rubi.S4_5_1_1.rule20.body Rubi.S4_5_1_1.rule20.result Rubi.S4_5_1_1.rule20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_1_1.rule20.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_5_1_1.rule20.body) :
    env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_5_1_1.rule20.body Rubi.S4_5_1_1.rule20.result Rubi.S4_5_1_1.rule20.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_5_1_1.rule20, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- The residual has a literal 3/2 exponent for every environment. -/
theorem r4142c34_residual_undefined (env:String → ℝ) (t:ℝ) :
    ¬ Defined Interp.real (Function.update env "x" t) Rubi.S4_1_4_2.rule34.integrals[0]!.2 := by
  norm_num [Rubi.S4_1_4_2.rule34,Defined,eval,Interp.real,intValue_real_three_halves_eq_none,div_eq_mul_inv]

theorem r4113c23_sine_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_1_3.rule23.conditions++extra)
      Rubi.S4_1_1_3.rule23.body Rubi.S4_1_1_3.rule23.result Rubi.S4_1_1_3.rule23.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_1_3.rule23.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) Rubi.S4_1_1_3.rule23.body) :
    Real.sin (env "e"+env "f"*t)≠0 := by
  have H := ((valid env gs t hs).1 _ (show Rubi.S4_1_1_3.rule23.integrals[0]! ∈ Rubi.S4_1_1_3.rule23.integrals by simp [Rubi.S4_1_1_3.rule23])).self_of_nhds
  norm_num [Rubi.S4_1_1_3.rule23,Defined,eval,Interp.real] at H
  tauto

end

section
open OSR OSR.Calculus Filter Topology

theorem residual_sum (a b g s c w:ℝ) (h:a^2-b^2≠0)
    (hs:s≠0) (hc:c≠0) (hv:a+b*s≠0) (circle:s^2+c^2=1) :
    a*(a^2-b^2)⁻¹*(w*(g*(s/c))*(g*(s/c))*(s^2)⁻¹) -
    b*g*(a^2-b^2)⁻¹*(w*(g*(s/c))*c⁻¹) -
    a^2*g^2*(a^2-b^2)⁻¹*(w*(a+b*s)⁻¹)
    = w*(g*(s/c))*(g*(s/c))*(a+b*s)⁻¹ := by
  field_simp
  grobner

/-- RUBI 4.1.2.1 #88 -/
def rubi4121r88 : CRule where
  id := "integration.rubi_4_1_2_1_r88"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:88"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int (-1)),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))]
  priority := 18609
  description := "RUBI 4.1.2.1 #88"
  provenance := Statements.Helpers.integrationRec193_migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:88" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#88"

/-- RUBI 4.1.2.2 #3 -/
def rubi4122r3 : CRule where
  id := "integration.rubi_4_1_2_2_r3"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "d", "e", "f", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "n"),
    .or (.or (.gt (.var "n") (.int 0)) (.ge (.app2 .mul (.int (-1)) (.var "n")) (.var "p"))) (.gt (.var "n") (.int 0)),
    .or (.or (.gt (.var "n") (.int 0)) (.ge (.app2 .mul (.int (-1)) (.var "n")) (.var "p"))) (.ge (.app2 .mul (.int (-1)) (.var "p")) (.var "n")),
    .or (.or (.gt (.var "n") (.int 0)) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-1)) (.int 3))) (.app2 .mul (.int (-1)) (.var "n")))) (.gt (.var "n") (.int 0)),
    .or (.or (.gt (.var "n") (.int 0)) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-1)) (.int 3))) (.app2 .mul (.int (-1)) (.var "n")))) (.ge (.app2 .mul (.int (-1)) (.var "p")) (.var "n"))]
  priority := 18624
  description := "RUBI 4.1.2.2 #3"
  provenance := Statements.Helpers.integrationRec193_migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:3" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#3"

/-- RUBI 4.1.12 #83 -/
def rubi4112r83 : CRule where
  id := "integration.rubi_4_1_12_r83"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "p", "m", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1))]
  priority := 1070
  description := "RUBI 4.1.12 #83"
  provenance := Statements.Helpers.integrationRec3_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:83" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#83"

/-- RUBI 4.1.12 #84 -/
def rubi4112r84 : CRule where
  id := "integration.rubi_4_1_12_r84"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:84"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "p", "m", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1))]
  priority := 1080
  description := "RUBI 4.1.12 #84"
  provenance := Statements.Helpers.integrationRec3_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:84" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#84"

def lp42ElementaryWitnesses_Admits (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds .real env) ∧ ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r.body

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- Necessary for every admitted point under any parameter-only repair. -/
theorem r4122c69_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (Rubi.S4_1_2_2.rule69.conditions ++ extra) Rubi.S4_1_2_2.rule69.body Rubi.S4_1_2_2.rule69.result Rubi.S4_1_2_2.rule69.integrals)
    (env : String → ℝ) (guards : ∀ g ∈ Rubi.S4_1_2_2.rule69.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_2_2.rule69.body) :
    env "a" ≠ 0 ∧ env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result_defined .real Rubi.S4_1_2_2.rule69.body Rubi.S4_1_2_2.rule69.result (Rubi.S4_1_2_2.rule69.integrals[0]!).2 (Rubi.S4_1_2_2.rule69.integrals[1]!).2
    (Rubi.S4_1_2_2.rule69.conditions ++ extra) valid env guards t source
  norm_num [Rubi.S4_1_2_2.rule69,Defined,eval,Interp.real,recEnv] at h
  tauto

end

section
open Calculus

/-- RUBI 4.1.2.3, Statements.Helpers.integrationRecovered_source rule 21 (OSR legacy ID). -/
def rubi_4_1_2_3_r21 : CRule where
  id := "integration.source_4_1_2_3_r21"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:21"
  x := "x"
  shape := .antiderivRec
  body := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2))
    (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2))) (Statements.Helpers.integrationRecovered_pow (.app1
    .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))) (Statements.Helpers.integrationRecovered_z (-1))))
  result := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x"))))))
    (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2))) (Statements.Helpers.integrationRecovered_pow
    (.app1 .cos (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))) (Statements.Helpers.integrationRecovered_z (-1)))) (Statements.Helpers.integrationRecovered_v "osrIntegral1"))
  integrals := [("osrIntegral1", (.app1 .cot (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.ne (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_v "c")) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_v "a")) (Statements.Helpers.integrationRecovered_v "d"))) (Statements.Helpers.integrationRecovered_z 0)), (.eq (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_pow
    (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_z 2)))) (Statements.Helpers.integrationRecovered_z 0)), (.eq (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1))
    (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "d") (Statements.Helpers.integrationRecovered_z 2)))) (Statements.Helpers.integrationRecovered_z 0))]
  priority := 103490
  description := "RUBI 4.1.2.3, source rule 21 (OSR legacy ID)"
  provenance := Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:21"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#21" "4.16.1"

end

section
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary : Cond := .eq (.var "f") (.int 0)

def _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular : Cond := .ne (.app1 .cos (.var "e")) (.int 0)

end

end OSR.Toolkit
