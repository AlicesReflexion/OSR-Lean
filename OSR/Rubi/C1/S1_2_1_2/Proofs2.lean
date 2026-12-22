module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus

def rule46_nondegenerate : CRule := {rule46 with
  id := rule46.id ++ "_nondegenerate", conditions := [] ++ [.ne (.var "c") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1212c46Nondeg_proof [CharZero K] (I : Interp K) : AntiderivRecHolds I "x" rule46_nondegenerate.conditions rule46_nondegenerate.body rule46_nondegenerate.result rule46_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "c") ≠ 0 := by
    have H := guards (rule46_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rule46_nondegenerate,rule46,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rule46_nondegenerate,rule46,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule46_nondegenerate,rule46,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule46_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule46_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule46_nondegenerate,rule46,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule46_nondegenerate,rule46,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((((2:K)*(env "c")*(env "d"))+((-1:K)*(env "b")*(env "e")))*(((2:K)*(env "c"))⁻¹)))).add (h2.const_mul (((env "e")*(((2:K)*(env "c"))⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rule46_nondegenerate,rule46,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule46_nondegenerate,rule46,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule46_nondegenerate,rule46,Defined,eval,im,i2,i4]
        field_simp [*]
        ring

theorem rule46_nondegenerate_real : rule46_nondegenerate.Holds .real := r1212c46Nondeg_proof _

theorem rule46_nondegenerate_complex : rule46_nondegenerate.Holds .complex := r1212c46Nondeg_proof _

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.2 #33 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule33_fractional_counterexample_real : ¬rule33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule33 h (by simp [rule33, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [rule33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule33, h0, h0.ne', pow_pos h0 2])
  real_defined [rule33] at hΦ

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
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem r1212c44_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  intro env _ t hF
  simp [rule44, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule44_fractional_real : rule44.HoldsF .real :=
  r1212c44_holdsF Interp.real PowerExt.real

theorem rule44_fractional_complex : rule44.HoldsF .complex :=
  r1212c44_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem r1212c44_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule44.conditions rule44.body rule44.result rule44.integrals :=
      by
  intro env _ t hF
  simp [rule44, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rule44_real : rule44.Holds .real :=
  r1212c44_holds Interp.real

theorem rule44_complex : rule44.Holds .complex :=
  r1212c44_holds Interp.complex

omit [CharZero 𝕜] in
theorem r1212c47_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  intro env _ t hF
  simp [rule47, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule47_fractional_real : rule47.HoldsF .real :=
  r1212c47_holdsF Interp.real PowerExt.real

theorem rule47_fractional_complex : rule47.HoldsF .complex :=
  r1212c47_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem r1212c47_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule47.conditions rule47.body rule47.result rule47.integrals :=
      by
  intro env _ t hF
  simp [rule47, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rule47_real : rule47.Holds .real :=
  r1212c47_holds Interp.real

theorem rule47_complex : rule47.Holds .complex :=
  r1212c47_holds Interp.complex

/-- `rule32` with the conditions `c ≠ 0` and `m + 2 p + 1 ≠ 0`. -/
def rule32_nondegenerate : CRule :=
  { rule32 with
    id := rule32.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "m") (.var "p")),
    .gt (.app2 .add (.var "m") (.var "p")) (.int 0)] ++ [.ne (.var "c") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

/-- Lowering the exponent of the linear factor. -/
theorem r1212c32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
      rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule32_nondegenerate, rule32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, hc, h1⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul ((m + p) * (2 * c * d + -(b * e)) * (c * (m + 2 * p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero (hc) (h1))
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  r1212c32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
  r1212c32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rule33` with the conditions `m + p + 1 ≠ 0` and `2 c d - b e ≠ 0`. -/
def rule33_nondegenerate : CRule :=
  { rule33 with
    id := rule33.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))] ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "p"))
      (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "e")))) (.int 0)] }

/-- Raising the exponent of the linear factor. -/
theorem r1212c33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
      rule33_nondegenerate.result rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, rule33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, h1, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (-(e * ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹))).add
    (hΦ.const_mul (c * (m + 2 * p + 2) * ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + p + 1) * (2 * c * d + -(b * e))) (mul_ne_zero (h1) (h2))
  generalize ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  r1212c33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex :=
  r1212c33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rule34` with the condition `e ≠ 0`. -/
def rule34_nondegenerate : CRule :=
  { rule34 with
    id := rule34.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 0),
    .or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "e") (.int 0)] }

omit [CharZero 𝕜] in
/-- Lowering the exponent of the quadratic. -/
theorem r1212c34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
      rule34_nondegenerate.result rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, rule34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, h1, -, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have he2 := pow_ne_zero 2 he
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + p + 1))⁻¹)).add
    (hΦ.const_mul (-(c * p * (e ^ 2 * (m + p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + p + 1)) (mul_ne_zero (he) (h1))
  generalize (e * (m + p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := e ^ 2 * (m + p + 1)) (mul_ne_zero (pow_ne_zero 2 he) (h1))
  generalize (e ^ 2 * (m + p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k0 = e * k1 := by linear_combination (e * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0
  linear_combination (-(U * W)) * hk1 - e ^ 2 * k1 * (m + 1) * U * W * hDi -
    p * k1 * U * W * e ^ 2 * hQi + p * k1 * U * W * Qi * h0

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  r1212c34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  r1212c34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `Toolkit.r1212c36` with the conditions `e ≠ 0` and `b^2 - 4 a c ≠ 0`. -/
def rule36_nondegenerate : CRule :=
  { Toolkit.r1212c36 with
    id := Toolkit.r1212c36.id ++ "_nondegenerate"
    conditions := Toolkit.r1212c36.conditions ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1))
      (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0)] }

omit [CharZero 𝕜] in
/-- Trading a power of the linear factor for one of the quadratic. -/
theorem r1212c36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions rule36_nondegenerate.body
      rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule36_nondegenerate, Toolkit.r1212c36, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h3, -, -, -, he, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      ((2 * c * d + -(b * e)) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-((2 * c * d + -(b * e)) * (m + 2 * p + 2) *
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := (p + 1) * (b ^ 2 + -(4 * a * c))) (mul_ne_zero (hp) (hd))
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k1 = e * k0 := by linear_combination (e * k0) * hk1 - k1 * hk0
  have hX : (2 * c * d + -(b * e)) * ((b + 2 * c * t) * (d + e * t) -
      2 * e * (a + b * t + c * t ^ 2)) = e * (b ^ 2 + -(4 * a * c)) * (d + e * t) := by
    apply mul_left_cancel₀ he
    linear_combination (-2 * (2 * c * d + -(b * e)) + 4 * c * (d + e * t)) * h0
  clear * - hk0 hk1 hDi hQi h0 he hX
  linear_combination (-(U * W)) * hk0 -
    (2 * c * d + -(b * e)) * (b + 2 * c * t) * k0 * (p + 1) * U * W * hQi -
    k0 * (p + 1) * Di * U * W * hX + ((2 * c * d + -(b * e)) * (b + 2 * c * t) -
    e * (b ^ 2 + -(4 * a * c))) * k0 * (p + 1) * U * W * hDi

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  r1212c36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex :=
  r1212c36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `Toolkit.r1212c37` with the condition `c ≠ 0`. -/
def rule37_nondegenerate : CRule :=
  { Toolkit.r1212c37 with
    id := Toolkit.r1212c37.id ++ "_nondegenerate"
    conditions := Toolkit.r1212c37.conditions ++ [.ne (.var "c") (.int 0)] }

/-- Lowering the exponent of the linear factor by two. -/
theorem r1212c37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rule37_nondegenerate.conditions rule37_nondegenerate.body
      rule37_nondegenerate.result rule37_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule37_nondegenerate, Toolkit.r1212c37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h3, -, -, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e ^ 2 * (m + p) * (c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_two m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1)) (mul_ne_zero (hc) (hp))
  generalize (c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rule37_nondegenerate_fractional_real : rule37_nondegenerate.HoldsF .real :=
  r1212c37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rule37_nondegenerate_fractional_complex : rule37_nondegenerate.HoldsF .complex :=
  r1212c37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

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

end OSR.Rubi.S1_2_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_2.rule34_fractional_complex : OSR.Rubi.S1_2_1_2.rule34.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.rule34, OSR.Rubi.S1_2_1_2.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.rule34_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.rule34_fractional_real : OSR.Rubi.S1_2_1_2.rule34.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.rule34, OSR.Rubi.S1_2_1_2.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.rule34_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.rule37_fractional_complex : OSR.Rubi.S1_2_1_2.rule37.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.rule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.rule37, OSR.Rubi.S1_2_1_2.rule37_nondegenerate, OSR.Toolkit.r1212c37]) (by simp)
    OSR.Rubi.S1_2_1_2.rule37_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.rule37_fractional_real : OSR.Rubi.S1_2_1_2.rule37.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.rule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.rule37, OSR.Rubi.S1_2_1_2.rule37_nondegenerate, OSR.Toolkit.r1212c37]) (by simp)
    OSR.Rubi.S1_2_1_2.rule37_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.rule46_complex : OSR.Rubi.S1_2_1_2.rule46.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_2.rule46_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.rule46, OSR.Rubi.S1_2_1_2.rule46_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.rule46_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_2.rule46_real : OSR.Rubi.S1_2_1_2.rule46.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.rule46_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.rule46, OSR.Rubi.S1_2_1_2.rule46_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.rule46_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule31_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ k1 = (d + e * x) ^ k1 * (b
      * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p * ((d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = ((b * e - c * d + c * e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H4)
  have hp3 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x
      * e⁻¹) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = (b * e - c * d + c * e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hn4 : (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ = ((b * e - c * d + c * e
        * x) ^ k1) / ((e ^ k1) ^ 2) by (generalize e ^ k1 = X4 at *; generalize (b * e - c * d + c * e * x) ^ k1 = X3 at *; field_simp)]
    exact div_ne_zero ((zpow_ne_zero k1 hn2)) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨hp2.1, ⟨⟨H3, H4⟩, hp3.1⟩, hn4⟩, ?_⟩
  have hx2 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  field_simp

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_linear Laws.real

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule28` where the denominators of the result are not zero. -/
def rule28_nondegenerate : CRule := {rule28 with
  id := rule28.id ++ "_nondegenerate"
  conditions := rule28.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule28_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
        rule28_nondegenerate.result rule28_nondegenerate.integrals := by
  refine L.reduction (derivative% rule28_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28_nondegenerate, rule28, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6, H7⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp2 := L.half_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)) 1 H6
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H4 (by linear_combination h)
  have hn3 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hz1 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : (b * e - 2 * c * d) ^ (k1 - 2) = (b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c
      * d) ^ 2)⁻¹ := zpow_shift (n := k1) hn2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * ((b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c
      * d) ^ 2)⁻¹)) (k1 - 2) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz1, hz2])
  have hz3 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.int_pow (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H3)
      (by push_cast; ring) (hz3)
  have hz4 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz5 : (b * e - 2 * c * d) ^ (k1 - 1) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d)⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d)⁻¹)) (k1 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz4, hz5])
  have hz6 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 1) (r := (d + e * x) ^ k1 * (d + e
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz6)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H7 ⊢
  have hn5 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn6 : c * d + -1 * b * e + -1 * c * e * x ≠ 0 := fun h => hn5 (by linear_combination -h)
  have hn7 : c ^ k1 * c⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show c ^ k1 * c⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = (c ^ k1
        * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c
        * x ^ 2) 2) / (c) by (generalize c ^ k1 = X5 at *; generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X2 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H3)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6))))
        (H3)
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H6))⟩, ⟨hp5.1, hp4.1, hp6.1⟩, hn6⟩, ⟨⟨⟨hp3.1,
      ⟨hp4.1, hr1⟩, hn7⟩, hp4.1, mul_ne_zero ((zpow_ne_zero k1 H3)) (inv_ne_zero (H3))⟩,
      fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx3 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize (d + e * x) ^ k1 = X1 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize (b * e - 2 * c * d) ^ k1 = X4 at *
  generalize c ^ k1 = X5 at *
  generalize eD1 : b * e - 2 * c * d = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : c * d + -1 * b * e + -1 * c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
    rule28_nondegenerate_reduction Laws.real

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex :=
    rule28_nondegenerate_reduction Laws.complex

/-- `rule29` where the denominators of the result are not zero. -/
def rule29_nondegenerate : CRule := {rule29 with
  id := rule29.id ++ "_nondegenerate"
  conditions := rule29.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule29_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions rule29_nondegenerate.body
        rule29_nondegenerate.result rule29_nondegenerate.integrals := by
  refine L.reduction (derivative% rule29_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29_nondegenerate, rule29, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, hq2, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H7 (by push_cast; ring)
  have hz1 : (d + e * x) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (b * e - c * d + c * e * x) ^ (-k1 - 2) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b
      * e - c * d + c * e * x) ^ 2)⁻¹ := zpow_shift (n := k1) hn2 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : e ^ (2 * k1 + 4) = (e ^ k1) ^ 2
      * e ^ 4 := zpow_shift (n := k1) H1 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹
      * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e
      * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4) := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * (-k1 - 2) = 2 * k1 + 4 by ring, hz1, hz2, hz3]
  have hp2 := L.half_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := ((-1) * 2
      * (k1 : 𝕜) - 3) / 2) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2
      * (((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b
      * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4))) (-k1 - 2) H7
      (by push_cast; ring) (by rw [hb1])
  have hz4 : e ^ (2 * k1 + 3) = (e ^ k1) ^ 2
      * e ^ 3 := zpow_shift (n := k1) H1 2 3 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜) + 3) (r := (e ^ k1) ^ 2 * e ^ 3) (2
      * k1 + 3) (H1)
      (by push_cast; ring) (hz4)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H5 (by linear_combination h)
  have hn4 : -2 * c * d + b * e ≠ 0 := fun h => hn3 (by linear_combination h)
  have hz5 : (b * e - 2 * c * d) ^ (k1 + 2) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d) ^ 2 := zpow_shift (n := k1) hn3 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := -2 * c * d + b * e) (e := (k1 : 𝕜) + 2) (r := (b * e - 2 * c
      * d) ^ k1 * (b * e - 2 * c * d) ^ 2) (k1 + 2) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz5])
  have hz6 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_shift (n := k1) H1 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp5 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜) + 2) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H1)
      (by push_cast; ring) (hz6)
  have hz7 : (b * e - 2 * c * d) ^ (-k1 - 1) = ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c
      * d)⁻¹ := zpow_shift (n := k1) hn3 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := -2 * c * d + b * e) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - 2
      * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹) (-k1 - 1) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz7])
  have hn5 : -1 * c * d + b * e + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz8 : (b * e - c * d + c * e * x) ^ (-k1 - 1) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b
      * e - c * d + c * e * x)⁻¹ := zpow_shift (n := k1) hn2 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := -1 * c * d + b * e + c * e * x) (e := -1 * (k1 : 𝕜) + -1
      * 1) (r := ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e
      * x)⁻¹) (-k1 - 1) (hn5)
      (by push_cast; ring) (by
      rw [show -1 * c * d + b * e + c * e * x = (b * e - c * d + c * e * x) by ring, hz8])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn7 : (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) ≠ 0 := by
    rw [show (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) = (b * e - 2 * c
        * d) ^ 2 * (b * e - 2 * c * d) ^ k1 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn3) ((zpow_ne_zero k1 hn3)))
        ((L.pow.ne_zero _ _ H6))
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨hp6.1, hp7.1⟩, (L.pow.ne_zero _ _ H6)⟩,
      ⟨⟨⟨⟨hp3.1, hr1⟩, hp4.1, hn7⟩, hp5.1⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation (((e ^ k1) ^ 2 * e ^ 4 * (-((b * e - 2 * c * d) ^ k1 * b * e) + 2 * (b
      * e - 2 * c * d) ^ k1 * c * d + (b * e - c * d + c * e * x) ^ k1 * b * e - (b * e - c
      * d + c * e * x) ^ k1 * c * d + (b * e - c * d + c * e * x) ^ k1 * c * e * x)) / ((b
      * e - 2 * c * d) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * I.root (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d + e * x) ^ 2 * (b * e - 2 * c * d) * (b * e - c
      * d + c * e * x) ^ 2)) hs1 ?_
  have hx1 : (b * e - 2 * c * d) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn3)
  have hx2 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx4 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hx5 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx6 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn9 : b * e - c * d + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (d + e * x) ^ k1 = X1 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X2 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (b * e - 2 * c * d) ^ k1 = X5 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : b * e - 2 * c * d = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : b * e - c * d + c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF .real :=
    rule29_nondegenerate_reduction Laws.real

theorem rule29_nondegenerate_fractional_complex : rule29_nondegenerate.HoldsF .complex :=
    rule29_nondegenerate_reduction Laws.complex

theorem rule30_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.reduction (derivative% rule30) rfl (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : c * (p + 1) ≠ 0 := by
    rw [show c * (p + 1) = c * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn2)
  refine ⟨hp1.1, ⟨⟨hp1.1, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule30_fractional_real : rule30.HoldsF .real := rule30_reduction Laws.real .real

theorem rule30_fractional_complex : rule30.HoldsF .complex := rule30_reduction Laws.complex .complex

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Hg1, -, -, H1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H7⟩, mul_ne_zero (H2) (H1)⟩,
      mul_ne_zero (pow_ne_zero _ (H2)) (H1)⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex

theorem rule38_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.reduction (derivative% rule38) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, H1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp1.1, H7⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (H4) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_reduction Laws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_reduction Laws.complex

/-- `rule39` where the denominators of the result are not zero. -/
def rule39_nondegenerate : CRule := {rule39 with
  id := rule39.id ++ "_nondegenerate"
  conditions := rule39.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule39_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions rule39_nondegenerate.body
        rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  refine L.reduction (derivative% rule39_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule39_nondegenerate, rule39, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, H1, ⟨k1, hi1⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * m + (k1 : 𝕜) + 2 ≠ 0 := fun h => H1 (by linear_combination (1 / 2) * h)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H6 (by linear_combination h)
  have hn4 : (m + (k1 : 𝕜) / 2 + 1) * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show (m + (k1 : 𝕜) / 2 + 1) * (2 * c * d + -1 * b * e) = (-1 / 2) * (2
        * m + (k1 : 𝕜) + 2) * (b * e - 2 * c * d) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨hp4.1, H8⟩, ⟨⟨⟨H7, hp1.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + (k1 : 𝕜) / 2 + 1 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real :=
    rule39_nondegenerate_reduction Laws.real

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex :=
    rule39_nondegenerate_reduction Laws.complex

/-- `rule49` where the denominators of the result are not zero. -/
def rule49_nondegenerate : CRule := {rule49 with
  id := rule49.id ++ "_nondegenerate"
  conditions := rule49.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rule49_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule49_nondegenerate.conditions rule49_nondegenerate.body
        rule49_nondegenerate.result rule49_nondegenerate.integrals := by
  refine L.reduction (derivative% rule49_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule49_nondegenerate, rule49, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : (d + e * x) ^ (k1 + 1) = (d + e * x) ^ k1 * (d + e
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + 1) (r := (d + e * x) ^ k1 * (d + e
      * x)) (k1 + 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + 1 + -1) (r := (d + e
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H6))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : ((k1 : 𝕜) + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = ((k1 : 𝕜) + 1) * (a
        * e ^ 2 - b * d * e + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp2.1, H7⟩, ⟨⟨hp2.1, hn3⟩, hn4⟩, ?_⟩
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize (d + e * x) ^ k1 = X1 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule49_nondegenerate_fractional_real : rule49_nondegenerate.HoldsF .real :=
    rule49_nondegenerate_reduction Laws.real .real

theorem rule49_nondegenerate_fractional_complex : rule49_nondegenerate.HoldsF .complex :=
    rule49_nondegenerate_reduction Laws.complex .complex

theorem rule50_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.reduction (derivative% rule50) rfl (by decide) fun env hc x hF => ?_
  simp only [rule50, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Ho1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : c * (m + -1 * 1) ≠ 0 := by
    rw [show c * (m + -1 * 1) = (m - 1) * c by ring]
    exact mul_ne_zero (hn1) (H3)
  refine ⟨⟨hp3.1, H5⟩, ⟨⟨hp1.1, hn2⟩, H3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + -1 * 1 = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule50_fractional_real : rule50.HoldsF .real := rule50_reduction Laws.real .real

theorem rule50_fractional_complex : rule50.HoldsF .complex := rule50_reduction Laws.complex .complex

/-- `rule51` where the denominators of the result are not zero. -/
def rule51_nondegenerate : CRule := {rule51 with
  id := rule51.id ++ "_nondegenerate"
  conditions := rule51.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rule51_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule51_nondegenerate.conditions rule51_nondegenerate.body
        rule51_nondegenerate.result rule51_nondegenerate.integrals := by
  refine L.reduction (derivative% rule51_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule51_nondegenerate, rule51, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H4 (by linear_combination h)
  have hn3 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d
        * e + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule51_nondegenerate_fractional_real : rule51_nondegenerate.HoldsF .real :=
    rule51_nondegenerate_reduction Laws.real .real

theorem rule51_nondegenerate_fractional_complex : rule51_nondegenerate.HoldsF .complex :=
    rule51_nondegenerate_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_1_2
