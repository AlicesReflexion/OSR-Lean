module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_1_1_4.Proofs2
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem listRule28_source_real : listRule28_source.Holds .real := by
  apply Toolkit.substitution_chain_rule listRule28_source.body (listRule28_source.integrals[0]!).2 (listRule28_source.substs[0]!).2 (Toolkit.lp37Algebra_coefficient listRule28_source.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show listRule28_source.conditions[0]! ∈ listRule28_source.conditions by simp [listRule28_source])
  normalise [listRule28_source,Toolkit.lp37Algebra_coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let h := env "h"
  let A := a+b*t
  let C := c+d*t
  let E := e+f*t
  let G := g+h*t
  let U := √C
  have nzA : A≠0 := source.2.1.1.1.self_of_nhds
  have hC : 0<C := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.1.1.2.self_of_nhds))
  have hE : 0<E := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.1.2.self_of_nhds))
  have hG : 0<G := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have nzD : d≠0 := by dsimp [d]; tauto
  let P (u:ℝ) := b*c-a*d-b*u^2
  let Q (u:ℝ) := (d*e-c*f)*d⁻¹ + f*u^2*d⁻¹
  let R (u:ℝ) := (d*g-c*h)*d⁻¹ + h*u^2*d⁻¹
  have sq : U^2=C := Real.sq_sqrt hC.le
  have pu : P U = -d*A := by dsimp [P]; rw [sq]; dsimp [A,C]; ring
  have qu : Q U = E := by dsimp [Q]; rw [sq]; dsimp [E,C]; field_simp [nzD]; ring
  have ru : R U = G := by dsimp [R]; rw [sq]; dsimp [G,C]; field_simp [nzD]; ring
  have pn := Toolkit.openNonzero (f:=P) (t:=U) (by dsimp [P]; fun_prop) (pu ▸ mul_ne_zero (neg_ne_zero.mpr nzD) nzA)
  have qn := Toolkit.openPositive (f:=Q) (t:=U) (by dsimp [Q]; fun_prop) (qu ▸ hE)
  have rn := Toolkit.openPositive (f:=R) (t:=U) (by dsimp [R]; fun_prop) (ru ▸ hG)
  have du := (Toolkit.hasDerivAt_real_linear c d t).sqrt hC.ne'
  refine ⟨?_,?_,_,du,?_⟩
  · exact source.1.1.1
  · exact ⟨⟨⟨nzD,qn.mono (fun _ p => p.le)⟩,nzD,rn.mono (fun _ p => p.le)⟩,
      ⟨pn,qn.mono (fun _ p => (Real.sqrt_pos.mpr p).ne')⟩,rn.mono (fun _ p => (Real.sqrt_pos.mpr p).ne')⟩
  · change (√G)⁻¹*((√E)⁻¹*(U⁻¹*A⁻¹)) = -(2*((√(R U))⁻¹*((√(Q U))⁻¹*(P U)⁻¹))*(d/(2*U)))
    rw [pu,qu,ru]
    have nu : U ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    field_simp [nzD,nzA,nu,(Real.sqrt_pos.mpr hE).ne',(Real.sqrt_pos.mpr hG).ne']

end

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

/-- 1.1.1.4 #32 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule32_fractional_counterexample_real : ¬listRule32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule32 h (by simp [listRule32, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [listRule32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule32, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule32] at hΦ

/-- 1.1.1.4 #37 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule37_fractional_counterexample_real : ¬listRule37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule37 h (by simp [listRule37, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [listRule37])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule37, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule37] at hΦ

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

/-- 1.1.1.4 #31 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule31_fractional_counterexample_real : ¬listRule31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined listRule31 h
    (by simp [listRule31, List.lookup])
    (fun s => 1)
    (by real_defined [listRule31, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule31, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational,
        Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
  real_defined [listRule31, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational,
    Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #40: rewriting as the same integral. -/
theorem rubi1114r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule40.conditions
      listRule40.body listRule40.result
      listRule40.integrals := by
  intro env hcs t hF
  simp [listRule40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule40_fractional_real : listRule40.HoldsF .real :=
  rubi1114r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule40_fractional_complex : listRule40.HoldsF .complex :=
  rubi1114r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #42: rewriting as the same integral. -/
theorem rubi1114r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule42.conditions
      listRule42.body listRule42.result
      listRule42.integrals := by
  intro env _ t hF
  simp [listRule42, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule42_fractional_real : listRule42.HoldsF .real :=
  rubi1114r42_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule42_fractional_complex : listRule42.HoldsF .complex :=
  rubi1114r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1114r32` with the conditions `m + 1 ≠ 0`, `b c - a d ≠ 0`, `b e - a f ≠ 0` and `b g - a h
≠ 0`. -/
def listRule32_nondegenerate : CRule :=
  { listRule32 with
    id := listRule32.id ++ "_nondegenerate"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .ge (.int (-2)) (.var "m")] ++ [.ne (.app2 .add (.var "m") (.int
      1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1))
      (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var
      "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "h")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #32: raising `m` by 1. -/
theorem rubi1114r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" listRule32_nondegenerate.conditions
      listRule32_nondegenerate.body
        listRule32_nondegenerate.result
      listRule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule32_nondegenerate, listRule32, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W2 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : b * c + -(a * d) = w2 at *
  generalize hw3 : b * e + -(a * f) = w3 at *
  generalize hw4 : b * g + -(a * h) = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  grind

theorem listRule32_nondegenerate_fractional_real : listRule32_nondegenerate.HoldsF .real
  :=
  rubi1114r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem listRule32_nondegenerate_fractional_complex : listRule32_nondegenerate.HoldsF
  .complex :=
  rubi1114r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

end OSR.Rubi.S1_1_1_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_4.listRule39_fractional_real : OSR.Rubi.S1_1_1_4.listRule39.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_4.rule41) rfl []
    (by simp [OSR.Rubi.S1_1_1_4.listRule39, OSR.Rubi.S1_1_1_4.rule41]) (by simp)
    OSR.Rubi.S1_1_1_4.rule41_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule41_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule41.conditions listRule41.body listRule41.result listRule41.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule41, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := g + h * x) (e := (k1 : 𝕜)) (r := (g + h
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (g + h * x) ^ (k1 - 1) = (g + h * x) ^ k1 * (g + h
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := g + h * x) (e := (k1 : 𝕜) + -1 * 1) (r := (g + h * x) ^ k1 * (g + h
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨⟨hp2.1, H9⟩, H10⟩, hp3.1⟩, ⟨⟨H8, H9⟩, H10⟩, hp3.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : g + h * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow (e + f * x) p = X3 at *
  generalize (g + h * x) ^ k1 = X4 at *
  generalize eD1 : g + h * x = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule41_fractional_real : listRule41.HoldsF .real := listRule41_linear Laws.real

theorem listRule41_fractional_complex : listRule41.HoldsF .complex := listRule41_linear Laws.complex

theorem listRule35_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule35.conditions listRule35.body listRule35.result listRule35.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [listRule35, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.radicand_linear (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨H, ⟨_, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hr2 : e + f * x ≠ 0 := L.radicand_linear (a := e) (b := f) (f := fun y => e + f * y)
      (hN.mono fun y hy => by
      obtain ⟨_, ⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3
  have hr3 : g + h₀ * x ≠ 0 := L.radicand_linear (a := g) (b := h₀) (f := fun y => g + h₀ * y)
      (hN.mono fun y hy => by
      obtain ⟨_, ⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hn1 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H5 hr1)) ((L.root_ne H6 hr2))) ((L.root_ne H7 hr3))
  have hn2 : a + b * x ≠ 0 := fun h => H8 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn3 : (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne H5 hr1)) ((L.root_ne H6 hr2))) ((L.root_ne H7 hr3))) (hn2)
  refine ⟨⟨⟨⟨⟨H5, H6⟩, H7⟩, hn1⟩, ⟨⟨H5, H6⟩, H7⟩, hn3⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H5 hr1)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H6 hr2)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H7 hr3)
  have hn4 : a + b * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule35_fractional_real : listRule35.HoldsF .real := listRule35_linear NearLaws.real

theorem listRule35_fractional_complex : listRule35.HoldsF .complex := listRule35_linear NearLaws.complex

/-- RUBI 1.1.1.4 #38, with b c - a d ≠ 0. -/
def listRule38_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_4_r38_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "p", "g", "h", "q", "a", "b", "c", "d"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int 1) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 200343
  description := "RUBI 1.1.1.4 #38"
  provenance := OSR.Rubi.Stated.Common.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#38"

theorem listRule38_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule38_nondegenerate.conditions listRule38_nondegenerate.body listRule38_nondegenerate.result listRule38_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule38_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨Hg1, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := e + f * x) (e := p + -1 * 1) (r := P.pow (e + f * x) p * (e + f
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : a + b * x ≠ 0 := fun h => H10 (by linear_combination (c + d * x) * h)
  have hn2 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * x ≠ 0 := fun h => H10 (by linear_combination (a + b * x) * h)
  have hn4 : c + d * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, H9⟩, hn2⟩, ⟨hp1.1, H9⟩, hn4⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (e + f * x) p = X1 at *
  generalize P.pow (g + h * x) q = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : e + f * x = D2 at *
  generalize eD3 : a + b * x = D3 at *
  generalize eD4 : c + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem listRule38_nondegenerate_fractional_real : listRule38_nondegenerate.HoldsF .real := listRule38_nondegenerate_linear Laws.real

theorem listRule38_nondegenerate_fractional_complex : listRule38_nondegenerate.HoldsF .complex := listRule38_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule33_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule33.conditions listRule33.body listRule33.result
        listRule33.integrals := by
  refine L.reduction_near (derivative% listRule33) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hn1 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn2 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.half_pow (v := e + f * x) (e := 3 * 2⁻¹) (r := I.root (e + f * x) 2 * (e + f
      * x)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : b ^ 2 - 4 * a * 0 ≠ 0 := by
    rw [show b ^ 2 - 4 * a * 0 = b ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn5 : a + b * x ≠ 0 := fun h => E.quadratic a b 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : a + b * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn8 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : c + d * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn11 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn10
          (by linear_combination 1 * h)
  have hn12 : g + h₀ * x ≠ 0 := fun h => hn11 (by linear_combination h)
  have hn13 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2
        * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne H5 hn6)) ((L.root_ne H6 hn9)))
        ((L.root_ne H7 hn3))) ((L.root_ne H8 hn12))
  have hn14 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 = I.root (a + b
        * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H5 hn6)) ((L.root_ne H6 hn9))) ((L.root_ne H8 hn12))
  have hn15 : I.root (c + d * x) 2 * (I.root (e + f * x) 2 * (e + f * x)) * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (I.root (e + f * x) 2 * (e + f * x)) * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (e + f
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne H6 hn9)) ((L.root_ne H7 hn3)))
        ((L.root_ne H8 hn12))) (hn2)
  have hn16 : h₀ * I.root (e + f * x) 2 ≠ 0 := by
    rw [show h₀ * I.root (e + f * x) 2 = h₀ * I.root (e + f * x) 2 by ring]
    exact mul_ne_zero (H4) ((L.root_ne H7 hn3))
  refine ⟨⟨⟨⟨⟨⟨H5, H6⟩, H7⟩, H8⟩, hn13⟩, ⟨H7, ⟨⟨H5, H6⟩, H8⟩, hn14⟩, H5, ⟨⟨H6, Or.inr hp1.1⟩, H8⟩,
      hn15⟩, ⟨⟨⟨⟨⟨⟨⟨H5, H6⟩, H8⟩, H7, hn16⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H3))) (H4)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H3))) (H4)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)⟩, ⟨⟨fun _ => hn6, fun _ => hn9⟩,
      fun _ => hn12⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne H5 hn6)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H6 hn9)
  have hx3 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hx4 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H8 hn12)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H5
  have hs3 := L.root_sq _ H6
  have hs4 := L.root_sq _ H8
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (c + d * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(d * x) + X3 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(f * x) + X1 ^ 2) + f * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem listRule33_fractional_real : listRule33.HoldsF .real := listRule33_reduction Laws.real .real

theorem listRule33_fractional_complex : listRule33.HoldsF .complex :=
    listRule33_reduction Laws.complex .complex

theorem listRule34_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule34.conditions listRule34.body listRule34.result
        listRule34.integrals := by
  refine L.reduction_near (derivative% listRule34) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * ((a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * ((a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H6 hn3)) ((L.root_ne H7 hn6))) ((L.root_ne H8 hn9))
  have hn11 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn12 : f * h₀ * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show f * h₀ * (2 * ((k1 : 𝕜) / 2) + 1) = f * h₀ * ((k1 : 𝕜) + 1) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn11)
  refine ⟨⟨hp3.1, ⟨⟨H6, H7⟩, H8⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, H8⟩, hn12⟩, hn12⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H6 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H7 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H8 hn9)
  have hx4 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn13 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn11 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X3 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * ((k1 : 𝕜) / 2) + 1 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem listRule34_fractional_real : listRule34.HoldsF .real :=
    listRule34_reduction Laws.real .real .real

theorem listRule34_fractional_complex : listRule34.HoldsF .complex :=
    listRule34_reduction Laws.complex .complex .complex

end

end OSR.Rubi.S1_1_1_4
