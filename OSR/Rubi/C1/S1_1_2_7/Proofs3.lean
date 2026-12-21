module

public import OSR.Calculus
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_7

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem r1127c55_refute [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  let sample := fun s:String => (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · norm_num [rule55,Defined,eval,Cond.Holds,sample,S1_1_2_6.lp45AlgebraWitnesses_castN1,S1_1_2_6.lp45AlgebraWitnesses_cast0,S1_1_2_6.lp45AlgebraWitnesses_cast1,S1_1_2_6.lp45AlgebraWitnesses_cast2,S1_1_2_6.lp45AlgebraWitnesses_cast3,S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [rule55,Defined,eval,Cond.Holds,sample,S1_1_2_6.lp45AlgebraWitnesses_castN1,S1_1_2_6.lp45AlgebraWitnesses_cast0,S1_1_2_6.lp45AlgebraWitnesses_cast1,S1_1_2_6.lp45AlgebraWitnesses_cast2,S1_1_2_6.lp45AlgebraWitnesses_cast3,S1_1_2_6.lp45AlgebraWitnesses_cast4] at *
    all_goals tauto
  · refine ⟨rule55.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [rule55,Defined,eval,Cond.Holds,sample,S1_1_2_6.lp45AlgebraWitnesses_castN1,S1_1_2_6.lp45AlgebraWitnesses_cast0,S1_1_2_6.lp45AlgebraWitnesses_cast1,S1_1_2_6.lp45AlgebraWitnesses_cast2,S1_1_2_6.lp45AlgebraWitnesses_cast3,S1_1_2_6.lp45AlgebraWitnesses_cast4]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule55_counterexample_real : ¬ rule55.Holds .real := r1127c55_refute _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule55_counterexample_complex : ¬ rule55.Holds .complex := r1127c55_refute _

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.2.7 #66 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule58_fractional_counterexample_real : ¬rule58.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule58 h (by simp [rule58, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule58])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule58, h0, h0.ne', pow_pos h0 2])
  real_defined [rule58] at hΦ

/-- 1.1.2.7 #69 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule61_fractional_counterexample_real : ¬rule61.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule61 h (by simp [rule61, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule61])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule61, h0, h0.ne', pow_pos h0 2])
  real_defined [rule61] at hΦ

/-- 1.1.2.7 #73 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule66_fractional_counterexample_real : ¬rule66.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule66 h (by simp [rule66, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [rule66])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule66, h0, h0.ne', pow_pos h0 2])
  real_defined [rule66] at hΦ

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

/-- 1.1.2.7 #68 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule60_fractional_counterexample_real : ¬rule60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule60 h (by simp [rule60, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rule60])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule60, h0, h0.ne', pow_pos h0 2, S1.pow_four v]
      have hn := S1.near_facts h1 h2
      real_near hn)
  real_defined [rule60] at hΦ

/-- 1.1.2.7 #71 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule63_fractional_counterexample_real : ¬rule63.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule63 h (by simp [rule63, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rule63])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule63, h0, h0.ne', pow_pos h0 2, S1.pow_four v]
      have hn := S1.near_facts h1 h2
      real_near hn)
  real_defined [rule63] at hΦ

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

/-- 1.1.2.7 #64 fails over `ℝ` at `n = -2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule56_fractional_counterexample_real : ¬rule56.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesG_rec_integral_defined rule56 h
    (fun s => if s = "n" then -2 else 1)
    (by real_defined [rule56, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule56, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
  real_defined [rule56, substAtF, List.lookup, S1.section1StatedCounterexamplesG_root_one, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats]
    at hΦ

end

end OSR.Rubi.S1_1_2_7
