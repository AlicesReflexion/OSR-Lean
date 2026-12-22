module

public import OSR.Calculus
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_3

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.3.3 #48 fails over `ℝ` at `a = 0`, `c = 5`, `d = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule54_fractional_counterexample_real : ¬rule54.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule54 h (by simp [rule54, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 5 else if s = "d" then -1 else 1)
    (by real_defined [rule54])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule54, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule54] at hΦ

/-- 1.1.3.3 #49 fails over `ℝ` at `c = -1`, `d = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule55_fractional_counterexample_real : ¬rule55.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule55 h (by simp [rule55, List.lookup])
    (fun s => if s = "c" then -1 else if s = "d" then 4 else 1)
    (by real_defined [rule55])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule55, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule55] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #68: rewriting as the same integral. -/
theorem rubi1123r68_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule56.conditions
      rule56.body rule56.result
      rule56.integrals := by
  intro env hcs t hF
  simp [rule56, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule56_fractional_real : rule56.HoldsF .real :=
  rubi1123r68_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule56_fractional_complex : rule56.HoldsF .complex :=
  rubi1123r68_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_2_3
