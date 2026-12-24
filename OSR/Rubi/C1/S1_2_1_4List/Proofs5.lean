module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.4 #105: rewriting as the same integral. -/
theorem rubi1214r105_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule105.conditions
      listRule105.body listRule105.result
      listRule105.integrals := by
  intro env _ t hF
  simp [listRule105, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule105_fractional_real : listRule105.HoldsF .real :=
  rubi1214r105_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule105_fractional_complex : listRule105.HoldsF .complex :=
  rubi1214r105_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.4 #106: rewriting as the same integral. -/
theorem rubi1214r106_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule106.conditions
      listRule106.body listRule106.result
      listRule106.integrals := by
  intro env _ t hF
  simp [listRule106, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule106_fractional_real : listRule106.HoldsF .real :=
  rubi1214r106_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule106_fractional_complex : listRule106.HoldsF .complex :=
  rubi1214r106_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.4 #108: rewriting as the same integral. -/
theorem rubi1214r108_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule108.conditions
      listRule108.body listRule108.result
      listRule108.integrals := by
  intro env _ t hF
  simp [listRule108, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule108_fractional_real : listRule108.HoldsF .real :=
  rubi1214r108_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule108_fractional_complex : listRule108.HoldsF .complex :=
  rubi1214r108_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.4 #109: rewriting as the same integral. -/
theorem rubi1214r109_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule109.conditions
      listRule109.body listRule109.result
      listRule109.integrals := by
  intro env _ t hF
  simp [listRule109, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule109_fractional_real : listRule109.HoldsF .real :=
  rubi1214r109_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule109_fractional_complex : listRule109.HoldsF .complex :=
  rubi1214r109_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

end OSR.Rubi.S1_2_1_4List
