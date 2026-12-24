module

public import OSR.Rubi.C7.S7_2_2.Proofs
public import OSR.Rubi.C7.S7_2_2.Stated
public import OSR.Toolkit.General

@[expose] public section

/-!
# A rule of section 7.2.2 over ℂ

The reduction holds wherever the integrand is defined, also over ℂ.
-/

namespace OSR.Rubi.S7_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (h1 : InvCalc I) (h2 : CoshCalc I) (h3 : OrdCalc I)
    (h4 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := fun env h =>
  rubi722r5Nondeg_holdsF I P K h1 h2 h3 h4 env (by
    simp [rule5, CondF, DefinedF, evalF] at h
    have n1 := (h4.1 _ h.2.2.1).2.1
    simp [rule5_nondegenerate, CondF, DefinedF, evalF]
    tauto)

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rule5_holdsF _ _ PowerCalc.complex InvCalc.complex CoshCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_two_lt_or_lt_neg_two

end OSR.Rubi.S7_2_2
