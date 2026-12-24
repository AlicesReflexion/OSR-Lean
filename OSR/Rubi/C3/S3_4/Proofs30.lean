module

public import OSR.Rubi.C3.S3_4.Stated
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 3.4: rules with a locally constant factor
-/

namespace OSR.Rubi.S3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule11_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals :=
  L.monomial_rule' "f" "m" [] (by decide) (.of_ratio L "n" (by decide))

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rule11_holdsF Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rule11_holdsF Laws.complex

theorem rule14_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals :=
  L.monomial_rule' "f" "m" [] (by decide) (.of_nint L A "n" (by decide))

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rule14_holdsF Laws.real AllPowers.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rule14_holdsF Laws.complex AllPowers.complex

end OSR.Rubi.S3_4
