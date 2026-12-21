module

public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1

def finding (n : Nat) (cond : String) : String :=
  s!"generalized: this independently proved derived rule replaces the RUBI conditions with n ∈ ℤ and {cond}. It preserves the pattern, replacement, residual integral and matching constraints of integration.rubi_1_1_3_4_r{n}_nondegenerate, which remains in the catalogue. Unlike integration.rubi_1_1_3_4_r{n}_order_free it keeps the integrality of n, so it also holds when m and p are not integers (extension fractional_powers/1)."

end

end OSR.Toolkit
