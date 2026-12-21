module

public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ScaleSplit

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem raisePower (u : 𝕜) (m : ℤ) (h : m < 0 → u ≠ 0) : u^(m+1) = u^m*u := by
  simpa using addPowers u m 1 h (by omega)

theorem exchange (a b c d y : 𝕜) (hb : b ≠ 0) :
    c + d*y = (c - a*(d*b⁻¹)) + d*b⁻¹*(a+b*y) := by
  field_simp
  ring

theorem affineTransfer_readInv (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).mpr (by simp)

theorem affineTransfer_readNext {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) : I.toInt? (v+1) = some (k+1) :=
  (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp h]; simp)

theorem readPrev {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) : I.toInt? (v + -1) = some (k + -1) :=
  (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp h]; simp)

end

end OSR.Toolkit
