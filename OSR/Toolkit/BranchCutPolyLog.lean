module

public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.PolyLog

@[expose] public section
noncomputable section

/-! Polylogarithms off the branch cut of the logarithm. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
local instance memDecidable (a : Expr) (es : List Expr) : Decidable (a ∈ es) :=
  @List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq inferInstance a es
variable {E : Ext ℂ}
variable {env : String → ℂ}
variable {x : String} {cs : List Cond} {F G : Expr} {es : List Expr}
  {ints : List (String × Expr)}

theorem PolyLogCalc.offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.polyLog]) :
    PolyLogCalc (offLog E) Heads.complexPolyLog Heads.polyLogPlane :=
  let L := PolyLogCalc.complex hE
  ⟨L.head, L.dom, L.deriv, L.zero, L.one⟩

/-- `PolyLog[s, 1 - z]` is off its cut where `ln(z)` is. -/
theorem one_sub_mem_polyLogPlane {E : Ext ℂ} (z : ℂ) (h : (offLog E).lnDefined z) :
    1 - z ∈ Heads.polyLogPlane := by
  have h : z ∈ Complex.slitPlane := h
  rcases Complex.mem_slitPlane_iff.1 h with h | h
  · exact .inr (by simpa using h)
  · exact .inl (by simpa using h)

end

section
open Filter Topology
open OSR.FractionalPower OSR.Calculus

/-- What the rules for `PolyLog[2, 1 - u]` ask of `ln`. -/
theorem ln_offLog_polyLog {E : Ext ℂ} (z : ℂ) (h : (offLog E).lnDefined z) :
    z ≠ 0 ∧ 1 - z ∈ Heads.polyLogPlane ∧ HasDerivAt (offLog E).ln z⁻¹ z :=
  ⟨Complex.slitPlane_ne_zero h, one_sub_mem_polyLogPlane z h, (LogCalc.offLog E).ln z h⟩

end

end OSR.Toolkit
