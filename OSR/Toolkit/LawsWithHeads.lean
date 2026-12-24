module

public import OSR.Toolkit.MathlibImports
public import OSR.FractionalPower.InverseFunctions
public import OSR.HeadSemantics

@[expose] public section
noncomputable section

/-! The laws of logarithms, powers, and inverse functions in an interpretation with heads. (Those of `PowerCalc` are in `OSR/FractionalPower/WithExt.lean`.) -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem LogCalc.realWith (E : Ext ℝ) : LogCalc (Interp.real.withExt E) :=
  ⟨LogCalc.real.ln, LogCalc.real.ln_ne, LogCalc.real.nhds⟩

theorem PowerAlg.realWith (E : Ext ℝ) :
    PowerAlg (Interp.real.withExt E) (PowerExt.realWith E) :=
  ⟨PowerAlg.real.add, PowerAlg.real.mul_int, PowerAlg.real.ne_zero, PowerAlg.real.mul_base,
    PowerAlg.real.const_base⟩

theorem PowerAlg.complexWith (E : Ext ℂ) :
    PowerAlg (Interp.complex.withExt E) (PowerExt.complexWith E) :=
  ⟨PowerAlg.complex.add, PowerAlg.complex.mul_int, PowerAlg.complex.ne_zero,
    PowerAlg.complex.mul_base, PowerAlg.complex.const_base⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {t : 𝕜}

theorem invCalc_realWith (E : Ext ℝ) : InvCalc (Interp.real.withExt E) :=
  ⟨InvCalc.real.root_sq, InvCalc.real.root, InvCalc.real.root_nhds, InvCalc.real.arctanh_ne,
    InvCalc.real.arctanh, InvCalc.real.arctanh_nhds, InvCalc.real.arcsinh_root,
    InvCalc.real.arcsinh, InvCalc.real.arcsinh_nhds, InvCalc.real.arccos_iff,
    InvCalc.real.arcsin_root, InvCalc.real.arcsin, InvCalc.real.arccos, InvCalc.real.arcsin_nhds,
    InvCalc.real.arcsin_ne⟩

theorem invCalc_complexWith (E : Ext ℂ) : InvCalc (Interp.complex.withExt E) :=
  ⟨InvCalc.complex.root_sq, InvCalc.complex.root, InvCalc.complex.root_nhds,
    InvCalc.complex.arctanh_ne, InvCalc.complex.arctanh, InvCalc.complex.arctanh_nhds,
    InvCalc.complex.arcsinh_root, InvCalc.complex.arcsinh, InvCalc.complex.arcsinh_nhds,
    InvCalc.complex.arccos_iff, InvCalc.complex.arcsin_root, InvCalc.complex.arcsin,
    InvCalc.complex.arccos, InvCalc.complex.arcsin_nhds, InvCalc.complex.arcsin_ne⟩

end

end OSR.Toolkit
