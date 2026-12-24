module

public import OSR.Toolkit.CosecantReduction

@[expose] public section

/-!
# Radicands with a constant angle

`SineEdge` and `CosecantEdge` say that a radicand `a + b sin (e + f x)` or `a + b csc (e + f x)`
with `f ≠ 0` and `a² ≠ b²` is not 0 where its root is defined nearby.  For `f = 0` the radicand is
constant, and it is enough that this constant is not 0.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem SineEdge.ne_zero_or (W : SineEdge I) (a b e f t : 𝕜) (hf : f ≠ 0 ∨ a + b * I.sin e ≠ 0)
    (hab : a ^ 2 - b ^ 2 ≠ 0) (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * I.sin (e + f * v)) 2) :
    a + b * I.sin (e + f * t) ≠ 0 := by
  by_cases h0 : f = 0
  · rw [h0, zero_mul, add_zero]
    exact hf.resolve_left (not_not_intro h0)
  · exact W.ne_zero a b e f t h0 hab h

theorem CosecantEdge.ne_zero_or (W : CosecantEdge I) (F : FunCalc I) (a b e f t : 𝕜)
    (hf : f ≠ 0 ∨ a * I.sin e + b ≠ 0) (hab : a ^ 2 - b ^ 2 ≠ 0) (hs : I.sin (e + f * t) ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * v)) 2) :
    a + b * I.fn .csc (e + f * t) ≠ 0 := by
  by_cases h0 : f = 0
  · rw [h0, zero_mul, add_zero] at hs ⊢
    intro hz
    rw [F.csc_eq] at hz
    exact hf.resolve_left (not_not_intro h0)
      (by linear_combination I.sin e * hz - b * mul_inv_cancel₀ hs)
  · exact W.ne_zero a b e f t h0 hab hs h

end OSR.FractionalPower
