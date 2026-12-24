module

public import OSR.Toolkit.MathlibImports
public import OSR.Heads.Comparison
public import OSR.Heads.Derivative

@[expose] public section
noncomputable section

/-! The predicates "agree" and "differentiable", and the derivative of an unknown function of `x`: what a rule with these heads means in an interpretation. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {t : 𝕜}

/-- `I` reads `osr1#agree[f, g]` as: `f = g` wherever both are defined. -/
def ReadsAgree (I : Interp 𝕜) : Prop :=
  ∀ f g, I.ext.pred ⟨"osr1", "agree"⟩ [f, g] [] ↔ ∀ v, f.dom v → g.dom v → f.val v = g.val v

/-- `I` reads `osr1#differentiable[u]`: `u` is differentiable where it is defined nearby. -/
def ReadsDifferentiable (I : Interp 𝕜) : Prop :=
  ∀ u, I.ext.pred ⟨"osr1", "differentiable"⟩ [u] [] ↔
    ∀ v, (∀ᶠ w in 𝓝 v, u.dom w) → DifferentiableAt 𝕜 u.val v

/-- `I` reads `calculus1#diff[u, t]` as the derivative of `u` at `t`. -/
structure ReadsDerivative (I : Interp 𝕜) : Prop where
  val : ∀ f t, I.ext.bind ⟨"calculus1", "diff"⟩ [f] [t] = deriv f t
  dom : ∀ f t, I.ext.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt 𝕜 f.val t

theorem readsAgree_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.agree ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsAgree (Interp.real.withExt E) :=
  fun f g => hE _ hl _ rfl [f, g] []

theorem readsAgree_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.agree ∈ l)
    (hE : E.Admits HeadSem.complex l) : ReadsAgree (Interp.complex.withExt E) :=
  fun f g => hE _ hl _ rfl [f, g] []

theorem readsDifferentiable_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.differentiable ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsDifferentiable (Interp.real.withExt E) :=
  fun u => hE _ hl _ rfl [u] []

theorem readsDifferentiable_complex {E : Ext ℂ} {l : List HeadSem}
    (hl : Heads.differentiable ∈ l) (hE : E.Admits HeadSem.complex l) :
    ReadsDifferentiable (Interp.complex.withExt E) :=
  fun u => hE _ hl _ rfl [u] []

theorem readsDerivative_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.derivative ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsDerivative (Interp.real.withExt E) :=
  ⟨fun f t => (hE _ hl _ rfl).1 [f] [t], fun f t => (hE _ hl _ rfl).2 [f] [t]⟩

theorem readsDerivative_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.derivative ∈ l)
    (hE : E.Admits HeadSem.complex l) : ReadsDerivative (Interp.complex.withExt E) :=
  ⟨fun f t => (hE _ hl _ rfl).1 [f] [t], fun f t => (hE _ hl _ rfl).2 [f] [t]⟩

end

end OSR.Toolkit
