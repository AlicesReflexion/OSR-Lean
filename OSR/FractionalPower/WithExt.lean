module

public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics

@[expose] public section

/-!
# The power toolkit for rules with heads

`CRule.HoldsFX` reads a rule in `Interp.real.withExt E` and `Interp.complex.withExt E`.  The
powers there are those of `Interp.real` and `Interp.complex`, so the properties in `PowerCalc`
carry over, and a proof written from `PowerCalc` also serves rules that use heads.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

theorem PowerCalc.realWith (E : Ext ℝ) :
    PowerCalc (Interp.real.withExt E) (PowerExt.realWith E) :=
  ⟨PowerCalc.real.ne_zero, PowerCalc.real.int_defined, PowerCalc.real.shift_defined,
    PowerCalc.real.pow_add_int, PowerCalc.real.pow_int, PowerCalc.real.deriv,
    PowerCalc.real.defined_nhds⟩

theorem PowerCalc.complexWith (E : Ext ℂ) :
    PowerCalc (Interp.complex.withExt E) (PowerExt.complexWith E) :=
  ⟨PowerCalc.complex.ne_zero, PowerCalc.complex.int_defined, PowerCalc.complex.shift_defined,
    PowerCalc.complex.pow_add_int, PowerCalc.complex.pow_int, PowerCalc.complex.deriv,
    PowerCalc.complex.defined_nhds⟩

/-! ### Refuting a rule in an interpretation with heads -/

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x : String}
  {cs : List Cond} {F G : Expr}

/-- A rule fails where its integrand is defined near `t` and its result is not defined at `t`. -/
theorem not_antiderivHoldsUnderF_result (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F)
    (hG : ¬ DefinedF I P (Function.update env x t) G) : ¬ AntiderivHoldsUnderF I P x cs F G :=
  fun h => hG (h env hc t hF).1.self_of_nhds

/-- The same for a rule with one residual integral `n`, whatever antiderivative it takes. -/
theorem not_antiderivRecHoldsF_result {n : String} {e : Expr} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F)
    (hG : ∀ Φ : String → 𝕜 → 𝕜, ¬ DefinedF I P (recEnv env [n] Φ x t) G) :
    ¬ AntiderivRecHoldsF I P x cs F G [(n, e)] := fun h => by
  refine hG _ (((h env hc t hF).2 (fun _ v => v * evalF I P (Function.update env x t) e) ?_).1
    |>.self_of_nhds)
  simpa using (hasDerivAt_id t).mul_const (evalF I P (Function.update env x t) e)

end OSR.FractionalPower
