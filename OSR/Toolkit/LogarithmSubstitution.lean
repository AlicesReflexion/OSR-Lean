module

public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.ElementaryDerivatives
public import OSR.Toolkit.LawsWithHeads

@[expose] public section

/-!
# The substitution `y = ln(c x ^ n)`

`∫ H(ln(c x ^ n)) / x dx = 1/n (∫ H(y) dy)[y = ln(c x ^ n)]`, for every `H`: the logarithm has the
derivative `n / x` where it is defined, and this is not zero, so it maps a neighborhood of a point to
a neighborhood of its value (`eventually_ln_pow`).  Nothing is asked of `H`; its domain need not be
open.  `holdsFX_ln_real` and `holdsFX_ln_complex` prove the rules of this form.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- What holds at `ln(c x ^ n)` for `x` near `t` holds near `ln(c t ^ n)`. -/
theorem eventually_ln_pow {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (L : LogCalc I) {c n t : 𝕜} (hn : n ≠ 0)
    (hp : ∀ᶠ v in 𝓝 t, P.powDefined v n) (hl : ∀ᶠ v in 𝓝 t, I.lnDefined (c * P.pow v n))
    {p : 𝕜 → Prop} (h : ∀ᶠ v in 𝓝 t, p (I.ln (c * P.pow v n))) :
    ∀ᶠ u in 𝓝 (I.ln (c * P.pow t n)), p u := by
  have ht : t ≠ 0 := K.ne_zero _ _ hp.self_of_nhds
  have hs : HasStrictDerivAt (fun v => I.ln (c * P.pow v n)) (n * t⁻¹) t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun v => n * v⁻¹)
      (hp.and hl |>.mono fun v hv => ln_pow_deriv K L hv.1 hv.2)
      (continuousAt_const.mul (continuousAt_inv₀ ht))
  rw [← hs.map_nhds_eq (mul_ne_zero hn (inv_ne_zero ht))]
  exact h

/-- `c x ^ n`, the argument of the logarithm. -/
abbrev monomialE : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

/-- `H' / x`, where `H'` is `H` at `ln(c x ^ n)`: the values and the domains agree. -/
def IsLnComp {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (H' H : Expr) : Prop :=
  ∀ (env : String → 𝕜) (v : 𝕜),
    (DefinedF I P (Function.update env "x" v) H' →
      (P.powDefined v (env "n") ∧ I.lnDefined (env "c" * P.pow v (env "n"))) ∧
      DefinedF I P (Function.update env "x" (I.ln (env "c" * P.pow v (env "n")))) H) ∧
    evalF I P (Function.update env "x" v) H' =
      evalF I P (Function.update env "x" (I.ln (env "c" * P.pow v (env "n")))) H

theorem antiderivSubstHoldsF_ln {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (L : LogCalc I) {cs : List Cond} {H' H : Expr}
    (hn : .ne (.var "n") (.int 0) ∈ cs) (hH : IsLnComp I P H' H) :
    AntiderivSubstHoldsF I P "x" cs (.app2 .mul H' (.pow (.var "x") (.int (-1))))
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")) [("I1", H)]
      [("I1", .app1 .ln monomialE)] := by
  intro env hcs t hF
  have hn0 : env "n" ≠ 0 := by
    have := hcs _ hn
    simpa [CondF, DefinedF, evalF] using this
  have hF' : ∀ᶠ v in 𝓝 t, (P.powDefined v (env "n") ∧ I.lnDefined (env "c" * P.pow v (env "n"))) ∧
      DefinedF I P (Function.update env "x" (I.ln (env "c" * P.pow v (env "n")))) H :=
    hF.mono fun v hv => (hH env v).1 hv.1
  have hp := hF'.mono fun _ h => h.1.1
  have hl := hF'.mono fun _ h => h.1.2
  have hs : ∀ v, substAtF I P env [("I1", .app1 .ln monomialE)] "x" "I1" v =
      I.ln (env "c" * P.pow v (env "n")) := fun v => by simp [substAtF, evalF]
  have ht : t ≠ 0 := K.ne_zero _ _ hp.self_of_nhds
  simp only [List.mem_singleton, forall_eq, hs]
  refine ⟨⟨?_, eventually_ln_pow K L hn0 hp hl (hF'.mono fun _ h => h.2)⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · filter_upwards [hp, hl] with v h1 h2 g hg
    obtain rfl : Expr.app1 .ln monomialE = g := by simpa using hg
    simp [DefinedF, evalF, h1, h2]
  · exact .of_forall fun v => by
      simp [DefinedF, evalF, substEnvF, hn0]
  · refine (((hΦ.comp t (ln_pow_deriv K L hp.self_of_nhds hl.self_of_nhds)).const_mul
      (env "n")⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp only [evalF, (hH env t).2, Function.update_self, Int.cast_neg, Int.cast_one, K.pow_neg_one]
      field_simp
    · simp [evalF, substEnvF, K.pow_neg_one, hs]

/-- **A rule with the substitution `y = ln(c x ^ n)` over ℝ.** -/
theorem holdsFX_ln_real {hs : List HeadSem} {r : CRule} {H' H : Expr}
    (hr : r = { r with
      shape := .antiderivSubst, x := "x", excluded := [], offCutReal := []
      body := .app2 .mul H' (.pow (.var "x") (.int (-1)))
      result := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")
      integrals := [("I1", H)], substs := [("I1", .app1 .ln monomialE)] })
    (hsup : Supported HeadSem.real hs) (hn : .ne (.var "n") (.int 0) ∈ r.conditions)
    (hH : ∀ E : Ext ℝ, IsLnComp (Interp.real.withExt E) (PowerExt.realWith E) H' H) :
    r.HoldsFX hs .real := by
  rw [hr]
  exact ⟨hsup, fun E _ => antiderivSubstHoldsF_ln (PowerCalc.realWith E) (LogCalc.realWith E) hn (hH E)⟩

/-- **A rule with the substitution `y = ln(c x ^ n)` over ℂ**, off the branch cut of the logarithm. -/
theorem holdsFX_ln_complex {hs : List HeadSem} {r : CRule} {H' H : Expr}
    (hr : r = { r with
      shape := .antiderivSubst, x := "x", excluded := [], offCutComplex := [monomialE]
      body := .app2 .mul H' (.pow (.var "x") (.int (-1)))
      result := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")
      integrals := [("I1", H)], substs := [("I1", .app1 .ln monomialE)] })
    (hready : offCutSubstReady r = true)
    (hsup : Supported HeadSem.complex hs) (hc : .ne (.var "c") (.int 0) ∈ r.conditions)
    (hn : .ne (.var "n") (.int 0) ∈ r.conditions)
    (hw : Within monomialE r.body = true) (hw' : Within (.pow (.var "x") (.var "n")) r.body = true)
    (hH : ∀ E : Ext ℂ, IsLnComp (offLog E) (offLogPower E) H' H) :
    r.HoldsFX hs .complex := by
  refine holdsFX_offCut_subst hready hsup (fun E _ => ?_) fun E _ => ?_
  · have hx : r.x = "x" := by rw [hr]
    have ho : r.offCutComplex = [monomialE] := by rw [hr]
    rw [hx, ho]
    exact cutThin_mul_pow (by decide) (by decide) hc hn hw hw'
  · rw [hr]
    exact antiderivSubstHoldsF_ln (Laws.offLog E).pow (LogCalc.offLog E) hn (hH E)

end OSR.Toolkit
