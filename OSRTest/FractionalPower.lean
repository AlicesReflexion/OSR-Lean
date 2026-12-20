module

public import OSR.FractionalPower.Catalog
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

meta import OSR.FractionalPower.Catalog

@[expose] public section

/-! Must-fail checks for the boundaries of the extension `fractional_powers/1`:
a negative real base, a zero base, and a complex base on the cut.  Each
boundary is excluded by the extension's definedness, and each exclusion is
necessary: admitting the point would make a proved statement false or
meaningless. -/

namespace OSRTest.FractionalPower

open OSR OSR.FractionalPower Filter Topology Complex
open scoped ComplexConjugate

/-! ## Definedness at the boundaries -/

/-- A negative real base has no non-integer power. -/
theorem negative_base_undefined : ¬ PowerExt.real.powDefined (-1) (1 / 2) := by
  rintro (h | ⟨-, k, hk⟩)
  · norm_num at h
  · have h2 : (2 : ℝ) * k = 1 := by rw [← hk]; norm_num
    have : (2 * k : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- A negative real base keeps its integer powers. -/
theorem negative_base_integer : PowerExt.real.powDefined (-1) 3 :=
  Or.inr ⟨by norm_num, 3, by norm_num⟩

/-- Zero has no power with a symbolic exponent, not even an integer one. -/
theorem zero_base_undefined (p : ℝ) : ¬ PowerExt.real.powDefined 0 p := by
  rintro (h | ⟨h, -⟩)
  · exact lt_irrefl _ h
  · exact h rfl

/-- A closed integer exponent keeps its v1 meaning at zero: `0 ^ 2` is defined,
`0 ^ (-1)` is not. -/
theorem zero_closed_exponents :
    DefinedF Interp.real PowerExt.real (fun _ => 0) (.pow (.int 0) (.int 2)) ∧
      ¬ DefinedF Interp.real PowerExt.real (fun _ => 0) (.pow (.int 0) (.int (-1))) := by
  refine ⟨by simp [DefinedF, evalF], ?_⟩
  simp only [DefinedF, evalF, Expr.closed]
  rintro ⟨-, -, ⟨-, n, hn, hz⟩ | h⟩
  · simp only [Int.cast_neg, Int.cast_one] at hn
    rw [toInt?_neg_one] at hn
    cases hn
    exact hz (by norm_num) (by simp)
  · exact zero_base_undefined _ (by simpa using h)

/-- A symbolic exponent at zero is undefined even where its value is `2`. -/
theorem zero_symbolic_exponent :
    ¬ DefinedF Interp.real PowerExt.real (fun _ => 0) (.pow (.int 0) (.var "k")) := by
  simp only [DefinedF, evalF, Expr.closed]
  rintro ⟨-, -, ⟨h, -⟩ | h⟩
  · exact Bool.false_ne_true h
  · exact zero_base_undefined _ (by simpa using h)

/-- A complex base on the cut has no non-integer power. -/
theorem cut_base_undefined : ¬ PowerExt.complex.powDefined (-1) (1 / 2) := by
  rintro (h | ⟨-, k, hk⟩)
  · exact (Complex.mem_slitPlane_iff.mp h).elim (by norm_num) (by norm_num)
  · have h2 := congrArg Complex.re hk
    norm_num at h2
    have h3 : (2 : ℝ) * k = 1 := by rw [← h2]; norm_num
    have : (2 * k : ℤ) = 1 := by exact_mod_cast h3
    omega

/-- A complex base on the cut keeps its integer powers. -/
theorem cut_base_integer : PowerExt.complex.powDefined (-1) (-2) :=
  Or.inr ⟨by norm_num, -2, by norm_num⟩

/-! ## Why each boundary is needed -/

/-- Mathlib's total real power at a negative base is not a square root of the
base, so no real reading of `(-1)^(1/2)` could be admitted. -/
theorem negative_base_not_a_root : ((-1 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≠ -1 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (sq_nonneg _))

/-- At zero the power primitive of exponent `-1/2` has no derivative: the
power rule cannot hold there, so a zero base must stay excluded. -/
theorem zero_base_no_derivative (d : ℝ) :
    ¬ HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ) / (1 / 2)) d 0 := by
  intro h
  have hsq := (h.pow 2).hasDerivWithinAt (s := Set.Ici 0)
  have lin := ((hasDerivAt_id' (0 : ℝ)).const_mul 4).hasDerivWithinAt (s := Set.Ici 0)
  have eq : Set.EqOn ((fun t : ℝ => t ^ (1 / 2 : ℝ) / (1 / 2)) ^ 2) (fun t => 4 * t)
      (Set.Ici 0) := by
    intro x hx
    simp only [Pi.pow_apply, ← Real.sqrt_eq_rpow, div_pow, Real.sq_sqrt (show 0 ≤ x from hx)]
    ring
  have he := (uniqueDiffWithinAt_Ici 0).eq_deriv _
    (hsq.congr eq.symm (eq (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)).symm) lin
  norm_num [← Real.sqrt_eq_rpow] at he

/-- On the cut the principal square root has no complex derivative: its two
lips give conjugate values. -/
theorem cut_no_derivative (d : ℂ) :
    ¬ HasDerivAt (fun t : ℂ => t ^ (1 / 2 : ℂ) / (1 / 2)) d (-1) := by
  intro h
  let f := fun z : ℂ => z ^ (1 / 2 : ℂ)
  have hc : ContinuousAt f (-1) := by
    have hh : ContinuousAt (fun t => (t ^ (1 / 2 : ℂ) / (1 / 2)) * (1 / 2)) (-1 : ℂ) :=
      h.continuousAt.mul continuousAt_const
    simpa only [div_mul_cancel₀ _ (show (1 / 2 : ℂ) ≠ 0 by norm_num)] using hh
  let z := fun t : ℝ => (-1 : ℂ) + t * I
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (-1)) := by
    have hz' : Continuous z := by unfold z; fun_prop
    simpa [z] using (hz'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz' : Tendsto (fun t => conj (z t)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [Function.comp_def] using (continuous_conj.tendsto (-1)).comp hz
  have he : conj (f (-1)) = f (-1) := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((continuous_conj.tendsto _).comp (hc.tendsto.comp hz)) (hc.tendsto.comp hz')
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : (z t).arg ≠ Real.pi := fun e =>
      (ne_of_gt (show 0 < t from ht)) (by simpa [z] using (arg_eq_pi_iff.mp e).2)
    simp [Function.comp_def, f, conj_cpow _ _ hn, map_ofNat]
  have sq : f (-1) ^ 2 = -1 := by
    unfold f
    rw [← cpow_mul_nat]
    norm_num
  have hr := congrArg Complex.re sq
  simp [pow_two, Complex.mul_re, conj_eq_iff_im.mp he] at hr
  nlinarith [sq_nonneg (f (-1)).re]

/-! ## The extension agrees with v1 where v1 is defined -/

example (env : String → ℝ) (e : Expr) (h : Defined Interp.real env e) :
    evalF Interp.real PowerExt.real env e = eval Interp.real env e :=
  evalF_eq_eval _ _ PowerExt.real_pow_int env e h

example (env : String → ℂ) (e : Expr) (h : Defined Interp.complex env e) :
    evalF Interp.complex PowerExt.complex env e = eval Interp.complex env e :=
  evalF_eq_eval _ _ PowerExt.complex_pow_int env e h

/-! ## The order-free rules need an integer `n` under the extension -/

/-- `e = -1`, `n = 1/2`, and `1` for every other variable. -/
noncomputable def cxEnv : String → ℝ := fun s => if s = "e" then -1 else if s = "n" then 1 / 2 else 1

/-- RUBI 1.1.3.4 #27 without its order conditions is false under the extension: at
`e = -1`, `n = 1/2`, `m = 1` its integrand is defined near `x = 1`, but its replacement
contains `e^n`.  Its integer order-free variant keeps `n ∈ ℤ`. -/
theorem r27_order_free_not_fractional :
    ¬ OSR.IntegrationRec204.rubi1134r27OrderFree.HoldsF .real := by
  intro H
  have H' : AntiderivRecHoldsF Interp.real PowerExt.real "x"
      OSR.IntegrationRec204.rubi1134r27OrderFree.conditions OSR.IntegrationRec204.rubi1134r27OrderFree.body
      OSR.IntegrationRec204.rubi1134r27OrderFree.result OSR.IntegrationRec204.rubi1134r27OrderFree.integrals := H
  have hcs : ∀ c ∈ OSR.IntegrationRec204.rubi1134r27OrderFree.conditions, CondF Interp.real PowerExt.real cxEnv c := by
    simp [OSR.IntegrationRec204.rubi1134r27OrderFree, OSR.IntegrationRec204.rubi1134r27Denominator, CondF,
      DefinedF, evalF, cxEnv]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update cxEnv "x" v)
      OSR.IntegrationRec204.rubi1134r27OrderFree.body := by
    simp [OSR.IntegrationRec204.rubi1134r27OrderFree, OSR.IntegrationNum1.rubi1134r27Nondeg, DefinedF, evalF, cxEnv,
      Function.update]
    have hpos : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds one_pos
    refine ⟨⟨hpos.mono fun x hx => Or.inr ⟨(neg_neg_of_pos hx).ne, 1, by simp⟩,
      hpos.mono fun x hx => Or.inl hx,
      hpos.mono fun x hx => Or.inl (show (0 : ℝ) < 1 + x ^ (2⁻¹ : ℝ) by positivity)⟩,
      hpos.mono fun x hx => Or.inl hx⟩
  have hneg : ¬ PowerExt.real.powDefined (-1) 2⁻¹ := by
    rintro (h | ⟨-, k, hk⟩)
    · norm_num at h
    · have h2 : (2 : ℝ) * k = 1 := by rw [← hk]; norm_num
      have : (2 * k : ℤ) = 1 := by exact_mod_cast h2
      omega
  obtain ⟨-, hrest⟩ := H' cxEnv hcs 1 hF
  have h := hrest (fun _ v => evalF Interp.real PowerExt.real (Function.update cxEnv "x" 1)
    OSR.IntegrationNum1.rubi1134r27Nondeg.integrals.head!.2 * v) (by
      intro i hi
      have : i = OSR.IntegrationNum1.rubi1134r27Nondeg.integrals.head! := by
        simpa [OSR.IntegrationRec204.rubi1134r27OrderFree, OSR.IntegrationNum1.rubi1134r27Nondeg] using hi
      subst this
      simpa only [mul_one] using (hasDerivAt_id' (1 : ℝ)).const_mul
        (evalF Interp.real PowerExt.real (Function.update cxEnv "x" 1)
          OSR.IntegrationNum1.rubi1134r27Nondeg.integrals.head!.2))
  have hG := h.1.self_of_nhds
  simp [OSR.IntegrationRec204.rubi1134r27OrderFree, OSR.IntegrationNum1.rubi1134r27Nondeg, DefinedF, evalF,
    OSR.Calculus.recEnv, cxEnv, Function.update, hneg] at hG

/-! ## Records -/

-- Every record names a rule of the v1 Integration catalogue, once.
#guard FractionalPower.catalog.all fun e =>
  (OSR.Integration.catalog.find? (·.rule.id == e.rule.id)).any (·.rule == e.rule)
#guard (FractionalPower.catalog.map (·.rule.id)).eraseDups.length == FractionalPower.catalog.length

-- A record lists each domain at most once: no domain is both proved and refuted
-- under the extension, and none has two proofs or two counterexamples.
#guard FractionalPower.catalog.all (·.domainsDistinct)
#guard !(FractionalPower.Entry.mk default `r [(.real, `p)] [(.real, `c)]).domainsDistinct
#guard (FractionalPower.Entry.mk default `r [(.complex, `p)] [(.real, `c)]).domainsDistinct

-- The integer order-free variants keep `n ∈ ℤ`, drop the order conditions, and are
-- proved under v1 and under the extension.
#guard ["27", "28", "29"].all fun k =>
  match OSR.Integration.catalog.find?
      (·.rule.id == s!"integration.rubi_1_1_3_4_r{k}_integer_order_free") with
  | none => false
  | some v =>
    v.findings.any (·.startsWith "generalized:") &&
    v.rule.conditions.contains (.int (.var "n")) &&
    !(v.rule.symbols.contains ⟨"relation1", "gt"⟩) &&
    v.counterexamples.isEmpty && v.unproved.isEmpty && v.proofs.length == 2 &&
    (FractionalPower.catalog.find? (·.rule.id == v.rule.id)).any (·.proofs.length == 2)

end OSRTest.FractionalPower
