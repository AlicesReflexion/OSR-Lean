module

public import OSR.FractionalPower.Toolkit
public import Mathlib.Analysis.Real.Pi.Bounds

public meta import Lean.Parser.Tactic

@[expose] public section

/-! # Refuting rules over `ℝ` by a point where the result is undefined

A rule that lacks a condition such as `f ≠ 0` fails at `f = 0` when its integrand is still defined
near some point while its result divides by zero. The lemmas here reduce the refutation to that:
if the rule held, then the result would be defined at `x = 1`. The tactic `real_defined [r]`
unfolds the rule `r` and decides definedness at small numeric parameters. -/

namespace OSR.FractionalPower.RealCounterexample

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A property on `(1/2, 2)` holds near `1`. -/
theorem near_one {p : ℝ → Prop} (h : ∀ v, 1 / 2 < v → v < 2 → p v) :
    ∀ᶠ v in 𝓝 (1 : ℝ), p v :=
  Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) fun v hv => h v hv.1 hv.2

/-- If a rule holds, its result is defined at `1` when its integrand is defined near `1`. -/
theorem rec_defined {I : Interp ℝ} {P : PowerExt I} (r : CRule)
    (h : AntiderivRecHoldsF I P r.x r.conditions r.body r.result r.integrals)
    (hn : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedF I P (Function.update env r.x v) r.body) :
    ∃ Φ, DefinedF I P (recEnv env (r.integrals.map (·.1)) Φ r.x 1) r.result := by
  refine ⟨fun s v => evalF I P (Function.update env r.x 1)
    ((r.integrals.lookup s).getD r.body) * v, ?_⟩
  refine ((h env hcs 1 (near_one hF)).2 _ fun i hi => ?_).1.self_of_nhds
  simpa [hn i hi] using (hasDerivAt_id' 1).const_mul
    (evalF I P (Function.update env r.x 1) i.2)

/-- `rec_defined` for a rule with substitutions. -/
theorem subst_defined {I : Interp ℝ} {P : PowerExt I} (r : CRule)
    (h : AntiderivSubstHoldsF I P r.x r.conditions r.body r.result r.integrals r.substs)
    (hn : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedF I P (Function.update env r.x v) r.body) :
    ∃ Φ, DefinedF I P (substEnvF I P env (r.integrals.map (·.1)) r.substs Φ r.x 1)
      r.result := by
  refine ⟨fun s v => evalF I P (Function.update env r.x (substAtF I P env r.substs r.x s 1))
    ((r.integrals.lookup s).getD r.body) * v, ?_⟩
  refine ((h env hcs 1 (near_one hF)).2 _ fun i hi => ?_).1.self_of_nhds
  simpa [hn i hi] using (hasDerivAt_id' _).const_mul
    (evalF I P (Function.update env r.x (substAtF I P env r.substs r.x i.1 1)) i.2)

/-- `rec_defined` for a rule with a closed result. -/
theorem plain_defined {I : Interp ℝ} {P : PowerExt I} (r : CRule)
    (h : AntiderivHoldsUnderF I P r.x r.conditions r.body r.result) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedF I P (Function.update env r.x v) r.body) :
    DefinedF I P (Function.update env r.x 1) r.result :=
  (h env hcs 1 (near_one hF)).1.self_of_nhds

theorem add_pos_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := add_pos hx hy

theorem add_ne_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x + y ≠ 0 := (add_pos hx hy).ne'

theorem nonneg_of_pos {x : ℝ} (h : 0 < x) : 0 ≤ x := h.le

theorem real_pow_zero (u : ℝ) : PowerExt.real.pow u 0 = 1 := Real.rpow_zero u

theorem real_pow (u : ℝ) : PowerExt.real.pow u 2 = u ^ 2 ∧
    PowerExt.real.pow u (-1) = u⁻¹ ∧ PowerExt.real.pow u 1 = u :=
  ⟨PowerCalc.real.pow_two u, PowerCalc.real.pow_neg_one u, Real.rpow_one u⟩

theorem real_one_pow (p : ℝ) : PowerExt.real.pow 1 p = 1 := Real.one_rpow p

theorem real_lt (a b : ℝ) : Interp.real.lt a b ↔ a < b := Iff.rfl

theorem real_powDefined (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := Iff.rfl

theorem real_pow_pos {u : ℝ} (p : ℝ) (h : 0 < u) : 0 < PowerExt.real.pow u p :=
  Real.rpow_pos_of_pos h p

theorem real_pow_ne {u : ℝ} (p : ℝ) (h : 0 < u) : PowerExt.real.pow u p ≠ 0 :=
  (Real.rpow_pos_of_pos h p).ne'

theorem real_rootDefined (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

theorem real_ln (u : ℝ) : (Interp.real.lnDefined u ↔ 0 < u) ∧
    Interp.real.ln u = Real.log u :=
  ⟨Iff.rfl, rfl⟩

theorem real_root_zero : Interp.real.root 0 2 = 0 := Real.sqrt_zero

theorem real_root_ne {u : ℝ} (h : 0 < u) : Interp.real.root u 2 ≠ 0 :=
  (Real.sqrt_pos.2 h).ne'

theorem real_funs : Interp.real.sin = Real.sin ∧ Interp.real.cos = Real.cos ∧
    Interp.real.tan = Real.tan ∧ Interp.real.fn .cot = Real.cot ∧ Interp.real.fn .sec = Fn.sec ∧
    Interp.real.fn .csc = Fn.csc ∧ Interp.real.fn .sinh = Real.sinh ∧
    Interp.real.fn .cosh = Real.cosh ∧ Interp.real.fn .tanh = Real.tanh ∧
    Interp.real.fn .coth = Fn.coth ∧ Interp.real.fn .sech = Fn.sech ∧
    Interp.real.fn .csch = Fn.csch := by
  simp [Interp.real]

theorem real_defs (x : ℝ) : (Interp.real.tanDefined x ↔ Real.cos x ≠ 0) ∧
    (Interp.real.fnDefined .cot x ↔ Real.sin x ≠ 0) ∧
    (Interp.real.fnDefined .csc x ↔ Real.sin x ≠ 0) ∧
    (Interp.real.fnDefined .sec x ↔ Real.cos x ≠ 0) ∧
    (Interp.real.fnDefined .coth x ↔ Real.sinh x ≠ 0) ∧
    (Interp.real.fnDefined .csch x ↔ Real.sinh x ≠ 0) ∧
    Interp.real.fnDefined .sinh x ∧ Interp.real.fnDefined .cosh x ∧
    Interp.real.fnDefined .tanh x ∧ Interp.real.fnDefined .sech x := by
  simp [Interp.real]

theorem sin_one : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])

theorem sinh_one : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos

theorem values_pos : 0 < Real.tan 1 ∧ 0 < Real.cot 1 ∧ 0 < Fn.sec 1 ∧ 0 < Fn.csc 1 ∧
    0 < Real.tanh 1 ∧ 0 < Fn.coth 1 ∧ 0 < Fn.sech 1 ∧ 0 < Fn.csch 1 := by
  have h1 := sin_one
  have h2 := Real.cos_one_pos
  have h3 := sinh_one
  have h4 := Real.cosh_pos 1
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, Real.tanh_eq_sinh_div_cosh, Fn.sec, Fn.csc,
    Fn.coth, Fn.sech, Fn.csch, Real.tanh_eq_sinh_div_cosh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

/-- Decide whether a concrete expression of a rule is defined over `ℝ`. -/
macro "real_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, List.lookup, CondF, DefinedF, evalF, recEnv, substEnvF, substAtF,
    real_lt, real_pow, real_pow_zero, add_pos_real, add_ne_real, nonneg_of_pos, real_one_pow,
    real_pow_pos, real_powDefined, real_pow_ne, real_rootDefined, real_ln, real_root_ne,
    real_root_zero, real_funs, real_defs, sin_one, Real.cos_one_pos, sinh_one, Real.cosh_pos,
    values_pos.1, values_pos.2.1, values_pos.2.2.1, values_pos.2.2.2.1, values_pos.2.2.2.2,
    Real.sin_lt one_pos, sin_one.ne', Real.cos_one_pos.ne', sinh_one.ne'] $[$l]?)

end OSR.FractionalPower.RealCounterexample
