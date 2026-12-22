module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 2.3 #9, strengthened: `b ln F > 0` and `d ≠ 0` are appended.  RUBI's `PosQ[b]` tests `b` alone, so
the rule as stated also covers `b ln F < 0`, where its square root is not defined over ℝ (and over ℂ
lies on the cut, where OSR leaves it undefined). -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_2_3_r9_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:9"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.app2 .root (.const .pi) (.int 2))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .root (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 2))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.gt (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203320
  description := "RUBI 2.3 #9"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:9" "2 Exponentials/2.3 Miscellaneous exponentials.m#9"

/-- The heads `rule10_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule10_nondegenerate.heads : List OSR.HeadSem := rule10.heads

/-- The value of the integrand and of the derivative of the result agree: the
computation shared by ℝ and ℂ, with `P = F^a`, `s = √(b ln F)`, `q = √π`, and
`e = exp ((b ln F) (c + d t)²)`. -/
theorem erfi_factor {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {P s q d e : 𝕜} (hs : s ≠ 0)
    (hq : q ≠ 0) (hd : d ≠ 0) :
    P * q * (2 / q * e * (d * s)) * (2 * d * s)⁻¹ = P * e := by
  field_simp

theorem rule10_heads_supported_real : Supported HeadSem.real rule10.heads := by
  simp [Supported, rule10.heads, Heads.erfi]

theorem rule10_heads_supported_complex : Supported HeadSem.complex rule10.heads := by
  simp [Supported, rule10.heads, Heads.erfi]

theorem rule10_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .real := by
  refine ⟨rule10_heads_supported_real, fun E hE => ?_⟩
  have hE' := hE Heads.erfi (by simp [rule10_nondegenerate.heads, rule10.heads]) _ rfl
  simp only [Ext.Gives, Heads.erfi] at hE'
  have hval : ∀ z, E.head ⟨"rubi1", "Erfi"⟩ [z] = Heads.realErfi z := fun z => (hE' [z]).1
  have hdef : ∀ z, E.headDefined ⟨"rubi1", "Erfi"⟩ [z] := fun z => (hE' [z]).2.2 trivial
  intro env hc t _
  simp only [rule10_nondegenerate, rule10, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, CondF, DefinedF, evalF, Interp.withExt, Interp.real,
    true_and, Int.cast_zero] at hc
  obtain ⟨-, ⟨hF, hpos⟩, hd⟩ := hc
  have hs : √(env "b" * Real.log (env "F")) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hq : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have htwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hneg : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
  · simp [rule10_nondegenerate, rule10, DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt,
      Interp.real, PowerExt.realWith, hF, hdef, htwo, hneg, hpos.le, Real.pi_pos.le, hd, hs]
  · have hu : HasDerivAt (fun v : ℝ => (env "c" + env "d" * v) * √(env "b" * Real.log (env "F")))
        (env "d" * √(env "b" * Real.log (env "F"))) t := by
      simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")).mul_const
        (√(env "b" * Real.log (env "F")))
    have h := (((Heads.hasDerivAt_realErfi _).comp t hu).const_mul
      (env "F" ^ env "a" * √Real.pi)).mul_const
        (2 * env "d" * √(env "b" * Real.log (env "F")))⁻¹
    rw [erfi_factor hs hq hd, mul_pow, Real.sq_sqrt hpos.le,
      Real.rpow_def_of_pos hF, ← Real.exp_add] at h
    convert h using 1
    · funext v
      simp [rule10_nondegenerate, rule10, evalF, evalArgsF, Interp.withExt, Interp.real,
        PowerExt.realWith, hval, Real.rpow_neg_one, Real.rpow_def_of_pos hF]
    · simp only [rule10_nondegenerate, rule10, evalF, Interp.withExt, Interp.real,
        PowerExt.realWith, Function.update_self]
      simp [Real.rpow_def_of_pos hF]
      ring_nf

/-- A nonconstant quadratic is not integer-valued near a point. -/
theorem not_eventually_int {a b c d t : ℂ} (hb : b ≠ 0) (hd : d ≠ 0) :
    ¬ ∀ᶠ v in 𝓝 t, ∃ k : ℤ, a + b * (c + d * v) ^ 2 = k := by
  intro h
  have hder : ∀ v, HasDerivAt (fun v => a + b * (c + d * v) ^ 2) (2 * b * d * (c + d * v)) v :=
    fun v => by
      have h1 : HasDerivAt (fun v => c + d * v) d v := by
        simpa using ((hasDerivAt_id v).const_mul d).const_add c
      convert ((h1.pow 2).const_mul b).const_add a using 1
      push_cast; ring
  have hloc : ∀ᶠ v in 𝓝 t, 2 * b * d * (c + d * v) = 0 := by
    filter_upwards [h.eventually_nhds] with v hv
    have hc := (hder v).continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨k, hk⟩ := hv.self_of_nhds
    refine (hder v).unique ((hasDerivAt_const v (k : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hv, hc] with w ⟨j, hj⟩ hw
    simp only [hj, hk, dist_eq_norm] at hw ⊢
    rw [← Int.cast_sub, Complex.norm_intCast] at hw
    have : |j - k| < 1 := by exact_mod_cast hw
    rw [Int.abs_lt_one_iff, sub_eq_zero] at this
    rw [this]
  have hlin : ∀ᶠ v in 𝓝 t, c + d * v = 0 := by
    filter_upwards [hloc] with v hv
    exact (mul_eq_zero.1 hv).resolve_left (by simp [hb, hd])
  have h1 : HasDerivAt (fun v => c + d * v) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add c
  exact hd (h1.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hlin))

theorem rule10_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .complex := by
  refine ⟨rule10_heads_supported_complex, fun E hE => ?_⟩
  have hE' := hE Heads.erfi (by simp [rule10_nondegenerate.heads, rule10.heads]) _ rfl
  simp only [Ext.Gives, Heads.erfi] at hE'
  have hval : ∀ z, E.head ⟨"rubi1", "Erfi"⟩ [z] = Heads.complexErfi z := fun z => (hE' [z]).1
  have hdef : ∀ z, E.headDefined ⟨"rubi1", "Erfi"⟩ [z] := fun z => (hE' [z]).2.2 trivial
  intro env hc t hB
  simp only [rule10_nondegenerate, rule10, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, CondF, DefinedF, evalF, Interp.withExt, Interp.complex,
    true_and, Int.cast_zero] at hc
  obtain ⟨-, ⟨hF, -, hre⟩, hd⟩ := hc
  set w := env "b" * Complex.log (env "F") with hw
  have hw0 : w ≠ 0 := fun h => by simp [h] at hre
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hw0
  have hslit : w ∈ Complex.slitPlane := Or.inl (by simpa using hre.2)
  have hs2 : FnC.sqrt w ^ 2 = w := by simp [FnC.sqrt]
  have hs : FnC.sqrt w ≠ 0 := fun h => hw0 (by rw [← hs2, h]; simp)
  have hpi : FnC.sqrt (Real.pi : ℂ) = (√Real.pi : ℝ) := by
    rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hq : ((√Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpislit : (Real.pi : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using Real.pi_pos)
  have htwo : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hneg : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  -- the integrand is defined near `t`, so `F` is off the cut
  have hFs : env "F" ∈ Complex.slitPlane := by
    by_contra hFn
    refine not_eventually_int (a := env "a") (c := env "c") (t := t) hb hd ?_
    filter_upwards [hB] with v hv
    simpa [rule10_nondegenerate, rule10, DefinedF, evalF, Interp.withExt, Interp.complex,
      PowerExt.complexWith, htwo, hFn, hF] using hv
  refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
  · simp [rule10_nondegenerate, rule10, DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt,
      Interp.complex, PowerExt.complexWith, hF, hFs, hdef, htwo, hneg, ← hw, hslit, hpislit,
      hd, hs]
  · have hu : HasDerivAt (fun v : ℂ => (env "c" + env "d" * v) * FnC.sqrt w)
        (env "d" * FnC.sqrt w) t := by
      simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")).mul_const
        (FnC.sqrt w)
    have h := (((Heads.hasDerivAt_complexErfi _).comp t hu).const_mul
      (env "F" ^ env "a" * (√Real.pi : ℝ))).mul_const (2 * env "d" * FnC.sqrt w)⁻¹
    rw [erfi_factor hs hq hd, mul_pow, hs2, Complex.cpow_def_of_ne_zero hF,
      ← Complex.exp_add] at h
    convert h using 1
    · funext v
      simp [rule10_nondegenerate, rule10, evalF, evalArgsF, Interp.withExt, Interp.complex,
        PowerExt.complexWith, hval, hpi, ← hw, Complex.cpow_neg_one,
        Complex.cpow_def_of_ne_zero hF]
    · simp only [rule10_nondegenerate, rule10, evalF, Interp.withExt, Interp.complex,
        PowerExt.complexWith, Function.update_self]
      simp [Complex.cpow_def_of_ne_zero hF, hw]
      ring_nf

/-! ### The rule as RUBI states it is false over ℝ

Witness `F = 1/e`, `b = d = 1`, `a = c = 0`: `b ln F = -1`, whose square root
is not defined over ℝ.  Over ℂ the rule stays unproved: there the result is right (`√(-1) = i` is a
constant), but OSR leaves the square root undefined on its cut, so failing here would say nothing
about RUBI's rule. -/

/-- The witness. -/
noncomputable def witness {α : Type} [Field α] (F : α) (n : String) : α :=
  if n = "F" then F else if n = "b" ∨ n = "d" then 1 else 0

/-- 2.3 #9 fails over `ℝ` at `F = 1/e`, `b = d = 1`, `a = c = 0`: the integrand is defined at
every `x`, and the result is not defined at `x = 0`. -/
theorem rule10_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule10.heads rule10 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule10.heads hsup
  have htwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have h' := (h E hE (witness (Real.exp (-1)))
    (by simp [rule10, CondF, DefinedF, evalF, Interp.withExt, Interp.real, witness]) 0
    (Eventually.of_forall fun v => by
      simp [rule10, DefinedF, evalF, Interp.withExt, Interp.real, PowerExt.realWith, witness,
        htwo, Real.exp_pos])).1.self_of_nhds
  simp [rule10, DefinedF, DefinedArgsF, evalF, Interp.withExt, Interp.real, witness] at h'
  norm_num at h'

/-- The conditions of the variant are satisfiable: `F = e`, `b = d = 1`, `a = c = 0`. -/
theorem rule10_nondegenerate_satisfiable_real (E : Ext ℝ) : ∀ c ∈ rule10_nondegenerate.conditions,
    CondF (Interp.real.withExt E) (PowerExt.realWith E) (witness (Real.exp 1)) c := by
  simp [rule10_nondegenerate, CondF, DefinedF, evalF, Interp.withExt, Interp.real, witness,
    Real.exp_pos]

theorem rule10_nondegenerate_satisfiable_complex (E : Ext ℂ) :
    ∀ c ∈ rule10_nondegenerate.conditions,
      CondF (Interp.complex.withExt E) (PowerExt.complexWith E) (witness (Complex.exp 1)) c := by
  have hlog : Complex.log (Complex.exp 1) = 1 := by
    rw [Complex.log_exp] <;> simp [Real.pi_pos, Real.pi_pos.le]
  simp [rule10_nondegenerate, CondF, DefinedF, evalF, Interp.withExt, Interp.complex, witness, hlog]

end

end OSR.Rubi.S2_3
