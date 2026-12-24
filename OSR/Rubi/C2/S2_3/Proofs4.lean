module

public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.PowerSplit
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Lemmas
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.Exponential
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSRTest.Calculus
public import OSR.Rubi.C2.S2_3.RuleLemmas

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]

theorem split_step (I : Interp K) (nonzero : ∀ x, I.lnDefined x → x≠0)
    (law : ∀ f z a b v (n i j : ℤ), I.lnDefined f → I.lnDefined z →
      a*(v+b*I.ln z)=n → a*v=i → a*b*I.ln f=j → f^n=f^i*z^j) :
    WeightedStep I Toolkit.lp49ExpSplit_repaired.conditions Toolkit.Statements.lp49ExpSplit_input Toolkit.Statements.lp49ExpSplit_residual (.int 1) := by
  intro env guards x u src
  have g := guards Toolkit.g1 (by simp [Toolkit.lp49ExpSplit_repaired])
  have k := guards Toolkit.g2 (by simp [Toolkit.lp49ExpSplit_repaired])
  simp [Cond.Holds,Defined,eval] at g k
  obtain ⟨i,hi⟩ := g
  obtain ⟨hf,j,hj⟩ := k
  rcases hn : I.toInt? (env "a"*(env "v"+env "b"*I.ln (env "z"))) with _|n
  · simp [Defined,eval,weightedEnv,hn] at src
  simp [Defined,eval,weightedEnv,hn] at src
  have eq := law _ _ _ _ _ n i j hf src.1 ((I.toInt?_eq ..).1 hn) ((I.toInt?_eq ..).1 hi) ((I.toInt?_eq ..).1 hj)
  simp [Defined,eval,weightedEnv,hn,hi,hj,hf,nonzero _ hf,nonzero _ src.1,eq]
  ring

theorem complex_law (f z a b v : ℂ) (n i j : ℤ) (hf : f≠0) (hz : z≠0)
    (hn : a*(v+b*Complex.log z)=n) (hi : a*v=i) (hj : a*b*Complex.log f=j) : f^n=f^i*z^j := by
  simpa [hn,hi,hj] using Toolkit.lp49ExpSplit_native f z a b v hf hz

/-- `S2_3.rule83_nondegenerate`, stated through its shared definition. -/
def rule83_nondegenerate : CRule := Toolkit.lp49ExpSplit_repaired

theorem rule83_nondegenerate_complex : rule83_nondegenerate.Holds .complex := by
  show Toolkit.lp49ExpSplit_repaired.Holds .complex
  exact single
    (split_step .complex (fun _ h => h) complex_law)

theorem rule83_nondegenerate_real : rule83_nondegenerate.Holds .real := by
  show Toolkit.lp49ExpSplit_repaired.Holds .real
  exact single (split_step .real (fun _ h => h.ne') (by
  intro f z a b v n i j hf hz hn hi hj
  change 0<f at hf
  change 0<z at hz
  change a*(v+b*Real.log z)=n at hn
  change a*b*Real.log f=j at hj
  apply Complex.ofReal_injective
  push_cast
  apply complex_law (f:ℂ) (z:ℂ) (a:ℂ) (b:ℂ) (v:ℂ) n i j (by exact_mod_cast hf.ne') (by exact_mod_cast hz.ne')
  · rw [← Complex.ofReal_log hz.le];exact_mod_cast hn
  · exact_mod_cast hi
  · rw [← Complex.ofReal_log hf.le];exact_mod_cast hj))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem fails (I : Interp K) (E : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (he : I.lnDefined E ∧ I.ln E=1/2) :
    ¬ AntiderivRecHolds I "x" rule83.conditions Toolkit.Statements.lp49ExpSplit_input rule83.result rule83.integrals := by
  intro valid
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have base : E ≠ 1 := by
    rintro rfl
    simp [h1.2] at he
  let env := Toolkit.lp49ExpSplitBoundary_sample E 1 0
  have bad : ¬ Toolkit.g2.Holds I env := by
    simpa [env,Cond.Holds,Toolkit.lp49ExpSplitBoundary_sample,Defined,eval,he.1,he.2] using Toolkit.noninteger I
  have src : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Toolkit.Statements.lp49ExpSplit_input := by
    filter_upwards with z
    simp [env,Toolkit.lp49ExpSplitBoundary_sample,Defined,eval,h1.1,h1.2,zero]
  exact bad (Toolkit.lp49ExpSplit_necessary I env 0 ((valid env (by simp [rule83,env,Toolkit.lp49ExpSplitBoundary_sample,Cond.Holds, Defined, eval,base]) 0 src).1 ("I1",Toolkit.Statements.lp49ExpSplit_residual) (by simp [rule83])).self_of_nhds).2

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule83_counterexample_real : ¬ rule83.Holds .real := fails .real (Real.exp (1/2))
  (by norm_num [Interp.real]) (by simp [Interp.real, Real.exp_pos])

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule83_counterexample_complex : ¬ rule83.Holds .complex := fails .complex ((Real.exp (1/2):ℝ):ℂ)
  (by norm_num [Interp.complex]) (by
    change ((Real.exp (1/2):ℝ):ℂ)≠0 ∧ Complex.log ((Real.exp (1/2):ℝ):ℂ)=1/2
    rw [← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    norm_num [Real.exp_ne_zero])

theorem active (I : Interp K) (h1 : I.lnDefined 1 ∧ I.ln 1=0) :
    ∃ env : String → K, (∀ c∈Toolkit.lp49ExpSplit_repaired.conditions,c.Holds I env) ∧
      (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Toolkit.Statements.lp49ExpSplit_input) ∧ eval I env Toolkit.Statements.lp49ExpSplit_input=1 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨fun _ => 1,?_,?_,?_⟩
  · simp [Toolkit.lp49ExpSplit_repaired,Cond.Holds,Defined,eval,h1.1,h1.2,zero,one]
  · filter_upwards with z
    simp [Defined,eval,h1.1,h1.2,one]
  · simp [eval,h1.2,one]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S2_3.rule36 _root_.OSR.Rubi.S2_3.rule37
  _root_.OSR.Rubi.S2_3.rule12_listRule11
  _root_.OSR.Rubi.S2_3.rule27_listRule23 _root_.OSR.Rubi.S2_3.rule28_listRule24 _root_.OSR.Rubi.S2_3.rule30
  _root_.OSR.Rubi.S2_3.rule39 _root_.OSR.Rubi.S2_3.rule41 _root_.OSR.Rubi.S2_3.rule65
  _root_.OSR.Rubi.S2_3.rule83
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #83: an exponent that contains a logarithm. -/
theorem repaired_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    AntiderivRecHoldsF I P "x" Toolkit.lp49ExpSplit_repaired.conditions Toolkit.lp49ExpSplit_repaired.body
      Toolkit.lp49ExpSplit_repaired.result Toolkit.lp49ExpSplit_repaired.integrals := by
  intro env hcs t hF
  simp [Toolkit.lp49ExpSplit_repaired, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "u" = u, env "v" = v, env "z" = z at *
  obtain ⟨⟨i, hi⟩, hLF, j, hj⟩ := hcs
  have hi' := (I.toInt?_eq _ _).1 hi
  have hj' := (I.toInt?_eq _ _).1 hj
  obtain ⟨hLz, -⟩ := hF
  obtain ⟨hz0, -⟩ := (laws z).1 hLz
  obtain ⟨hF0, -⟩ := (laws F).1 hLF
  refine ⟨⟨hi' ▸ K.int_defined F i hF0, hLF, hj' ▸ K.int_defined z j hz0⟩, fun Φ h1 => ?_⟩
  have h2 : P.pow F (a * v + a * b * I.ln z) = P.pow F (a * v) * P.pow z (a * b * I.ln F) :=
    ((laws z).1 hLz).2.2.2 F hLF _ _ _ (by ring)
  rw [show a * (v + b * I.ln z) = a * v + a * b * I.ln z by ring, h2, ← mul_assoc]
  exact h1

theorem rule83_nondegenerate_fractional_real : rule83_nondegenerate.HoldsF .real := by
  show Toolkit.lp49ExpSplit_repaired.HoldsF .real
  exact repaired_holdsF Interp.real PowerExt.real PowerCalc.real real_laws

theorem rule83_nondegenerate_fractional_complex : rule83_nondegenerate.HoldsF .complex := by
  show Toolkit.lp49ExpSplit_repaired.HoldsF .complex
  exact repaired_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_laws

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #63: rewriting as the same integral. -/
theorem rubi23r63_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule78.conditions
      rule78.body rule78.result
      rule78.integrals := by
  intro env _ t hF
  simp [rule78, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule78_fractional_real : rule78.HoldsF .real :=
  rubi23r63_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule78_fractional_complex : rule78.HoldsF .complex :=
  rubi23r63_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 2.3 #67: splitting into two integrals. -/
theorem rubi23r67_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule82.conditions
      rule82.body rule82.result
      rule82.integrals := by
  intro env hcs t hF
  simp [rule82, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.exp x + P.pow x m) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => I.exp v + P.pow v m) hd1.self_of_nhds
    ((chain (f := fun v => v) (fc.exp _) (hasDerivAt_id' t)).fun_add
    (K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)))).mul_const
    _).fun_neg).fun_add h1).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.exp t + P.pow t m) (n + 1) = P.pow (I.exp t + P.pow t m) n *
    (I.exp t + P.pow t m) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.exp t + P.pow t m) (n + 1) = W1 at *
  generalize P.pow (I.exp t + P.pow t m) n = W2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t m = W4 at *
  have hex4 := fc.exp_ne t
  generalize I.exp t = ex1 at *
  generalize hz2 : ex1 + W4 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule82_fractional_real : rule82.HoldsF .real :=
  rubi23r67_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule82_fractional_complex : rule82.HoldsF .complex :=
  rubi23r67_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #72: rewriting as the same integral. -/
theorem rubi23r72_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule87.conditions
      rule87.body rule87.result
      rule87.integrals := by
  intro env _ t hF
  simp [rule87, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule87_fractional_real : rule87.HoldsF .real :=
  rubi23r72_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule87_fractional_complex : rule87.HoldsF .complex :=
  rubi23r72_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #78: rewriting as the same integral. -/
theorem rubi23r78_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule93.conditions
      rule93.body rule93.result
      rule93.integrals := by
  intro env _ t hF
  simp [rule93, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule93_fractional_real : rule93.HoldsF .real :=
  rubi23r78_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule93_fractional_complex : rule93.HoldsF .complex :=
  rubi23r78_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule86_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule86.x rule86.conditions rule86.body rule86.result
      rule86.integrals rule86.substs :=
  antiderivSubstHoldsF_affine_pow K "d" "e" "m" (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .swap' (.linear_pow K hb (hc _ (List.mem_of_getElem? (i := 0) rfl))) (.pow
    (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (.app1 _ (.app2 _
    (.var rfl) (.pow .linear_self (.var rfl) (by decide)))) (.int _) (by decide))))) (by decide))

theorem rule86_fractional_real : CRule.HoldsF rule86 .real :=
  rule86_substF PowerCalc.real PowerAlg.real

theorem rule86_fractional_complex : CRule.HoldsF rule86 .complex :=
  rule86_substF PowerCalc.complex PowerAlg.complex

theorem rule92_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule92.x rule92.conditions rule92.body rule92.result
      rule92.integrals rule92.substs :=
  antiderivSubstHoldsF_affine_pow K "d" "e" "m" (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .swap' (.linear_pow K hb (hc _ (List.mem_of_getElem? (i := 0) rfl))) (.pow
    (.var rfl) (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _
    (.var rfl) (.pow .linear_self (.var rfl) (by decide)))))) (.int _) (by decide))) (by decide))

theorem rule92_fractional_real : CRule.HoldsF rule92 .real :=
  rule92_substF PowerCalc.real PowerAlg.real

theorem rule92_fractional_complex : CRule.HoldsF rule92 .complex :=
  rule92_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule101_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule101.conditions rule101.body rule101.result rule101.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule101, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v0" = v0, env "v1" = v1, env "b" = b,
      env "w0" = w0, env "w1" = w1, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := F) (e := (k1 : 𝕜) * (v0 + v1 * x)) (r := P.pow F (v0 + v1
      * x) ^ k1) k1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift₂ (v := F) (e := w0 + w1 * x + -1 * (v0 + v1 * x)) (r := P.pow F (w0 + w1
      * x) * (P.pow F (v0 + v1 * x))⁻¹) 1 (-1) 0 H8 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow F (v0 + v1 * x) * a + P.pow F (w0 + w1 * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp3 := L.int_pow (v := a * P.pow F (v0 + v1 * x) + b * P.pow F (w0 + w1
      * x)) (e := (k1 : 𝕜)) (r := (P.pow F (v0 + v1 * x) * a + P.pow F (w0 + w1 * x)
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a * P.pow F (v0 + v1 * x) + b * P.pow F (w0 + w1 * x) = (P.pow F (v0 + v1 * x)
          * a + P.pow F (w0 + w1 * x) * b) by ring, ])
  have hx1 : P.pow F (v0 + v1 * x) ≠ 0 := (L.pow_ne H7)
  have hn2 : a + b * (P.pow F (w0 + w1 * x) * (P.pow F (v0 + v1 * x))⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow F (w0 + w1 * x) * (P.pow F (v0 + v1 * x))⁻¹) = ((P.pow F (v0 + v1
        * x) * a + P.pow F (w0 + w1 * x) * b)) / (P.pow F (v0 + v1
        * x)) by (generalize P.pow F (w0 + w1 * x) = X2 at *; generalize P.pow F (v0 + v1 * x) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz1 : P.pow F (v0 + v1 * x) ^ (-k1) = (P.pow F (v0 + v1
      * x) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := a + b * (P.pow F (w0 + w1 * x) * (P.pow F (v0 + v1
      * x))⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow F (v0 + v1 * x) * a + P.pow F (w0 + w1 * x)
      * b) ^ k1 * (P.pow F (v0 + v1 * x) ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow F (w0 + w1 * x) * (P.pow F (v0 + v1 * x))⁻¹) = (P.pow F (v0 + v1
          * x) * a + P.pow F (w0 + w1 * x) * b) * P.pow F (v0 + v1
          * x) ^ (-1 : ℤ) by (generalize P.pow F (w0 + w1 * x) = X2 at *; generalize P.pow F (v0 + v1 * x) = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow F (v0 + v1 * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow F (v0 + v1 * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow F (v0 + v1 * x) = X1 at *
  generalize P.pow F (w0 + w1 * x) = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * a + X2 * b) ^ k1 = X4 at *
  field_simp

theorem rule101_fractional_real : rule101.HoldsF .real := rule101_linear Laws.real

theorem rule101_fractional_complex : rule101.HoldsF .complex := rule101_linear Laws.complex

theorem rule88_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule88, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT,
    zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "F" = F, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨⟨hF1, k, hk⟩, -, -, hc0, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, -⟩ := hF
  have hv := L.pow_ne h1
  have p1 := L.exp_ln_mul (f * (a + b * I.ln (c * P.pow (d + e * x) n)) ^ 2) hF1
  have p2 := L.exp_ln_mul (a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * x) n) ^ 2) hF1
  have p3 := L.shift (e := 2 * a * b * f * n * I.ln F) (r := P.pow (d + e * x) n ^ k) k 0 h1 rfl
    (by push_cast; linear_combination n * hk) (by rw [zpow_zero, mul_one])
  have p4 := L.int_pow (e := 2 * a * b * f * I.ln F) k hc0 hk rfl
  have h3 := L.exp_int_mul k (I.ln (c * P.pow (d + e * x) n))
  rw [L.exp_ln _ h2, mul_zpow] at h3
  refine ⟨⟨⟨hF1, p3.1⟩, ⟨h1, h2⟩, p2.1⟩, ⟨hF1, p4.1⟩, ?_⟩
  rw [p1.2, p2.2, p3.2, p4.2, ← mul_assoc, ← h3, ← L.fn.exp_add]
  exact congrArg I.exp (by linear_combination -I.ln (c * P.pow (d + e * x) n) * hk)

theorem rule88_fractional_real : rule88.HoldsF .real := rule88_linear LnLaws.real

/-- RUBI 2.3 #81, with F > 0. -/
def rule97_nondegenerate : CRule where
  id := "integration.rubi_2_3_r81_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.var "v")))))]
  independent := ["u", "a", "F", "v", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.var "F") (.int 0)]
  priority := 203404
  description := "RUBI 2.3 #81"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81" "2 Exponentials/2.3 Miscellaneous exponentials.m#81"

theorem rule97_nondegenerate_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule97_nondegenerate.conditions rule97_nondegenerate.body rule97_nondegenerate.result rule97_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule97_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v" = v, env "n" = n at *
  obtain ⟨-, -, -, -, -, hF0⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow_of_pos (p := n * v) hF0
  have h4 := L.pow_ne h3
  exact ⟨h3, ⟨⟨h1, h2⟩, h3, h4⟩, by field_simp⟩


theorem rule97_nondegenerate_fractional_real : rule97_nondegenerate.HoldsF .real := rule97_nondegenerate_linear FunLaws.real

theorem rule97_nondegenerate_fractional_complex : rule97_nondegenerate.HoldsF .complex := rule97_nondegenerate_linear FunLaws.complex

theorem rule102_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule102.conditions rule102.body rule102.result rule102.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule102, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hN ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v0" = v0, env "v1" = v1, env "b" = b,
      env "G" = G, env "w0" = w0, env "w1" = w1, env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -, hv1, hw1, -⟩ := hc
  obtain ⟨hF1, hF2⟩ := L.base F v0 v1 x hv1 (hN.mono fun _ h => h.1.1.1)
  obtain ⟨hG1, hG2⟩ := L.base G w0 w1 x hw1 (hN.mono fun _ h => h.1.1.2)
  have h3 := L.pow.ne_zero _ _ hN.self_of_nhds.1.2
  rw [(hF2 _).2, (hG2 _).2] at h3
  have h4 : a * I.exp (I.ln F * (v0 + v1 * x)) + b * I.exp (I.ln G * (w0 + w1 * x)) =
      I.exp (I.ln F * (v0 + v1 * x)) *
        (a + b * I.exp (I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x))) := by
    rw [show I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x) =
      I.ln G * (w0 + w1 * x) + -(I.ln F * (v0 + v1 * x)) by ring, L.fn.exp_add, L.fn.exp_neg]
    have h5 := L.fn.exp_ne (I.ln F * (v0 + v1 * x))
    field_simp
  have h6 : a + b * I.exp (I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x)) ≠ 0 :=
    fun h => h3 (by rw [h4, h, mul_zero])
  have p1 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  rw [(hF2 (v0 + v1 * x)).2, (hG2 _).2, (hF2 (k * (v0 + v1 * x))).2, p1.2, p2.2, h4, mul_zpow,
    show I.ln F * (k * (v0 + v1 * x)) = k * (I.ln F * (v0 + v1 * x)) by ring, L.exp_int_mul]
  exact ⟨⟨(hF2 _).1, ⟨hG1, hF1⟩, p1.1⟩, by ring⟩

theorem rule102_fractional_real : rule102.HoldsF .real := rule102_linear FunLaws.real

theorem rule102_fractional_complex : rule102.HoldsF .complex := rule102_linear FunLaws.complex

/-- RUBI 2.3 #75, with e > 0. -/
def rule90_nondegenerate : CRule where
  id := "integration.rubi_2_3_r75_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "h") (.var "m")) (.pow (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))))) (.pow (.pow (.var "e") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))),
    .or (.int (.var "m")) (.gt (.var "h") (.int 0)),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0)),
    .ne (.var "h") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203398
  description := "RUBI 2.3 #75"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:75" "2 Exponentials/2.3 Miscellaneous exponentials.m#75"

theorem rule90_nondegenerate_linear [CharZero 𝕜] (L : LnLaws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p)
    (inv : ∀ u, I.lt 0 u → I.lt 0 u⁻¹) :
    AntiderivRecHoldsF I P "x" rule90_nondegenerate.conditions rule90_nondegenerate.body rule90_nondegenerate.result rule90_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule90_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "m" = m, env "F" = F, env "f" = f, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hq, ⟨hF1, k, hk⟩, hm, hm2, hh, hc0, he⟩ := hc
  replace hm : (∃ j : ℤ, m = j) ∨ (I.lt 0 h₀ ∧ I.lt 0 e) :=
    hm.elim .inl fun h => hm2.imp_right fun h' => ⟨h, h'⟩
  obtain ⟨h0, ⟨h1, h2⟩, -⟩ := hF
  have hv := L.pow.ne_zero _ _ h1
  have key : P.powDefined h₀ m ∧ P.powDefined e m ∧ P.powDefined (d + e * x) m ∧
      P.pow (g + h₀ * x) m = P.pow h₀ m * (P.pow e m)⁻¹ * P.pow (d + e * x) m := by
    rcases hm with ⟨j, rfl⟩ | ⟨hh0, he0⟩
    · have q1 := L.int_pow (e := (j : 𝕜)) j hh rfl rfl
      have q2 := L.int_pow (e := (j : 𝕜)) j he rfl rfl
      have q3 := L.int_pow (e := (j : 𝕜)) j hv rfl rfl
      have q4 := L.int_pow (e := (j : 𝕜)) j (L.pow.ne_zero _ _ h0) rfl rfl
      refine ⟨q1.1, q2.1, q3.1, ?_⟩
      rw [q1.2, q2.2, q3.2, q4.2, ← inv_zpow, ← mul_zpow, ← mul_zpow]
      congr 1
      field_simp
      linear_combination hq
    · have hz : g + h₀ * x = h₀ * (h₀⁻¹ * (g + h₀ * x)) := (mul_inv_cancel_left₀ hh _).symm
      have hy : d + e * x = e * (h₀⁻¹ * (g + h₀ * x)) := by
        field_simp
        linear_combination -hq
      have q0 := pos _ _ _ (inv _ hh0) h0
      obtain ⟨q1, r1⟩ := L.alg.mul_base h₀ _ m (.inr hh0) (hz ▸ h0) q0
      obtain ⟨q2, r2⟩ := L.alg.mul_base e _ m (.inr he0) (pos _ _ _ he0 q0) q0
      refine ⟨q1, q2, hy ▸ pos _ _ _ he0 q0, ?_⟩
      rw [hy, r2, mul_assoc, inv_mul_cancel_left₀ (L.pow_ne q2), ← r1, ← hz]
  obtain ⟨d1, d2, d3, e1⟩ := key
  have p1 := L.exp_ln_mul (f * (a + b * I.ln (c * P.pow (d + e * x) n)) ^ 2) hF1
  have p2 := L.exp_ln_mul (a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * x) n) ^ 2) hF1
  have p3 := L.alg.combo L.pow 1 k 0 (m + 2 * a * b * f * n * I.ln F) d3 h1
    (by push_cast; linear_combination n * hk)
  have p4 := L.int_pow (e := 2 * a * b * f * I.ln F) k hc0 hk rfl
  have h3 := L.exp_int_mul k (I.ln (c * P.pow (d + e * x) n))
  rw [L.exp_ln _ h2, mul_zpow] at h3
  refine ⟨⟨⟨hF1, p3.1⟩, ⟨h1, h2⟩, p2.1⟩, ⟨⟨d1, hF1, p4.1⟩, d2, L.pow_ne d2⟩, ?_⟩
  have e2 : I.exp (f * (a + b * I.ln (c * P.pow (d + e * x) n)) ^ 2 * I.ln F) =
      I.exp (k * I.ln (c * P.pow (d + e * x) n)) *
        I.exp ((a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * x) n) ^ 2) * I.ln F) := by
    rw [← L.fn.exp_add]
    exact congrArg I.exp (by linear_combination I.ln (c * P.pow (d + e * x) n) * hk)
  rw [e1, p1.2, p2.2, p3.2, p4.2, e2, h3, zpow_one, zpow_zero]
  ring


theorem rule90_nondegenerate_fractional_real : rule90_nondegenerate.HoldsF .real := rule90_nondegenerate_linear LnLaws.real pos_mul_real inv_pos_real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule95_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule95.conditions rule95.body rule95.result rule95.integrals := by
  refine L.reduction_exp (derivative% rule95) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule95, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth,
    ExpSmooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := P.pow F (e * (c + d * x))) (e := n + -1) (r := P.pow (P.pow F (e
      * (c + d * x))) n * (P.pow F (e * (c + d * x)))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : d * e ≠ 0 := by
    rw [show d * e = d * e by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * e) (d * e) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.1) (Or.inl hn1)
  refine ⟨⟨⟨H7, H8⟩, ⟨H7, H8⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hb1⟩,
      ⟨fun _ => FnDeriv.ln lc H9 rfl, fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (e * (c + d * x)) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : a + b * P.pow (P.pow F (e * (c + d * x))) n ≠ 0 := (lc.ln_ne _ H9)
  generalize P.pow F (e * (c + d * x)) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.ln (a + b * X2) = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule95_v2fractional_real : CRule.HoldsFX rule95.heads rule95 .real :=
  ⟨by simp [Supported, rule95.heads], fun E _ =>
    rule95_reduction (Laws.realWith E) (LogCalc.realWith E) (ExpBase.real E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule95_v2fractional_complex : CRule.HoldsFX rule95.heads rule95 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule95.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule95_reduction (Laws.offLog E) (LogCalc.offLog E) (ExpBase.offLog E)

end

end OSR.Rubi.S2_3
