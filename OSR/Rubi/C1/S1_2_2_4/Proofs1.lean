module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_4

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1224c7_proof (I : Interp K) : AntiderivSubstHolds I "x" rule7.conditions rule7.body rule7.result rule7.integrals rule7.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rule7,Defined,eval,i2,i4,im,sq,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule7,Defined,eval,i2,i4,im,sq,hq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule7,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule7,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rule7,Defined,eval,i2,i4,im,sq,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule7,Defined,eval,i2,i4,im,sq,hq,hp]
      ring

theorem rule7_real : rule7.Holds .real := r1224c7_proof Interp.real

theorem rule7_complex : rule7.Holds .complex := r1224c7_proof Interp.complex

theorem r1224c8_proof (I : Interp K) : AntiderivSubstHolds I "x" rule8.conditions rule8.body rule8.result rule8.integrals rule8.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rule8,Defined,eval,i2,i4,im,sq,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule8,Defined,eval,i2,i4,im,sq,hq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule8,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule8,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rule8,Defined,eval,i2,i4,im,sq,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule8,Defined,eval,i2,i4,im,sq,hq,hp]
      ring

theorem rule8_real : rule8.Holds .real := r1224c8_proof Interp.real

theorem rule8_complex : rule8.Holds .complex := r1224c8_proof Interp.complex

theorem r1224c9_proof (I : Interp K) : AntiderivSubstHolds I "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [rule9,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rule9,Defined,eval,i2,i4,im,sq,hm,half,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rule9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rule9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule9,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring

theorem rule9_real : rule9.Holds .real := r1224c9_proof Interp.real

theorem rule9_complex : rule9.Holds .complex := r1224c9_proof Interp.complex

theorem r1224c10_proof (I : Interp K) : AntiderivSubstHolds I "x" rule10.conditions rule10.body rule10.result rule10.integrals rule10.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.upper I env (guards (.int Lp42OddWeight.upperHalf) (by simp [rule10,Lp42OddWeight.upperHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rule10,Defined,eval,i2,i4,im,sq,hm,half,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rule10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rule10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule10,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring

theorem rule10_real : rule10.Holds .real := r1224c10_proof Interp.real

theorem rule10_complex : rule10.Holds .complex := r1224c10_proof Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #19: rewriting as the same integral. -/
theorem rubi1224r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi1224r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi1224r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #20: rewriting as the same integral. -/
theorem rubi1224r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions
      rule16.body rule16.result
      rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule16_fractional_real : rule16.HoldsF .real :=
  rubi1224r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rubi1224r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.4 #23: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi1224r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule25.conditions
      rule25.body rule25.result
      rule25.integrals := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hn2, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 3 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rubi1224r23_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rubi1224r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 1.2.2.4 #24: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi1224r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule26.conditions
      rule26.body rule26.result
      rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, hn1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 3 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rubi1224r24_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rubi1224r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Release #7: the substitution `u = x^2`. -/
theorem r1224c7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule7.conditions rule7.body
      rule7.result rule7.integrals
      rule7.substs := by
  intro env _ t hF
  simp [rule7, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q"
    = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  have hq : a + b * t ^ 2 + c * (t ^ 2) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + b * x + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  rw [hq]
  field_simp

theorem rule7_fractional_real : rule7.HoldsF .real :=
  r1224c7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  r1224c7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #8: the substitution `u = x^2`. -/
theorem r1224c8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule8.conditions rule8.body
      rule8.result rule8.integrals
      rule8.substs := by
  intro env _ t hF
  simp [rule8, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  have hq : a + c * (t ^ 2) ^ 2 = a + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  rw [hq]
  field_simp

theorem rule8_fractional_real : rule8.HoldsF .real :=
  r1224c8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  r1224c8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #9: the substitution `u = x^2`. -/
theorem r1224c9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body
      rule9.result rule9.integrals
      rule9.substs := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p"
    = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  have hq : a + b * t ^ 2 + c * (t ^ 2) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + b * x + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hk' := (I.toInt?_eq _ _).1 hk
  have hX2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined x ((m + -1) * 2⁻¹) := by
    rw [hk']; exact K.int_defined_nhds (pow_ne_zero 2 ht) k
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast at hk' ⊢
    field_simp at hk'
    linear_combination hk'
  rw [hk', hm, K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul, hq]
  simp only [zpow_ofNat]
  field_simp

theorem rule9_fractional_real : rule9.HoldsF .real :=
  r1224c9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  r1224c9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #10: the substitution `u = x^2`. -/
theorem r1224c10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body
      rule10.result rule10.integrals
      rule10.substs := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env "q"
    = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  have hq : a + c * (t ^ 2) ^ 2 = a + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hk' : (m + -1) * 2⁻¹ = ((k - 1 : ℤ) : 𝕜) := by
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    push_cast
    linear_combination (I.toInt?_eq _ _).1 hk - mul_inv_cancel₀ h2
  have hX2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined x ((m + -1) * 2⁻¹) := by
    rw [hk']; exact K.int_defined_nhds (pow_ne_zero 2 ht) (k - 1)
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  have hm : m = ((2 * (k - 1) + 1 : ℤ) : 𝕜) := by
    push_cast at hk' ⊢
    field_simp at hk'
    linear_combination hk'
  rw [hk', hm, K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul, hq]
  simp only [zpow_ofNat]
  field_simp

theorem rule10_fractional_real : rule10.HoldsF .real :=
  r1224c10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  r1224c10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule21_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.reduction (derivative% rule21) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + b * x ^ 2 + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H9)
      (by ring) (rfl)
  have hz1 : f ^ (4 * k1 - 1) = (f ^ k1) ^ 4
      * f⁻¹ := zpow_shift (n := k1) H3 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination f * h)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_shift (n := k1) hn1 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (f * x) ^ (4 * k1 - 1) = (f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹))) 1 (4 * k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := f) (e := 4 * (k1 : 𝕜) + -1 * 1) (r := (f ^ k1) ^ 4 * f⁻¹) (4
      * k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  have hz3 : f ^ (4 * k1 - 2) = (f ^ k1) ^ 4
      * (f ^ 2)⁻¹ := zpow_shift (n := k1) H3 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hz4 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_shift (n := k1) hn1 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hb2 : (f * x) ^ (4 * k1 - 2) = (f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹))) 1 (4 * k1 - 2) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e
      * x ^ 2) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_shift (n := k1) hn1 4 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.int_pow (v := x) (e := 4 * (k1 : 𝕜)) (r := (x ^ k1) ^ 4) (4 * k1) (hn1)
      (by push_cast; ring) (hz5)
  have hp9 := L.int_pow (v := x) (e := 4 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 4 * (x ^ 2)⁻¹) (4
      * k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H3)))
          (inv_ne_zero (H3)))) (H2)⟩, mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + 4 * (k1 : 𝕜) + 2 * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_reduction Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_reduction Laws.complex

end

end OSR.Rubi.S1_2_2_4
