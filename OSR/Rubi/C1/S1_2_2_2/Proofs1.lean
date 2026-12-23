module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_2.Proofs3
public import OSR.Rubi.C1.S1_2_2_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OpenSubstitution
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_2

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.release4173_1_2_2_2_r16` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem r1222c16_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivSubstHoldsF I P "x" rule16.conditions rule16.body
      rule16.result rule16.integrals rule16.substs := by
  intro env hcs t hF
  simp [rule16, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, FractionalPower.substEnvF, FractionalPower.substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds
  have h4 : P.pow t 4 = P.pow (P.pow t 2) 2 := by
    have := K.pow_int t 4
    simp only [Int.cast_ofNat, zpow_ofNat] at this
    rw [this, K.pow_two, K.pow_two]; ring
  have hcont : Continuous fun w => a + b * w + c * P.pow w 2 := by
    simp only [K.pow_two]; fun_prop
  rw [h4] at hA0
  refine ⟨⟨by rw [hk']; exact K.int_defined_nhds hT2 k,
    (hcont.tendsto (P.pow t 2)).eventually (K.defined_nhds _ _ hA0)⟩, fun Φ h1 => ?_⟩
  have hsq : HasDerivAt (fun v => P.pow v 2) (2 * t) t := by
    have h : (fun v => P.pow v 2) = fun v => v ^ 2 := funext fun v => K.pow_two v
    rw [h]; simpa using hasDerivAt_pow 2 t
  convert ((h1.comp t hsq).const_mul (P.pow 2 (-1))) using 1
  · rfl
  have hk2 := hk'
  rw [K.pow_neg_one] at hk2
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk2
  rw [h4, hk', hm, K.pow_int, K.pow_int, K.pow_neg_one, zpow_add₀ hT, zpow_one, zpow_mul, zpow_two]
  generalize P.pow (a + b * P.pow t 2 + c * P.pow (P.pow t 2) 2) p = A
  rw [K.pow_two]
  field_simp

theorem rule16_fractional_real : rule16.HoldsF .real :=
  r1222c16_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  r1222c16_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1222c14_proof (I : Interp K) : AntiderivSubstHolds I "x" rule14.conditions rule14.body rule14.result rule14.integrals rule14.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule14,Defined,eval,i2,i4,im,sq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule14,Defined,eval,i2,i4,im,sq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0] with u d0
      simplifyExpr [rule14,Defined,eval,i2,i4,im,sq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule14,Defined,eval,i2,i4,im,sq,hp]
      ring

theorem rule14_real : rule14.Holds .real := r1222c14_proof Interp.real

theorem rule14_complex : rule14.Holds .complex := r1222c14_proof Interp.complex

theorem r1222c16_proof (I : Interp K) : AntiderivSubstHolds I "x" rule16.conditions rule16.body rule16.result rule16.integrals rule16.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [rule16,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule16,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rule16,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule16,Defined,eval,i2,i4,im,sq,hm,half,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0] with u wdom d0
      simplifyExpr [rule16,Defined,eval,i2,i4,im,sq,hm,half,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule16,Defined,eval,i2,i4,im,sq,hm,half,hp]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring

theorem rule16_real : rule16.Holds .real := r1222c16_proof Interp.real

theorem rule16_complex : rule16.Holds .complex := r1222c16_proof Interp.complex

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_2_2_r16 with non-degeneracy conditions (numerically checked) -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_2_r16_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18316
  description := "RUBI 1.2.2.2 #16"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#16"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule25_nondegenerate_real : rule25_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
    rule25_nondegenerate.result rule25_nondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, ivl3, ivl4,
        ivl5] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule25_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule25_nondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "d" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule25_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule25_nondegenerate.body →
      (m < 0 → (env "d" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule25_nondegenerate, Defined, eval, recEnv, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn0 hn4_0 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "d" * t)) ^ (m + 2) *
        ((env "b" * ((env "m" + (2 * env "p")) + 3)) +
        ((env "c" * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emm2, Toolkit.intValue_real_two, ivl4, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule25_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule25_nondegenerate.result) =
            fun w => ((((env "d" * w)) ^ (m + 1) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "d") * (env "m" + 1)))⁻¹) +
            ((-1) * (((env "a" * (env "d") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule25_nondegenerate, eval, recEnv, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule25_nondegenerate.body =
        ((env "d" * t)) ^ (m) * (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) :=
        by
      simp [rule25_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "d") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" * t)) ^ m = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" * t)) ^ (m + 1) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" * t)) ^ (m + 2) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "d" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" * t)) ^ m = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" * t)) ^ (m + 1) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" * t)) ^ (m + 2) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" * t)) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule25_nondegenerate_complex : rule25_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
    rule25_nondegenerate.result rule25_nondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, ivl3, ivl4,
        ivl5] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule25_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule25_nondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval,
      h0] at hc4
  have hn4_1 : env "d" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval,
      h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval,
      h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule25_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule25_nondegenerate.body →
      (m < 0 → (env "d" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule25_nondegenerate, Defined, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn0 hn4_0 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "d" * t)) ^ (m + 2) *
        ((env "b" * ((env "m" + (2 * env "p")) + 3)) +
        ((env "c" * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule25_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule25_nondegenerate.result) =
            fun w => ((((env "d" * w)) ^ (m + 1) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "d") * (env "m" + 1)))⁻¹) +
            ((-1) * (((env "a" * (env "d") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule25_nondegenerate, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule25_nondegenerate.body =
        ((env "d" * t)) ^ (m) * (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) :=
        by
      simp [rule25_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "d") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" * t)) ^ m = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" * t)) ^ (m + 1) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" * t)) ^ (m + 2) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "d" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" * t)) ^ m = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" * t)) ^ (m + 1) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" * t)) ^ (m + 2) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" * t)) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.2 #r1222c1: taking `x^2` out of the binomial. -/
theorem rule1_fractional_real : rule1.HoldsF .real := by
  show Toolkit.r1222c1.HoldsF .real
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Toolkit.r1222c1.conditions
    Toolkit.r1222c1.body Toolkit.r1222c1.result
      Toolkit.r1222c1.integrals
  intro env hcs t hF
  simp [Toolkit.r1222c1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (Interp.real.toInt?_eq _ _).1 hk
  have hf : ∀ x : ℝ, b * x ^ 2 + c * x ^ 4 = x ^ 2 * (b + c * x ^ 2) := fun x => by ring
  have hdx := h1.mono fun x h => mul_ne_zero_iff.1 (Toolkit.base_ne_zero_of_powDefined h)
  have d0 := hdx.self_of_nhds.1
  have hn : ∀ᶠ x in 𝓝 t, b + c * x ^ 2 ≠ 0 := h2.mono fun x h =>
    right_ne_zero_of_mul (by rw [← hf]; exact Toolkit.base_ne_zero_of_powDefined h)
  refine ⟨⟨h1.mono fun x h => ?_, hn.mono fun x h => Or.inr ⟨h, k, rfl⟩⟩, fun Φ i =>
    ⟨⟨Or.inr ⟨d0, 2 * k, by push_cast; ring⟩, Or.inl ?_⟩, (i.const_mul _).congr_deriv ?_⟩⟩
  · simpa using shift_r (2 * k) h
  · exact S1.pow_ne (Or.inr ⟨d0, 2 * k, by push_cast; ring⟩)
  have e2 : PowerExt.real.pow (d * t) (m + 2 * k) = PowerExt.real.pow (d * t) m * (d * t) ^ (2 * k)
    :=
    PowerCalc.real.pow_eq (2 * k) (Toolkit.base_ne_zero_of_powDefined h1.self_of_nhds) (by push_cast; ring)
  have e3 : PowerExt.real.pow d (2 * k) = d ^ (2 * k) := by
    have := S1.zpow_r d (2 * k)
    push_cast at this
    exact this
  have t0 := hdx.self_of_nhds.2
  rw [e2, e3, S1.zpow_r, S1.zpow_r, hf, mul_zpow, mul_zpow, ← zpow_natCast t 2, ← zpow_mul]
  have := zpow_ne_zero (2 * k) d0
  field_simp
  push_cast
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #7: raising `m` by 4 and lowering `p` by 1. -/
theorem r1222c7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body rule7.result
      rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 2 * p + 1 = 0 := by grind
  have hg3 : ¬(d) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (b * t ^ 2 + c * t ^ 4) p /
    (b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 4) = P.pow (d * t) m * (d * t) ^ 4 :=
    K.pow_shift hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 4) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule7_fractional_real : rule7.HoldsF .real :=
  r1222c7_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  r1222c7_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.2 #8: raising `m` by 2 and lowering `p` by 1. -/
theorem r1222c8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions
      rule8.body rule8.result
      rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (b * t ^ 2 + c * t ^ 4) p /
    (b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule8_fractional_real : rule8.HoldsF .real :=
  r1222c8_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  r1222c8_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.2 #15: rewriting as the same integral. -/
theorem r1222c15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule15_fractional_real : rule15.HoldsF .real :=
  r1222c15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  r1222c15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.2 #19: raising `m` by 2 and lowering `p` by 1. -/
theorem r1222c19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule19_fractional_real : rule19.HoldsF .real :=
  r1222c19_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  r1222c19_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 1.2.2.2 #21: lowering `m` by 2 and raising `p` by 1. -/
theorem r1222c21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Toolkit.r1222c21.conditions
      Toolkit.r1222c21.body Toolkit.r1222c21.result
      Toolkit.r1222c21.integrals := by
  intro env hcs t hF
  simp [Toolkit.r1222c21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2, -, hi1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule21_fractional_real : rule21.HoldsF .real := by
  show Toolkit.r1222c21.HoldsF .real
  exact r1222c21_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule21_fractional_complex : rule21.HoldsF .complex := by
  show Toolkit.r1222c21.HoldsF .complex
  exact r1222c21_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 1.2.2.2 #22: lowering `m` by 4 and raising `p` by 1. -/
theorem r1222c22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, ho1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule22_fractional_real : rule22.HoldsF .real :=
  r1222c22_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  r1222c22_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c18` with the conditions `c ≠ 0`, `m + 4 p + 1 ≠ 0` and `m + 4 p - 1 ≠ 0`. -/
def rule18_nondegenerate : CRule :=
  { Toolkit.r1222c18 with
    id := Toolkit.r1222c18.id ++ "_nondegenerate"
    conditions := Toolkit.r1222c18.conditions ++ [.ne (.var "c") (.int 0), .ne (.app2
      .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0), .ne (.app2
      .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1)) (.int
      1))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #18: lowering `m` by 2 and `p` by 1. -/
theorem r1222c18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions
      rule18_nondegenerate.body
        rule18_nondegenerate.result
      rule18_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule18_nondegenerate, Toolkit.r1222c18, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hi1, -, hn2, hn3, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 1 = w2 at *
  generalize hw3 : m + 4 * p + -1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
  r1222c18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF .complex
  :=
  r1222c18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c23` with the condition `a ≠ 0`. -/
def rule23_nondegenerate : CRule :=
  { Toolkit.r1222c23 with
    id := Toolkit.r1222c23.id ++ "_nondegenerate"
    conditions := Toolkit.r1222c23.conditions ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #23: raising `p` by 1. -/
theorem r1222c23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body
        rule23_nondegenerate.result
      rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, Toolkit.r1222c23, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hd1.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  r1222c23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex
  :=
  r1222c23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c24` with the condition `c ≠ 0`. -/
def rule24_nondegenerate : CRule :=
  { rule24 with
    id := rule24.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "m") (.int 3),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #24: lowering `m` by 4. -/
theorem r1222c24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body
        rule24_nondegenerate.result
      rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, rule24, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hn2, hi1, -, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real :=
  r1222c24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex
  :=
  r1222c24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1222c3` with the condition `c ≠ 0`. -/
def rule3_nondegenerate : CRule :=
  { rule3 with
    id := rule3.id ++ "_nondegenerate"
    conditions := [.nint (.var "p"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #3: lowering `m` by 2. -/
theorem r1222c3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
        rule3_nondegenerate.result
      rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, rule3, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  r1222c3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  r1222c3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1222c4` with the conditions `b ≠ 0` and `p + 1 ≠ 0`. -/
def rule4_nondegenerate : CRule :=
  { rule4 with
    id := rule4.id ++ "_nondegenerate"
    conditions := [.nint (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #4: closed form. -/
theorem r1222c4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
        rule4_nondegenerate.result := by
  intro env hcs t hF
  simp [rule4_nondegenerate, rule4, CondF, DefinedF,
    evalF] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  r1222c4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  r1222c4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1222c5` with the condition `b ≠ 0`. -/
def rule5_nondegenerate : CRule :=
  { rule5 with
    id := rule5.id ++ "_nondegenerate"
    conditions := [.nint (.var "p"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #5: raising `m` by 2. -/
theorem r1222c5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
        rule5_nondegenerate.result
      rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, rule5, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  r1222c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  r1222c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1222c9` with the condition `c ≠ 0`. -/
def rule9_nondegenerate : CRule :=
  { rule9 with
    id := rule9.id ++ "_nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 2)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #9: lowering `m` by 4 and raising `p` by 1. -/
theorem r1222c9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
        rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, rule9, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  r1222c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  r1222c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c10` with the condition `b ≠ 0`. -/
def rule10_nondegenerate : CRule :=
  { rule10 with
    id := rule10.id ++ "_nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #10: lowering `m` by 2 and raising `p` by 1. -/
theorem r1222c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
        rule10_nondegenerate.result
      rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, rule10, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  r1222c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex
  :=
  r1222c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c11` with the condition `c ≠ 0`. -/
def rule11_nondegenerate : CRule :=
  { rule11 with
    id := rule11.id ++ "_nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #11: lowering `m` by 2. -/
theorem r1222c11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions
      rule11_nondegenerate.body
        rule11_nondegenerate.result
      rule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule11_nondegenerate, rule11, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
  r1222c11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex
  :=
  r1222c11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1222c12` with the condition `b ≠ 0`. -/
def rule12_nondegenerate : CRule :=
  { rule12 with
    id := rule12.id ++ "_nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #12: raising `m` by 2. -/
theorem r1222c12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions
      rule12_nondegenerate.body
        rule12_nondegenerate.result
      rule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule12_nondegenerate, rule12, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 2 * p + 1 = 0 := by grind
  have hg2 : ¬d ^ 2 = 0 := by grind
  have hg3 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  r1222c12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex
  :=
  r1222c12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule25_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.reduction (derivative% rule25) rfl (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d * x) (e := m + 2) (r := P.pow (d * x) m * (d * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * d ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * d ^ 2 * (m + 1) = a * (m + 1) * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d * x) m = X2 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule25_fractional_real : rule25.HoldsF .real := rule25_reduction Laws.real .real

theorem rule25_fractional_complex : rule25.HoldsF .complex := rule25_reduction Laws.complex .complex

theorem rule14_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule14.x rule14.conditions rule14.body rule14.result rule14.integrals
        rule14.substs := by
  refine antiderivSubstHoldsF_open (x := "x") (N := "I1") (by decide) fun env _ =>
    ⟨2⁻¹, fun v => v ^ 2, fun v hF => ?_⟩
  simp only [rule14, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e : env "a" + env "b" * v ^ 2 + env "c" * v ^ 4 =
      env "a" + env "b" * v ^ 2 + env "c" * (v ^ 2) ^ 2 := by ring
  rw [e] at hF ⊢
  refine ⟨?_, 2 * v, by simpa using hasDerivAt_pow 2 v, by ring⟩
  have hc : ContinuousAt (fun u => env "a" + env "b" * u + env "c" * u ^ 2) (v ^ 2) := by fun_prop
  exact hc.eventually (L.pow.defined_nhds _ _ hF)

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_subst Laws.real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_subst Laws.complex

end

end OSR.Rubi.S1_2_2_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_2.rule10_fractional_complex : OSR.Rubi.S1_2_2_2.rule10.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule10, OSR.Rubi.S1_2_2_2.rule10_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule10_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule10_fractional_real : OSR.Rubi.S1_2_2_2.rule10.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule10, OSR.Rubi.S1_2_2_2.rule10_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule10_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule11_fractional_complex : OSR.Rubi.S1_2_2_2.rule11.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule11, OSR.Rubi.S1_2_2_2.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule11_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule11_fractional_real : OSR.Rubi.S1_2_2_2.rule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule11, OSR.Rubi.S1_2_2_2.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule11_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule12_fractional_complex : OSR.Rubi.S1_2_2_2.rule12.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule12_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule12, OSR.Rubi.S1_2_2_2.rule12_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule12_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule12_fractional_real : OSR.Rubi.S1_2_2_2.rule12.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule12_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule12, OSR.Rubi.S1_2_2_2.rule12_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule12_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule20_fractional_complex : OSR.Rubi.S1_2_2_2.rule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.listRule11) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule20, OSR.Rubi.S1_2_2_2.listRule11]) (by simp)
    OSR.Rubi.S1_2_2_2.listRule11_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule20_fractional_real : OSR.Rubi.S1_2_2_2.rule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.listRule11) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule20, OSR.Rubi.S1_2_2_2.listRule11]) (by simp)
    OSR.Rubi.S1_2_2_2.listRule11_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule23_fractional_complex : OSR.Rubi.S1_2_2_2.rule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule23, OSR.Rubi.S1_2_2_2.rule23_nondegenerate, OSR.Toolkit.r1222c23]) (by simp)
    OSR.Rubi.S1_2_2_2.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule23_fractional_real : OSR.Rubi.S1_2_2_2.rule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule23, OSR.Rubi.S1_2_2_2.rule23_nondegenerate, OSR.Toolkit.r1222c23]) (by simp)
    OSR.Rubi.S1_2_2_2.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule24_fractional_complex : OSR.Rubi.S1_2_2_2.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule24, OSR.Rubi.S1_2_2_2.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule24_fractional_real : OSR.Rubi.S1_2_2_2.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule24, OSR.Rubi.S1_2_2_2.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule3_fractional_complex : OSR.Rubi.S1_2_2_2.rule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule3, OSR.Rubi.S1_2_2_2.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule3_fractional_real : OSR.Rubi.S1_2_2_2.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule3, OSR.Rubi.S1_2_2_2.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule4_fractional_complex : OSR.Rubi.S1_2_2_2.rule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule4_nondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_2.rule4, OSR.Rubi.S1_2_2_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [OSR.Rubi.S1_2_2_2.rule4])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_2.rule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule4_fractional_real : OSR.Rubi.S1_2_2_2.rule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule4_nondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_2.rule4, OSR.Rubi.S1_2_2_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [OSR.Rubi.S1_2_2_2.rule4])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_2.rule4_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule5_fractional_complex : OSR.Rubi.S1_2_2_2.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule5, OSR.Rubi.S1_2_2_2.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule5_fractional_real : OSR.Rubi.S1_2_2_2.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule5, OSR.Rubi.S1_2_2_2.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule9_fractional_complex : OSR.Rubi.S1_2_2_2.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule9, OSR.Rubi.S1_2_2_2.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.rule9_fractional_real : OSR.Rubi.S1_2_2_2.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.rule9, OSR.Rubi.S1_2_2_2.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_2.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.listRule14_fractional_complex : OSR.Rubi.S1_2_2_2.listRule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule14, OSR.Rubi.S1_2_2_2.rule23_nondegenerate, OSR.Toolkit.r1222c23]) (by simp)
    OSR.Rubi.S1_2_2_2.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.listRule14_fractional_real : OSR.Rubi.S1_2_2_2.listRule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule14, OSR.Rubi.S1_2_2_2.rule23_nondegenerate, OSR.Toolkit.r1222c23]) (by simp)
    OSR.Rubi.S1_2_2_2.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.rule25_complex : OSR.Rubi.S1_2_2_2.rule25.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_2.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_2.rule25, OSR.Rubi.S1_2_2_2.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_2.rule25_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_2.rule25_real : OSR.Rubi.S1_2_2_2.rule25.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_2.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_2.rule25, OSR.Rubi.S1_2_2_2.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule25])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_2.rule25_nondegenerate_real

theorem OSR.Rubi.S1_2_2_2.listRule8_complex : OSR.Rubi.S1_2_2_2.listRule8.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_2.rule16) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule8, OSR.Rubi.S1_2_2_2.rule16]) (by simp)
    OSR.Rubi.S1_2_2_2.rule16_complex

theorem OSR.Rubi.S1_2_2_2.listRule8_fractional_complex : OSR.Rubi.S1_2_2_2.listRule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule16) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule8, OSR.Rubi.S1_2_2_2.rule16]) (by simp)
    OSR.Rubi.S1_2_2_2.rule16_fractional_complex

theorem OSR.Rubi.S1_2_2_2.listRule8_fractional_real : OSR.Rubi.S1_2_2_2.listRule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule16) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule8, OSR.Rubi.S1_2_2_2.rule16]) (by simp)
    OSR.Rubi.S1_2_2_2.rule16_fractional_real

theorem OSR.Rubi.S1_2_2_2.listRule8_real : OSR.Rubi.S1_2_2_2.listRule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_2.rule16) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule8, OSR.Rubi.S1_2_2_2.rule16]) (by simp)
    OSR.Rubi.S1_2_2_2.rule16_real
