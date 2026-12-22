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
public import OSR.FractionalPower.HalfPowers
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
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus

def rule43_nondegenerate : CRule := {rule43 with
  id := rule43.id ++ "_nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.release4173_1_1_2_8_r43_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem r1128c43Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" rule43_nondegenerate.conditions rule43_nondegenerate.body
      rule43_nondegenerate.result rule43_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule43_nondegenerate, rule43, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p at *
  obtain ⟨hE, hA⟩ := hF
  refine ⟨⟨⟨hE, hA⟩, hE.mono fun v hv => K.defined_add_one hv, hA⟩, fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  have hEn := K.ne_zero _ _ hE.self_of_nhds
  have hi := K.mul_pow_neg_one hcs
  convert (h1.const_mul c).add (h2.const_mul (d * P.pow e (-1))) using 1
  generalize P.pow e (-1) = Di at hi ⊢
  rw [K.pow_add_one m hEn]
  generalize P.pow (e * t) m = X, P.pow (a + b * P.pow t 2) p = Y
  linear_combination (-(X * Y * d * t)) * hi

theorem rule43_nondegenerate_fractional_real : rule43_nondegenerate.HoldsF .real :=
  r1128c43Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule43_nondegenerate_fractional_complex : rule43_nondegenerate.HoldsF .complex :=
  r1128c43Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem extractScale_holds (C : Calc I) : rule43_scale.HoldsIn I := by
  show AntiderivRecHolds I "x" rule43_scale.conditions rule43_scale.body rule43_scale.result rule43_scale.integrals
  refine antiderivRec_lin2 C _ (Toolkit.Statements.evenBinomial_weight (.var "m")) (Toolkit.Statements.evenBinomial_weight (Toolkit.Statements.increment "m"))
    (Toolkit.Statements.evenBinomial_coeff "c") (Toolkit.Statements.evenBinomial_coeff "d") (by decide) (by decide) ?_
  intro env _ t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rule43_scale, Toolkit.Statements.evenPower, Defined, eval, hm] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rule43_scale, Toolkit.Statements.evenPower, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rule43_scale, Toolkit.Statements.evenPower, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule43_scale, Toolkit.Statements.linearParts_affine, Toolkit.Statements.evenBinomial_weight, Toolkit.Statements.evenBinomial_coeff, Toolkit.Statements.evenPower, Toolkit.Statements.increment,
    Defined, Ok, eval, Expr.varList, hm, hp, Toolkit.affineTransfer_readNext hm, two]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower t m (by grind), mul_zpow]
  ring

theorem rule43_scale_real : rule43_scale.Holds .real :=
  extractScale_holds Calc.real

theorem rule43_scale_complex : rule43_scale.Holds .complex :=
  extractScale_holds Calc.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule41_real : rule41.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rule41,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < t := by tauto
  have sq : (Real.sqrt (t))^2 = t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt (t))^4 = (t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (1:ℝ)≠0 := by norm_num
  have residue : 0<((env "a")+((env "b")*((Real.sqrt (t))^4))) := by
    simplifyExpr [sq,fourth]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "a")+((env "b")*(u^4)))) (Real.sqrt (t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [rule41,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rule41] at eq
      subst g
      simplifyExpr [rule41,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule41.substs "x" "I1" t), _
      have eq : substAt Interp.real env rule41.substs "x" "I1" t=(Real.sqrt (t)) := by simplifyExpr [rule41,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rule41,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      exact ⟨le_of_lt hu,hu⟩
  · intro Φ deriv
    have slope := deriv (rule41.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rule41,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>z) (1:ℝ) t := by exact hasDerivAt_id t
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule41,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',substEnv,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rule41,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',substEnv,Function.comp_def]
      · simplifyExpr [rule41,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        field_simp [*]

theorem rule39_real : rule39.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rule39,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < (env "e")*t := by tauto
  have sq : (Real.sqrt ((env "e")*t))^2 = (env "e")*t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt ((env "e")*t))^4 = ((env "e")*t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (env "e")≠0 := by intro eq;rw [eq,zero_mul] at pos;exact lt_irrefl _ pos
  have residue : (((env "a")*((env "e")^2))+((env "b")*((Real.sqrt ((env "e")*t))^4)))≠0 := by
    simplifyExpr [sq,fourth]
    have nzP : env "a"+env "b"*t^2≠0 := by tauto
    convert mul_ne_zero (pow_ne_zero 2 nz) nzP using 1
    ring
  have cv : ContinuousAt (fun u:ℝ=>(((env "a")*((env "e")^2))+((env "b")*(u^4)))) (Real.sqrt ((env "e")*t)) := by fun_prop
  have nearH := cv.eventually_ne residue
  constructor
  · intro i mem
    simp only [rule39,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rule39] at eq
      subst g
      simplifyExpr [rule39,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule39.substs "x" "I1" t), _
      have eq : substAt Interp.real env rule39.substs "x" "I1" t=(Real.sqrt ((env "e")*t)) := by simplifyExpr [rule39,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rule39,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      try dsimp at hu
      exact hu
  · intro Φ deriv
    have slope := deriv (rule39.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rule39,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>(env "e")*z) (env "e") t := by simpa using (hasDerivAt_id t).const_mul (env "e")
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule39,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',substEnv,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rule39,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',substEnv,Function.comp_def]
      · simplifyExpr [rule39,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        have nzP : env "a"+env "b"*t^2≠0 := by tauto
        have hscale : env "a"*env "e"^2+env "b"*(env "e"*t)^2 = env "e"^2*(env "a"+env "b"*t^2) := by ring
        rw [hscale]
        field_simp [*]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem r1128c43Nondeg_proof (I : Interp K) : AntiderivRecHolds I "x" rule43_nondegenerate.conditions rule43_nondegenerate.body rule43_nondegenerate.result rule43_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rule43_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule43_nondegenerate,rule43,Cond.Holds,Defined,eval,i2,im] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule43_nondegenerate,rule43,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rule43_nondegenerate,rule43,Defined,eval,im,i2,i3,i4,hm,hp] at hs
  have vp := (I.toInt?_eq _ _).1 hp
  have sm : I.toInt? (env "m"+(1:K))=some (jm+(1:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  constructor
  · intro j mem
    esimp [rule43_nondegenerate,rule43,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule43_nondegenerate,rule43,Defined,eval,im,i2,i3,i4,hm,hp,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule43_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule43_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule43_nondegenerate,rule43,Defined,eval,im,i2,i3,i4,hm,hp,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule43_nondegenerate,rule43,Defined,eval,im,i2,i3,i4,hm,hp,sm,recEnv,nz]
    · have h := (h1.const_mul ((env "c"))).add (h2.const_mul (((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule43_nondegenerate,rule43,Defined,eval,im,i2,i3,i4,hm,hp,sm] at hs
      convert h using 1
      · funext z
        esimp [rule43_nondegenerate,rule43,Defined,eval,im,i2,i3,i4,hm,hp,sm,recEnv]
      · esimp [rule43_nondegenerate,rule43,Defined,eval,im,i2,i3,i4,hm,hp,sm]
        have dom : jm<0 → (env "e"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "e"≠0 ∧ t≠0 by tauto)
        rw [Lp41ShiftedPower.next (env "e"*t) jm dom]
        field_simp [nz]

theorem rule43_nondegenerate_real : rule43_nondegenerate.Holds .real := r1128c43Nondeg_proof _

theorem rule43_nondegenerate_complex : rule43_nondegenerate.Holds .complex := r1128c43Nondeg_proof _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #97: splitting into two integrals. -/
theorem rubi1128r97_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions
      rule27.body rule27.result
      rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow t (m + 1) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  field_simp

theorem rule27_fractional_real : rule27.HoldsF .real :=
  rubi1128r97_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  rubi1128r97_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.8 #99: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi1128r99_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬m + 2 = 0 := by grind
  have hg4 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_id' t).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule31_fractional_real : rule31.HoldsF .real :=
  rubi1128r99_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule31_fractional_complex : rule31.HoldsF .complex :=
  rubi1128r99_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus

/-- `rubi1128r29` with the conditions `a ≠ 0` and `b ≠ 0`. -/
def rule29_nondegenerate : CRule :=
  { rule29 with
    id := rule29.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #29: lowering `m` by 1 and raising `p` by 1. -/
theorem rubi1128r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions
      rule29_nondegenerate.body
        rule29_nondegenerate.result
      rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, rule29, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF .real
  :=
  rubi1128r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule29_nondegenerate_fractional_complex : rule29_nondegenerate.HoldsF
  .complex :=
  rubi1128r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r103` with the conditions `a ≠ 0` and `b ≠ 0`. -/
def rule35_nondegenerate : CRule :=
  { rule35 with
    id := rule35.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #103: lowering `m` by 1 and raising `p` by 1. -/
theorem rubi1128r103Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule35_nondegenerate.conditions
      rule35_nondegenerate.body
        rule35_nondegenerate.result
      rule35_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule35_nondegenerate, rule35, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule35_nondegenerate_fractional_real : rule35_nondegenerate.HoldsF
  .real :=
  rubi1128r103Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule35_nondegenerate_fractional_complex : rule35_nondegenerate.HoldsF
  .complex :=
  rubi1128r103Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r106` with the condition `a ≠ 0`. -/
def rule38_nondegenerate : CRule :=
  { rule38 with
    id := rule38.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #106: raising `m` by 1. -/
theorem rubi1128r106Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions
      rule38_nondegenerate.body
        rule38_nondegenerate.result
      rule38_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule38_nondegenerate, rule38, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule38_nondegenerate_fractional_real : rule38_nondegenerate.HoldsF
  .real :=
  rubi1128r106Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule38_nondegenerate_fractional_complex : rule38_nondegenerate.HoldsF
  .complex :=
  rubi1128r106Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r98` with the conditions `a ≠ 0` and `p + 1 ≠ 0`. -/
def rule30_nondegenerate : CRule :=
  { rule30 with
    id := rule30.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)] ++ [.ne (.var "a") (.int 0), .ne
      (.app2 .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #98: raising `m` by 1. -/
theorem rubi1128r98Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
        rule30_nondegenerate.result
      rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, rule30, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real
  :=
  rubi1128r98Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF
  .complex :=
  rubi1128r98Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r104` with the condition `a ≠ 0`. -/
def rule36_nondegenerate : CRule :=
  { rule36 with
    id := rule36.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #104: raising `p` by 1. -/
theorem rubi1128r104Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body
        rule36_nondegenerate.result
      rule36_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule36_nondegenerate, rule36, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_id' t).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF
  .real :=
  rubi1128r104Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF
  .complex :=
  rubi1128r104Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.linearParts_affine _root_.OSR.Toolkit.Statements.evenPower
  _root_.OSR.Toolkit.Statements.evenBinomial_weight _root_.OSR.Toolkit.Statements.evenBinomial_coeff _root_.OSR.Rubi.S1_1_2_8.rule52 _root_.OSR.Rubi.S1_1_2_8.rule72
  _root_.OSR.Rubi.S1_1_2_8.rule94 _root_.OSR.Rubi.S1_1_2_8.rule106
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem real_root (u : ℝ) (hu : Interp.real.rootDefined u 2)
    (h0 : Interp.real.root u 2 ≠ 0) : Interp.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.real.root w 2) (1 / (2 * Interp.real.root u 2)) u := by
  simp only [Interp.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

theorem complex_root (u : ℂ) (hu : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) : Interp.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.complex.root w 2) (1 / (2 * Interp.complex.root u 2)) u := by
  simp only [Interp.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, FnC.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymDeriv.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

theorem real_near (u : ℝ) (hu : Interp.real.rootDefined u 2)
  (h0 : Interp.real.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, Interp.real.rootDefined w 2 ∧ Interp.real.root w 2 ≠ 0 := by
  simp only [Interp.real] at hu h0 ⊢
  have hp : 0 < u := lt_of_le_of_ne hu.2 fun h => h0 (by simp [← h])
  filter_upwards [lt_mem_nhds hp] with w hw
  exact ⟨⟨hu.1, hw.le⟩, (Real.sqrt_pos.2 hw).ne'⟩

theorem complex_near (u : ℂ) (hu : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, Interp.complex.rootDefined w 2 ∧ Interp.complex.root w 2 ≠ 0 := by
  simp only [Interp.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, FnC.sqrt])
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with w hw
  exact ⟨⟨hu.1, Or.inl hw⟩, SymDeriv.FnC.sqrt_ne_zero hw⟩

/-- Release #39: the substitution `u = sqrt (e x)`. -/
theorem r1128c39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u) :
    AntiderivSubstHoldsF I P "x" rule39.conditions rule39.body
      rule39.result rule39.integrals rule39.substs := by
  intro env _ t hF
  simp [rule39, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hR, hD⟩ := hF
  obtain ⟨hR0, hA0⟩ : I.root (e * t) 2 ≠ 0 ∧ a + b * t ^ 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have he : e ≠ 0 := fun h => pow_ne_zero 2 hR0 (by rw [hr2, h, zero_mul])
  have h4 : a * e ^ 2 + b * I.root (e * t) 2 ^ 4 = e ^ 2 * (a + b * t ^ 2) := by
    rw [show I.root (e * t) 2 ^ 4 = (I.root (e * t) 2 ^ 2) ^ 2 by ring, hr2]; ring
  have hc : ContinuousAt (fun u : 𝕜 => a * e ^ 2 + b * u ^ 4) (I.root (e * t) 2) := by fun_prop
  have hne := hc.eventually_ne (h4 ▸ mul_ne_zero (pow_ne_zero 2 he) hA0)
  refine ⟨⟨hR, hne.mono fun u h => Or.inl h⟩, fun Φ hΦ => ?_⟩
  have di : HasDerivAt (fun v => e * v) e t := by simpa using (hasDerivAt_id' t).const_mul e
  convert (hΦ.comp t (dr.comp t di)).const_mul 2 using 1
  · rfl
  rw [h4, hr2]
  generalize I.root (e * t) 2 = R at *
  generalize a + b * t ^ 2 = A at *
  field_simp

theorem rule39_fractional_real : rule39.HoldsF .real :=
  r1128c39_holdsF Interp.real PowerExt.real PowerCalc.real real_root

theorem rule39_fractional_complex : rule39.HoldsF .complex :=
  r1128c39_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root

/-- Release #41: the substitution `u = sqrt x`. -/
theorem r1128c41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    AntiderivSubstHoldsF I P "x" rule41.conditions rule41.body
      rule41.result rule41.integrals rule41.substs := by
  intro env _ t hF
  simp [rule41, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  obtain ⟨hR0, hQ0⟩ : I.root t 2 ≠ 0 ∧ I.root (a + b * t ^ 2) 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have h4 : a + b * I.root t 2 ^ 4 = a + b * t ^ 2 := by
    rw [show I.root t 2 ^ 4 = (I.root t 2 ^ 2) ^ 2 by ring, hr2]
  have hc : ContinuousAt (fun u : 𝕜 => a + b * u ^ 4) (I.root t 2) := by fun_prop
  have hn := hc.eventually (h4 ▸ near _ hQ.self_of_nhds hQ0)
  refine ⟨⟨hR, hn.mono fun u h => h.1, hn.mono fun u h => Or.inl h.2⟩, fun Φ hΦ => ?_⟩
  convert (hΦ.comp t dr).const_mul 2 using 1
  · rfl
  rw [h4, hr2]
  generalize I.root t 2 = R at *
  generalize I.root (a + b * t ^ 2) 2 = Q at *
  field_simp

theorem rule41_fractional_real : rule41.HoldsF .real :=
  r1128c41_holdsF Interp.real PowerExt.real PowerCalc.real real_root real_near

theorem rule41_fractional_complex : rule41.HoldsF .complex :=
  r1128c41_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root complex_near

/-- Release #43 with the scale taken out: at `a = 1`, `e = -1`, `m = 1/2`, all other constants `0`
and `x = -1` the integrand is defined, but the integrals contain `x^(1/2)` and `x^(3/2)`. -/
theorem rule43_scale_fractional_counterexample_real :
    ¬rule43_scale.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else
    if s = "m" then 1 / 2 else 0
  have hcs : ∀ c ∈ rule43_scale.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule43_scale]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      rule43_scale.body := by
    simp [rule43_scale, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℝ), x < 0 := gt_mem_nhds (by norm_num)
    exact ⟨h0.mono fun x h => Or.inl h, Eventually.of_forall fun x =>
      Or.inl ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule43_scale, DefinedF, evalF, env, PowerExt.real, Interp.real,
    Function.update] at hI
  rcases hI.1 with h | h
  · linarith
  · exact Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num) h

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rule43_scale_fractional_counterexample_complex :
    ¬rule43_scale.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then -1 else
    if s = "m" then 1 / 2 else 0
  have hcs : ∀ c ∈ rule43_scale.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [rule43_scale]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      rule43_scale.body := by
    simp [rule43_scale, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℂ), -x ∈ Complex.slitPlane :=
      continuous_neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    exact ⟨h0.mono fun x h => Or.inl h, Eventually.of_forall fun x =>
      Or.inl ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule43_scale, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
    Function.update] at hI
  rcases hI.1 with h | h
  · simp [Complex.mem_slitPlane_iff] at h
    linarith
  · exact Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num) h

/-- Release #48: at `a = c = 0`, `b = d = m = 1`, `n = -1`, `p = 3/2` and `x = 1` the integrand
`x x^(-1) (x^2)^(3/2)` is defined, but the result contains `0^(-1)`. -/
theorem rule48_fractional_counterexample_real : ¬rule48.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ rule48.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule48, CondF, DefinedF, evalF, env, PowerExt.real, Interp.real]
    refine ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Real.rpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      rule48.body := by
    simp [rule48, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h0.mono fun x h => Or.inl (pow_pos h 2)⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℝ → ℝ, ∀ i ∈ rule48.integrals,
      HasDerivAt (Φ i.1) (evalF Interp.real PowerExt.real (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalF Interp.real PowerExt.real (Function.update env "x" 1)
      ((rule48.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [rule48, DefinedF, evalF, recEnv, env, PowerExt.real, Interp.real,
    Function.update] at hG

/-- The same constants over `ℂ`. -/
theorem rule48_fractional_counterexample_complex : ¬rule48.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ rule48.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [rule48, CondF, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
    refine ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      rule48.body := by
    simp [rule48, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
      (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h1.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rule48.integrals,
      HasDerivAt (Φ i.1)
        (evalF Interp.complex PowerExt.complex (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalF Interp.complex PowerExt.complex (Function.update env "x" 1)
      ((rule48.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [rule48, DefinedF, evalF, recEnv, env, PowerExt.complex, Interp.complex,
    Function.update] at hG

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule50_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.reduction (derivative% rule50) rfl (by decide) fun env hc x hF => ?_
  simp only [rule50, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, hq2, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k2 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k2 - 1) H8 (by push_cast; ring)
  have hz1 : b ^ (-k2 - 2) = (b ^ k2)⁻¹
      * (b ^ 2)⁻¹ := zpow_shift (n := k2) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (-c + d * x) ^ (-k2 - 2) = ((-c + d * x) ^ k2)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k2) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k2 - 2) = ((c + d * x) ^ k2)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k2 + 4) = (d ^ k2) ^ 2
      * d ^ 4 := zpow_shift (n := k2) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k2 - 2) = (b ^ k2)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k2) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k2 - 2) = 2 * k2 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp3 := L.half_pow (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k2 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k2)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k2) ^ 2 * d ^ 4))) (-k2 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (k1 - k2 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (by norm_num) 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (k1 - k2 - 2) = c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) H1 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * ((-1 : 𝕜) ^ 2)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹)) (k1 - k2 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (-k1 + 2 * k2 + 3) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 3 := zpow_shift₂ (m := k1) (n := k2) H2 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 3) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 3) (-k1 + 2 * k2 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k2 + 1) = (2 : 𝕜) ^ k2
      * (2 : 𝕜) := zpow_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := 2) (e := (k2 : 𝕜) + 1) (r := (2 : 𝕜) ^ k2
      * (2 : 𝕜)) (k2 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k2 + 2) = b ^ k2
      * b ^ 2 := zpow_shift (n := k2) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := b) (e := (k2 : 𝕜) + 2) (r := b ^ k2 * b ^ 2) (k2 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (2 * k2 + 2) = (d ^ k2) ^ 2
      * d ^ 2 := zpow_shift (n := k2) H2 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp8 := L.int_pow (v := d) (e := 2 * (k2 : 𝕜) + 2) (r := (d ^ k2) ^ 2 * d ^ 2) (2
      * k2 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k2 + 1) = b ^ k2
      * b := zpow_shift (n := k2) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.int_pow (v := b) (e := (k2 : 𝕜) + 1) (r := b ^ k2 * b) (k2 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k2 - 1) = ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_shift (n := k2) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.int_pow (v := 2) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹) (-k2 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (k1 - k2 - 1) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (by norm_num) 1 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (k1 - k2 - 1) = c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹ := zpow_shift₂ (m := k1) (n := k2) H1 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹)) (k1 - k2 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hz15 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp12 := L.int_pow (v := d) (e := -1 * (k1 : 𝕜)) (r := (d ^ k1)⁻¹) (-k1) (H2)
      (by push_cast; ring) (hz15)
  have hz16 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp13 := L.int_pow (v := x) (e := -1
      * (k1 : 𝕜)) (r := (x ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz16)
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz17 : (-c + d * x) ^ (-k2 - 1) = ((-c + d * x) ^ k2)⁻¹ * (-c + d
      * x)⁻¹ := zpow_shift (n := k2) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp14 := L.int_pow (v := -1 * c + d * x) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) (-k2 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz17])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2, hp14.2]
  have hn5 : (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k2 * b ^ k2
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k2
        (by norm_num)))) ((zpow_ne_zero k2 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H7))
  refine ⟨⟨⟨hp1.1, hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨⟨⟨hp10.1, hp11.1⟩, hp12.1⟩,
      hp13.1⟩, hp14.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, ⟨hp6.1, hp7.1⟩, hn5⟩,
      hp8.1, hp9.1, mul_ne_zero ((zpow_ne_zero k2 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation ((-((d ^ k2) ^ 2 * d ^ 4 * (-((-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1
      * c) + (-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1 * d * x + 2 * (-1 : 𝕜) ^ k2
      * (2 : 𝕜) ^ k2 * c ^ k2 * d ^ k1 * x ^ k1 * c))) / (2 * (-1 : 𝕜) ^ k2 * (-c + d * x) ^ k2
      * (2 : 𝕜) ^ k2 * b ^ k2 * c ^ k2 * d ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (-c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 hn2)
  have hx3 : (2 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx4 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx5 : (c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  have hx6 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx7 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx8 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx9 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx10 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx11 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k1 = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize b ^ k2 = X4 at *
  generalize (-c + d * x) ^ k2 = X5 at *
  generalize d ^ k2 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize c ^ k1 = X9 at *
  generalize c ^ k2 = X10 at *
  generalize d ^ k1 = X11 at *
  generalize (2 : 𝕜) ^ k2 = X12 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule50_fractional_real : rule50.HoldsF .real := rule50_reduction Laws.real

theorem rule50_fractional_complex : rule50.HoldsF .complex := rule50_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + -1 * 1 + -1) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := e * x) (e := m + -1 * 2) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination e * h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real .real

theorem rule34_fractional_complex : rule34.HoldsF .complex := rule34_reduction Laws.complex .complex

theorem rule37_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.reduction (derivative% rule37) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨Hg1, H1, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, mul_ne_zero (H6) (H1)⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 2 * p + 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_reduction Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_reduction Laws.complex

theorem rule45_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.reduction (derivative% rule45) rfl (by decide) fun env hc x hF => ?_
  simp only [rule45, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (e * x) ^ (k1 - 1) = e ^ k1 * e⁻¹ * (x ^ k1 * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + -1 * 1) (r := P.pow (e * x) m * (e ^ k1
      * e⁻¹ * (x ^ k1 * x⁻¹))) 1 (k1 - 1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : e ^ (k1 - 2) = e ^ k1
      * (e ^ 2)⁻¹ := zpow_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (e * x) ^ (k1 - 2) = e ^ k1 * (e ^ 2)⁻¹ * (x ^ k1 * (x ^ 2)⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (e * x) m
      * (e ^ k1 * (e ^ 2)⁻¹ * (x ^ k1 * (x ^ 2)⁻¹))) 1 (k1 - 2) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (hn1)
      (by ring) (rfl)
  have hp9 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1 * (x ^ 2)⁻¹) (k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H8, H10⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2)))) (H1)⟩,
      mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + (k1 : 𝕜) + 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule45_fractional_real : rule45.HoldsF .real := rule45_reduction Laws.real

theorem rule45_fractional_complex : rule45.HoldsF .complex := rule45_reduction Laws.complex

theorem rule49_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals := by
  refine L.reduction (derivative% rule49) rfl (by decide) fun env hc x hF => ?_
  simp only [rule49, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, hq2, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k2 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k2 - 1) H8 (by push_cast; ring)
  have hz1 : b ^ (-k2 - 2) = (b ^ k2)⁻¹
      * (b ^ 2)⁻¹ := zpow_shift (n := k2) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (-c + d * x) ^ (-k2 - 2) = ((-c + d * x) ^ k2)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k2) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k2 - 2) = ((c + d * x) ^ k2)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k2 + 4) = (d ^ k2) ^ 2
      * d ^ 4 := zpow_shift (n := k2) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k2 - 2) = (b ^ k2)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k2) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k2 - 2) = 2 * k2 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp3 := L.half_pow (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k2 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k2)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k2) ^ 2 * d ^ 4))) (-k2 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (k1 - k2 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (by norm_num) 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (k1 - k2 - 2) = c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) H1 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * ((-1 : 𝕜) ^ 2)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹)) (k1 - k2 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (-k1 + 2 * k2 + 3) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 3 := zpow_shift₂ (m := k1) (n := k2) H2 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 3) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 3) (-k1 + 2 * k2 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k2 + 1) = (2 : 𝕜) ^ k2
      * (2 : 𝕜) := zpow_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := 2) (e := (k2 : 𝕜) + 1) (r := (2 : 𝕜) ^ k2
      * (2 : 𝕜)) (k2 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k2 + 2) = b ^ k2
      * b ^ 2 := zpow_shift (n := k2) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := b) (e := (k2 : 𝕜) + 2) (r := b ^ k2 * b ^ 2) (k2 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (-k1 + 2 * k2 + 2) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 2 := zpow_shift₂ (m := k1) (n := k2) H2 (-1) 2 2 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 2) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 2) (-k1 + 2 * k2 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k2 + 1) = b ^ k2
      * b := zpow_shift (n := k2) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.int_pow (v := b) (e := (k2 : 𝕜) + 1) (r := b ^ k2 * b) (k2 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k2 - 1) = ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_shift (n := k2) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.int_pow (v := 2) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹) (-k2 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (k1 - k2 - 1) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (by norm_num) 1 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (k1 - k2 - 1) = c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹ := zpow_shift₂ (m := k1) (n := k2) H1 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹)) (k1 - k2 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hp12 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz15 : (-c + d * x) ^ (-k2 - 1) = ((-c + d * x) ^ k2)⁻¹ * (-c + d
      * x)⁻¹ := zpow_shift (n := k2) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp13 := L.int_pow (v := -1 * c + d * x) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) (-k2 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz15])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2]
  have hn5 : (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k2 * b ^ k2
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k2
        (by norm_num)))) ((zpow_ne_zero k2 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H7))
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp10.1, hp11.1⟩, ⟨hp12.1, hp1.1⟩,
      hp13.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, ⟨hp6.1, hp7.1⟩, hn5⟩, hp8.1,
      hp9.1, mul_ne_zero ((zpow_ne_zero k2 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation ((-((d ^ k2) ^ 2 * d ^ 4 * (-((-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1
      * c) + (-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1 * d * x + 2 * (-1 : 𝕜) ^ k2
      * (2 : 𝕜) ^ k2 * c ^ k2 * d ^ k1 * x ^ k1 * c))) / (2 * (-1 : 𝕜) ^ k2 * (-c + d * x) ^ k2
      * (2 : 𝕜) ^ k2 * b ^ k2 * c ^ k2 * d ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (-c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 hn2)
  have hx3 : (2 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx4 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx5 : (c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  have hx6 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx7 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx8 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx9 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx10 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k1 = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize b ^ k2 = X4 at *
  generalize (-c + d * x) ^ k2 = X5 at *
  generalize d ^ k2 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize c ^ k1 = X9 at *
  generalize c ^ k2 = X10 at *
  generalize d ^ k1 = X11 at *
  generalize (2 : 𝕜) ^ k2 = X12 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule49_fractional_real : rule49.HoldsF .real := rule49_reduction Laws.real

theorem rule49_fractional_complex : rule49.HoldsF .complex := rule49_reduction Laws.complex

theorem rule51_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.reduction (derivative% rule51) rfl (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp2.1, ⟨⟨H6, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H3)⟩, H5⟩,
      ?_⟩
  have hx1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule51_fractional_real : rule51.HoldsF .real := rule51_reduction Laws.real

theorem rule51_fractional_complex : rule51.HoldsF .complex := rule51_reduction Laws.complex

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : SignCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, Ho3, ⟨k3, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k3 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hk1 : 1 < k1 := (S.lt_int 1 k1).1 (by simpa using Ho1)
  have hk2 : -2 < k2 := (S.lt_int (-2) k2).1 (by simpa using Ho2)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k1 + k2 - 1 by omega)
  have hj : (k1 : 𝕜) + k2 - 1 = j := by exact_mod_cast congrArg (Int.cast (R := 𝕜)) hj
  have H7 : (k2 : 𝕜) + (k1 : 𝕜) + 2 * ((k3 : 𝕜) / 2) + 1 ≠ 0 := fun h =>
    O.combination _ _ _ _ 1 1 j (by decide) Ho3 Ho3 (by push_cast; linear_combination h - hj)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz1 : x ^ (k1 + k2 - 1) = x ^ k1 * x ^ k2
      * x⁻¹ := zpow_shift₂ (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := x ^ k1 * x ^ k2
      * x⁻¹) (k1 + k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := (k3 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x ^ 2) ((k3 : 𝕜) / 2) * (a + b * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 + k2 - 2) = x ^ k1 * x ^ k2
      * (x ^ 2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1 + -1) (r := x ^ k1 * x ^ k2
      * (x ^ 2)⁻¹) (k1 + k2 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hp7 := L.shift (v := a + b * x ^ 2) (e := (k3 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x ^ 2) ((k3 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  have hz3 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨hp2.1, hp3.1, hp8.1⟩, hp3.1, hp9.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, hp5.1⟩,
      mul_ne_zero (H5) (H7)⟩, mul_ne_zero (H5) (H7)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) ((k3 : 𝕜) / 2) = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize x ^ k1 = X5 at *
  generalize eD1 : (k2 : 𝕜) + (k1 : 𝕜) + 2 * ((k3 : 𝕜) / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_reduction Laws.real .real
    (.real .none)

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
    rule26_reduction Laws.complex .complex (.complex .none)

end

end OSR.Rubi.S1_1_2_8

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_8.rule43_complex : OSR.Rubi.S1_1_2_8.rule43.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_2_8.rule43_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule43, OSR.Rubi.S1_1_2_8.rule43_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule43_nondegenerate_complex

theorem OSR.Rubi.S1_1_2_8.rule43_fractional_complex : OSR.Rubi.S1_1_2_8.rule43.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule43_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule43, OSR.Rubi.S1_1_2_8.rule43_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule43_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule43_fractional_real : OSR.Rubi.S1_1_2_8.rule43.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule43_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule43, OSR.Rubi.S1_1_2_8.rule43_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule43_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule43_real : OSR.Rubi.S1_1_2_8.rule43.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_8.rule43_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule43, OSR.Rubi.S1_1_2_8.rule43_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule43_nondegenerate_real

theorem OSR.Rubi.S1_1_2_8.rule35_fractional_complex : OSR.Rubi.S1_1_2_8.rule35.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule35, OSR.Rubi.S1_1_2_8.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule35_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule35_fractional_real : OSR.Rubi.S1_1_2_8.rule35.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule35, OSR.Rubi.S1_1_2_8.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule35_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule36_fractional_complex : OSR.Rubi.S1_1_2_8.rule36.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule36, OSR.Rubi.S1_1_2_8.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule36_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule36_fractional_real : OSR.Rubi.S1_1_2_8.rule36.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule36, OSR.Rubi.S1_1_2_8.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule36_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule38_fractional_complex : OSR.Rubi.S1_1_2_8.rule38.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule38_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule38, OSR.Rubi.S1_1_2_8.rule38_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule38_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule38_fractional_real : OSR.Rubi.S1_1_2_8.rule38.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule38_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule38, OSR.Rubi.S1_1_2_8.rule38_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule38_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule29_fractional_complex : OSR.Rubi.S1_1_2_8.rule29.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule29, OSR.Rubi.S1_1_2_8.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule29_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule29_fractional_real : OSR.Rubi.S1_1_2_8.rule29.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule29, OSR.Rubi.S1_1_2_8.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule29_nondegenerate_fractional_real
