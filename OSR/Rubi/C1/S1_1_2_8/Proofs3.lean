module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2.Lemmas
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1128c75_proof (I : Interp K) : AntiderivRecHolds I "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))≠0 := by
    have h := guards (rule75.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rule75,Cond.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [rule75,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule75,Toolkit.determinantGuard,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule75.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule75.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule75,Toolkit.determinantGuard,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule75,Toolkit.determinantGuard,Defined,eval,im,i2,recEnv,guard]
    · have h := ((h1.const_mul ((((-1):K)*env "c"*env "d"*(((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))⁻¹)))).add (h2.const_mul (((1:K)*(((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))⁻¹)))))
      have source0 := source.self_of_nhds
      simplifyExpr [rule75,Toolkit.determinantGuard,Defined,eval,im,i2] at source0
      obtain ⟨ha,hb⟩ := source0
      convert h using 1
      · funext z
        simplifyExpr [rule75,Toolkit.determinantGuard,Defined,eval,im,i2,recEnv]
      · simplifyExpr [rule75,Toolkit.determinantGuard,Defined,eval,im,i2]
        generalize eqA : env "c" + env "d"*t = A at ha ⊢
        generalize eqB : env "a" + env "b"*t^2 = B at hb ⊢
        generalize eqD : env "b"*env "c"^2+env "a"*env "d"^2 = D at guard ⊢
        field_simp [ha,hb,guard]
        subst A B D
        ring

theorem rule75_real : rule75.Holds .real := r1128c75_proof _

theorem rule75_complex : rule75.Holds .complex := r1128c75_proof _

end

section
open OSR OSR.Calculus

def rule72_nondegenerate : CRule := {rule72 with
  id := rule72.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "a") (.int (0)), .gt (.var "c") (.int (0))] ++ [.ne (.var "d") (.int 0)]}

def rule52_nondegenerate : CRule := {rule52 with
  id := rule52.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "p") (.int (0))] ++ [.ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem extract (W Q L R : ℝ) (p q : ℤ) (fac : Q = L*R)
    (dq : q<0 → L≠0) (dp : p<0 → Q≠0) :
    (p+q<0 → L≠0) ∧ (p<0 → R≠0) ∧ W*L^q*Q^p=W*L^(p+q)*R^p := by
  have parts (h : p<0) : L≠0 ∧ R≠0 := by
    have hh := dp h
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨h,v⟩ := sumlaw L p q (fun k => (parts k).1) dq
  refine ⟨h,fun k => (parts k).2,?_⟩
  rw [fac,mul_zpow,v]
  ring

theorem remove (W Q L R : ℝ) (p : ℤ) (hp : 0 < p) (den : L≠0) (fac : Q = L*R) :
    W*Q^p*L⁻¹ = W*R*Q^(p-1) := by
  obtain ⟨_,v⟩ := sumlaw Q (p-1) 1 (by omega) (by omega)
  rw [sub_add_cancel,zpow_one] at v
  calc W*Q^p*L⁻¹ = W*(Q^(p-1)*(L*R))*L⁻¹ := by rw [←fac];nth_rw 1 [v]
       _ = W*R*Q^(p-1) := by field_simp

theorem r1128c72Nondeg_weighted :
    WeightedStep Interp.real rule72_nondegenerate.conditions rule72_nondegenerate.body rule72_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule72_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule72_nondegenerate,rule72,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs rule72_nondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rule72_nondegenerate,rule72,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have cpos := gs rule72_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule72_nondegenerate,rule72,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at cpos
  have uc := ne_of_gt cpos
  rcases hm : intValue? (env "m") with _|jm
  · project [rule72_nondegenerate,rule72,weightedEnv,Defined,eval,im,i2,Interp.real,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rule72_nondegenerate,rule72,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rule72_nondegenerate,rule72,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn,hp] at source
  have hsum : intValue? (env "n"+env "p")=some (jn+jp) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hn,(intValue?_eq _ _).1 hp];push_cast;ring)
  project [rule72_nondegenerate,rule72,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn,hp,hsum] at source ⊢
  have fac : ((env "a")+(env "b")*z^2)=((env "c")+(env "d")*z)*((env "a")*(env "c")⁻¹+(env "b")*(env "d")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") 0 (env "b") (env "c") (env "d") z uc ud (by linear_combination rel)
  rw [add_comm jn jp]
  obtain ⟨nd,nr,val⟩ := extract ((env "e"*z)^jm) _ _ _ jp jn fac (by grind) (by grind)
  grind

theorem rule72_nondegenerate_real : rule72_nondegenerate.Holds .real := single r1128c72Nondeg_weighted

theorem r1128c52Nondeg_weighted :
    WeightedStep Interp.real rule52_nondegenerate.conditions rule52_nondegenerate.body rule52_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule52_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule52_nondegenerate,rule52,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have uc := gs rule52_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule52_nondegenerate,rule52,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at uc
  have ud := gs rule52_nondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rule52_nondegenerate,rule52,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have pos := gs rule52_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule52_nondegenerate,rule52,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at pos
  rcases hm : intValue? (env "m") with _|jm
  · project [rule52_nondegenerate,rule52,weightedEnv,Defined,eval,im,i2,Interp.real,hm] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rule52_nondegenerate,rule52,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hp] at source
  have hprev : intValue? (env "p" + -1)=some (jp-1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp];push_cast;ring)
  have jpPos : 0<jp := by exact_mod_cast (show (0:ℝ)<(jp:ℝ) by rwa [←(intValue?_eq _ _).1 hp])
  project [rule52_nondegenerate,rule52,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hp,hprev] at source ⊢
  have fac : ((env "a")+(env "b")*z^2)=((env "c")+(env "d")*z)*((env "a")*(env "c")⁻¹+(env "b")*(env "d")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") 0 (env "b") (env "c") (env "d") z uc ud (by linear_combination rel)
  have val := remove (z^jm) _ _ _ jp jpPos (by grind) fac
  have align : (env "b")*z*(env "d")⁻¹=(env "b")*(env "d")⁻¹*z := by ring
  rw [align]
  grind

theorem rule52_nondegenerate_real : rule52_nondegenerate.Holds .real := single r1128c52Nondeg_weighted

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
/-- 1.1.2.8 #133: rewriting as the same integral. -/
theorem rubi1128r133_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions
      rule70.body rule70.result
      rule70.integrals := by
  intro env hcs t hF
  simp [rule70, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule70_fractional_real : rule70.HoldsF .real :=
  rubi1128r133_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule70_fractional_complex : rule70.HoldsF .complex :=
  rubi1128r133_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r122` with the condition `b ≠ 0`. -/
def rule57_nondegenerate : CRule :=
  { rule57 with
    id := rule57.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .or (.or (.gt (.int (-1)) (.var "n")) (.gt (.int 0) (.var "n"))) (.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
    .or (.or (.gt (.int (-1)) (.var "n")) (.gt (.int (-1)) (.var "p"))) (.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
    .or (.or (.or (.nint (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)))) (.gt (.int 0) (.var "n"))) (.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
    .or (.or (.or (.nint (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)))) (.gt (.int (-1)) (.var "p"))) (.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #122: raising `n` by 1. -/
theorem rubi1128r122Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule57_nondegenerate.conditions
      rule57_nondegenerate.body
        rule57_nondegenerate.result
      rule57_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule57_nondegenerate, rule57, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, -, -, -, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule57_nondegenerate_fractional_real : rule57_nondegenerate.HoldsF
  .real :=
  rubi1128r122Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule57_nondegenerate_fractional_complex : rule57_nondegenerate.HoldsF
  .complex :=
  rubi1128r122Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r139` with the conditions `d ≠ 0` and `b c^2 + a d^2 ≠ 0`. -/
def rule77_nondegenerate : CRule :=
  { rule77 with
    id := rule77.id ++ "_nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "n"),
    .gt (.int 0) (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))),
    .or (.nint (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.ge (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0))] ++ [.ne (.var "d") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow
      (.var "d") (.int 2)))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #139: raising `n` by 2 and lowering `p` by 1. -/
theorem rubi1128r139Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule77_nondegenerate.conditions
      rule77_nondegenerate.body
        rule77_nondegenerate.result
      rule77_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule77_nondegenerate, rule77, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, ho2, -, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (n + 2) = P.pow (c + d * t) n * (c + d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (c + d * t) (n + 2) = W3 at *
  generalize P.pow (a + b * t ^ 2) p = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rule77_nondegenerate_fractional_real : rule77_nondegenerate.HoldsF
  .real :=
  rubi1128r139Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule77_nondegenerate_fractional_complex : rule77_nondegenerate.HoldsF
  .complex :=
  rubi1128r139Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus

/-- `rubi1128r130` with the conditions `b ≠ 0` and `c ≠ 0`. -/
def rule66_nondegenerate : CRule :=
  { rule66 with
    id := rule66.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))] ++ [.ne (.var "b") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #130: raising `m` by 1. -/
theorem rubi1128r130Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule66_nondegenerate.conditions
      rule66_nondegenerate.body
        rule66_nondegenerate.result
      rule66_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule66_nondegenerate, rule66, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, -, hn1, hn2⟩ := hcs
  have hv2 : p = -n := by linear_combination he2
  subst hv2
  clear he2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (-n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (-n + 1) = P.pow (a + b * t ^ 2) (-n) * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (-n + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) (-n) = W3 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e * t) m = W6 at *
  generalize hz1 : c + d * t = z1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_t : t ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz3 : a + b * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rule66_nondegenerate_fractional_real : rule66_nondegenerate.HoldsF
  .real :=
  rubi1128r130Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule66_nondegenerate_fractional_complex : rule66_nondegenerate.HoldsF
  .complex :=
  rubi1128r130Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r138` with the condition `p + 1 ≠ 0`. -/
def rule76_nondegenerate : CRule :=
  { rule76 with
    id := rule76.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] ++ [.ne (.app2 .add (.var "p") (.int
      1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #138: raising `n` by 1. -/
theorem rubi1128r138Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule76_nondegenerate.conditions
      rule76_nondegenerate.body
        rule76_nondegenerate.result
      rule76_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule76_nondegenerate, rule76, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule76_nondegenerate_fractional_real : rule76_nondegenerate.HoldsF
  .real :=
  rubi1128r138Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule76_nondegenerate_fractional_complex : rule76_nondegenerate.HoldsF
  .complex :=
  rubi1128r138Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r140` with the conditions `d ≠ 0` and `n + 2 p + 2 ≠ 0`. -/
def rule78_nondegenerate : CRule :=
  { rule78 with
    id := rule78.id ++ "_nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .or (.nint (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.ge (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0))] ++ [.ne (.var "d") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #140: raising `n` by 1 and lowering `p` by 1. -/
theorem rubi1128r140Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule78_nondegenerate.conditions
      rule78_nondegenerate.body
        rule78_nondegenerate.result
      rule78_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule78_nondegenerate, rule78, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, -, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 2 * p + 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule78_nondegenerate_fractional_real : rule78_nondegenerate.HoldsF
  .real :=
  rubi1128r140Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule78_nondegenerate_fractional_complex : rule78_nondegenerate.HoldsF
  .complex :=
  rubi1128r140Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r126` with the condition `d ≠ 0`. -/
def rule61_nondegenerate : CRule :=
  { rule61 with
    id := rule61.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .or (.nint (.app2 .add (.var "m") (.var "p"))) (.gt (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)) (.int 0))] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #126: raising `m` by 1 and `n` by 1 and lowering `p` by 1. -/
theorem rubi1128r126Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule61_nondegenerate.conditions
      rule61_nondegenerate.body
        rule61_nondegenerate.result
      rule61_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule61_nondegenerate, rule61, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, ho1, hl1, -, hn1⟩ := hcs
  have hv2 : p = -n := by linear_combination he2
  subst hv2
  clear he2
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (-n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => c + d * v)
    hbb.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbc.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (-n + (-1)) = P.pow (a + b * t ^ 2) (-n) / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbc0 (-n) (-n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (-n + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) (-n) = W2 at *
  generalize P.pow (c + d * t) (n + 1) = W3 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e * t) m = W6 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule61_nondegenerate_fractional_real : rule61_nondegenerate.HoldsF
  .real :=
  rubi1128r126Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule61_nondegenerate_fractional_complex : rule61_nondegenerate.HoldsF
  .complex :=
  rubi1128r126Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r129` with the condition `a ≠ 0`. -/
def rule64_nondegenerate : CRule :=
  { rule64 with
    id := rule64.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .rat (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #129: lowering `n` by 1 and raising `p` by 1. -/
theorem rubi1128r129Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule64_nondegenerate.conditions
      rule64_nondegenerate.body
        rule64_nondegenerate.result
      rule64_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule64_nondegenerate, rule64, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, -, hn1⟩ := hcs
  have hv2 : p = -n := by linear_combination he2
  subst hv2
  clear he2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (-n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬(-n) + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => e * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (-n + 1) = P.pow (a + b * t ^ 2) (-n) * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (-n + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) (-n) = W3 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e * t) m = W6 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  generalize hw1 : (-n) + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule64_nondegenerate_fractional_real : rule64_nondegenerate.HoldsF
  .real :=
  rubi1128r129Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule64_nondegenerate_fractional_complex : rule64_nondegenerate.HoldsF
  .complex :=
  rubi1128r129Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.linearParts_affine _root_.OSR.Toolkit.Statements.evenPower
  _root_.OSR.Toolkit.Statements.evenBinomial_weight _root_.OSR.Toolkit.Statements.evenBinomial_coeff _root_.OSR.Rubi.S1_1_2_8.rule52 _root_.OSR.Rubi.S1_1_2_8.rule72
  _root_.OSR.Rubi.S1_1_2_8.rule94 _root_.OSR.Rubi.S1_1_2_8.rule106
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
theorem real_factors (a c z p : ℝ) (ha : Interp.real.lt 0 a) (hc : Interp.real.lt 0 c)
    (h : PowerExt.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.real.lt 0 (a * c⁻¹) ∧ PowerExt.real.powDefined z p ∧
      PowerExt.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [Interp.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem complex_factors (a c z p : ℂ) (ha : Interp.complex.lt 0 a)
    (hc : Interp.complex.lt 0 c)
    (h : PowerExt.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.complex.lt 0 (a * c⁻¹) ∧ PowerExt.complex.powDefined z p ∧
      PowerExt.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

omit [CharZero 𝕜] in
/-- Release #52: `(a + b x^2) / (c + d x) = a / c + b x / d` when `b c^2 + a d^2 = 0`. -/
theorem r1128c52Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule52_nondegenerate.conditions rule52_nondegenerate.body
      rule52_nondegenerate.result rule52_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule52_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, -, hc, hd⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hL⟩ := hF
  have hL0 := K.ne_of_closed_neg_one hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [K.pow_add_neg_one p hA0]
  have factor : a + b * t ^ 2 = (c + d * t) * (a * c⁻¹ + b * t * d⁻¹) := by
    field_simp
    linear_combination -t * hrel
  generalize P.pow (a + b * t ^ 2) p = U
  have hB0 : a * c⁻¹ + b * t * d⁻¹ ≠ 0 := right_ne_zero_of_mul (factor ▸ hA0)
  rw [factor]
  generalize a * c⁻¹ + b * t * d⁻¹ = B at *
  generalize c + d * t = C at *
  field_simp

theorem rule52_nondegenerate_fractional_real : rule52_nondegenerate.HoldsF .real :=
  r1128c52Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule52_nondegenerate_fractional_complex : rule52_nondegenerate.HoldsF .complex :=
  r1128c52Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #75: partial fractions. -/
theorem r1128c75_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body
      rule75.result rule75.integrals := by
  intro env hcs t hF
  simp [rule75, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 ∧ a + b * x ^ 2 ≠ 0 :=
    hF.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hC0, hA0⟩ := hz.self_of_nhds
  refine ⟨⟨hz.mono fun x h => Or.inl h.1, hz.mono fun x h => Or.inl h.2⟩,
    fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  convert (h1.const_mul (-(c * d * (b * c ^ 2 + a * d ^ 2)⁻¹))).add
    (h2.const_mul (b * c ^ 2 + a * d ^ 2)⁻¹) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize hs : b * c ^ 2 + a * d ^ 2 = s at hcs ⊢
  generalize hzC : c + d * t = C at hC0 ⊢
  generalize hzA : a + b * t ^ 2 = A at hA0 ⊢
  field_simp
  rw [← hs, ← hzC, ← hzA]
  ring

theorem rule75_fractional_real : rule75.HoldsF .real :=
  r1128c75_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule75_fractional_complex : rule75.HoldsF .complex :=
  r1128c75_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #72: `a + b x^2 = (c + d x) (a / c + b x / d)` when `b c^2 + a d^2 = 0`, `a > 0` and
`c > 0`. -/
theorem r1128c72Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (irrefl : ¬I.lt 0 0)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p) :
    AntiderivRecHoldsF I P "x" rule72_nondegenerate.conditions rule72_nondegenerate.body
      rule72_nondegenerate.result rule72_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule72_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, ha, hc, hd⟩ := hcs
  have hc0 : c ≠ 0 := fun h => irrefl (h ▸ hc)
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  have hb : b = -(a * d ^ 2 * (c ^ 2)⁻¹) := by field_simp; linear_combination hrel
  have eA (x : 𝕜) : a + b * x ^ 2 =
      (c + d * x) * (a * (c ^ 2)⁻¹ * (2 * c - (c + d * x))) := by rw [hb]; field_simp; ring
  have eB (x : 𝕜) : a * c⁻¹ + b * d⁻¹ * x = a * (c ^ 2)⁻¹ * (2 * c - (c + d * x)) := by
    rw [hb]; field_simp; ring
  have eP (x : 𝕜) : a * c⁻¹ + -(a * (c ^ 2)⁻¹) * (d * x) =
      a * (c ^ 2)⁻¹ * (2 * c - (c + d * x)) := by field_simp; ring
  have hf (x : 𝕜) (h : P.powDefined (a + b * x ^ 2) p) := factors a c (c + d * x) p ha hc (eA x ▸ h)
  have hs (x : 𝕜) (h₁ : P.powDefined (c + d * x) n) (h₂ : P.powDefined (a + b * x ^ 2) p) := by
    simpa using combine _ n p 1 h₁ (hf x h₂).2.1
  simp only [eB] at *
  refine ⟨⟨⟨hX, (hC.and hA).mono fun x h => (hs x h.1 h.2).1⟩, ⟨Or.inl hc0, Or.inl hd⟩,
    hA.mono fun x h => (hf x h).2.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  obtain ⟨hac, d1, d2⟩ := hf t hA.self_of_nhds
  have h := (product c (a * c⁻¹) 1 (-(a * (c ^ 2)⁻¹)) (d * t) p (Or.inr hc) (Or.inr hac)
    (by field_simp; ring) (by rwa [one_mul]) (by rwa [eP])).2
  rw [one_mul, eP] at h
  rw [(hs t hC.self_of_nhds hA.self_of_nhds).2, eA, h]
  ring

theorem rule72_nondegenerate_fractional_real : rule72_nondegenerate.HoldsF .real :=
  r1128c72Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    (by simp [Interp.real]) Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product real_factors

theorem rule72_nondegenerate_fractional_complex : rule72_nondegenerate.HoldsF .complex :=
  r1128c72Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by simp [Interp.complex]) Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product complex_factors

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule68_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule68.conditions rule68.body rule68.result rule68.integrals := by
  refine L.reduction (derivative% rule68) rfl (by decide) fun env hc x hF => ?_
  simp only [rule68, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, H1, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp2 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n + -1 * 1) (r := P.pow (c + d * x) n
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) 1 (k1 - 1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.int_pow (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H3)
      (by push_cast; ring) (hz2)
  have hp5 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz3 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz3
  have hp6 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n + -1 * 1 + -1) (r := P.pow (c + d
      * x) n * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) 1 (k1 - 2) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  have hp9 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) + -1 * 2) (r := (c + d * x) ^ k1
      * ((c + d * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H9, H10⟩, ⟨⟨hp5.1, hp1.1⟩, hp8.1⟩, hp9.1⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hp4.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H3)) (inv_ne_zero (H3)))) (H1)⟩,
      hp5.1, mul_ne_zero ((zpow_ne_zero k1 H3)) (H1)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
  generalize x ^ k1 = X3 at *
  generalize (c + d * x) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + n + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule68_fractional_real : rule68.HoldsF .real := rule68_reduction Laws.real

theorem rule68_fractional_complex : rule68.HoldsF .complex := rule68_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule53_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals := by
  refine L.reduction (derivative% rule53) rfl (by decide) fun env hc x hF => ?_
  simp only [rule53, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, hq2, H1, H2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = (-(k1 : 𝕜) - 1) / 2 := by linear_combination (1 / 2) * hq2
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := ((-(k1 : 𝕜) - 1) / 2) + 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((-(k1 : 𝕜) - 1) / 2) * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := ((-(k1 : 𝕜) - 1) / 2) + 1 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((-(k1 : 𝕜) - 1) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : 2 * (-(b * c ^ 2) / d ^ 2) * d * ((-(k1 : 𝕜) - 1) / 2) * (c + d * x) ≠ 0 := by
    rw [show 2 * (-(b * c ^ 2) / d ^ 2) * d * ((-(k1 : 𝕜) - 1) / 2) * (c + d
        * x) = (((k1 : 𝕜) + 1) * b * c ^ 2 * (c + d * x)) / (d) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) (H2)) (pow_ne_zero _ H3)) (H7))
        (H4)
  have hn4 : 2 * d * ((-(k1 : 𝕜) - 1) / 2) ≠ 0 := by
    rw [show 2 * d * ((-(k1 : 𝕜) - 1) / 2) = (-1) * d * ((k1 : 𝕜) + 1) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)
  refine ⟨⟨hp5.1, H6⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ((-(k1 : 𝕜) - 1) / 2) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize eD1 : c + d * x = D1 at *
  have hm0 : -(k1 : 𝕜) - 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  field_simp
  subst eD1
  ring

theorem rule53_fractional_real : rule53.HoldsF .real := rule53_reduction Laws.real .real

theorem rule53_fractional_complex : rule53.HoldsF .complex := rule53_reduction Laws.complex .complex

theorem rule54_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.reduction (derivative% rule54) rfl (by decide) fun env hc x hF => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 1 + -1) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz2)
  have hp5 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : 2 * b * p * (c + d * x) ≠ 0 := by
    rw [show 2 * b * p * (c + d * x) = 2 * b * p * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2)) (H7)
  have hn4 : 2 * d ^ 2 * p ≠ 0 := by
    rw [show 2 * d ^ 2 * p = 2 * p * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (pow_ne_zero _ H4)
  refine ⟨⟨hp6.1, H6⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize x ^ k1 = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule54_fractional_real : rule54.HoldsF .real := rule54_reduction Laws.real .real

theorem rule54_fractional_complex : rule54.HoldsF .complex := rule54_reduction Laws.complex .complex

theorem rule55_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  refine L.reduction (derivative% rule55) rfl (by decide) fun env hc x hF => ?_
  simp only [rule55, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (-1) * 2 * p + (k1 : 𝕜) := by linear_combination hi1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H6
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := (-1) * 2 * p + (k1 : 𝕜) + 1) (r := P.pow x ((-1) * 2
      * p + (k1 : 𝕜)) * x) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := (-1) * 2 * p + (k1 : 𝕜) + 1 + -1) (r := P.pow x ((-1) * 2
      * p + (k1 : 𝕜))) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H7, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H9)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H5))) (H4)⟩, ?_⟩
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize P.pow x ((-1) * 2 * p + (k1 : 𝕜)) = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule55_fractional_real : rule55.HoldsF .real := rule55_reduction Laws.real

theorem rule55_fractional_complex : rule55.HoldsF .complex := rule55_reduction Laws.complex

theorem rule58_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  refine L.reduction (derivative% rule58) rfl (by decide) fun env hc x hF => ?_
  simp only [rule58, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨H8, H9⟩, ⟨⟨⟨H8, hp1.1⟩, mul_ne_zero (H6) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule58_fractional_real : rule58.HoldsF .real := rule58_reduction Laws.real

theorem rule58_fractional_complex : rule58.HoldsF .complex := rule58_reduction Laws.complex

/-- `rule60` where the denominators of the result are not zero. -/
def rule60_nondegenerate : CRule := {rule60 with
  id := rule60.id ++ "_nondegenerate"
  conditions := rule60.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n"))
      (.app2 .mul (.int 2) (.var "p"))) (.int 4)) (.int 0)]}

theorem rule60_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule60_nondegenerate.conditions rule60_nondegenerate.body
        rule60_nondegenerate.result rule60_nondegenerate.integrals := by
  refine L.reduction (derivative% rule60_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule60_nondegenerate, rule60, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "n" = n, env "c" = c, env "d" = d, env "m" = m, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, -, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (2 - (k1 : 𝕜)) / 2 := by linear_combination hq2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := e * x) (e := n + 1) (r := P.pow (e * x) n * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 2) (r := P.pow (c + d
      * x) ((2 - (k1 : 𝕜)) / 2) * ((c + d * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((k1 : 𝕜) / 2) * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := n + 1 + -1) (r := P.pow (e * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1
      * 2 + -1) (r := P.pow (c + d * x) ((2 - (k1 : 𝕜)) / 2) * ((c + d * x) ^ 3)⁻¹) 1 (-3) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 1) (r := P.pow (c + d
      * x) ((2 - (k1 : 𝕜)) / 2) * (c + d * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : 2 * n + (k1 : 𝕜) + 4 ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : b * e * (n + (k1 : 𝕜) / 2 + 2) ≠ 0 := by
    rw [show b * e * (n + (k1 : 𝕜) / 2 + 2) = (1 / 2) * b * e * (2
        * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H1)) (hn2)
  have hn4 : n + (k1 : 𝕜) / 2 + 2 ≠ 0 := by
    rw [show n + (k1 : 𝕜) / 2 + 2 = (1 / 2) * (2 * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  refine ⟨⟨⟨H10, hp7.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (e * x) n = X2 at *
  generalize P.pow (c + d * x) ((2 - (k1 : 𝕜)) / 2) = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + (k1 : 𝕜) / 2 + 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule60_nondegenerate_fractional_real : rule60_nondegenerate.HoldsF .real :=
    rule60_nondegenerate_reduction Laws.real

theorem rule60_nondegenerate_fractional_complex : rule60_nondegenerate.HoldsF .complex :=
    rule60_nondegenerate_reduction Laws.complex

theorem rule62_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  refine L.reduction (derivative% rule62) rfl (by decide) fun env hc x hF => ?_
  simp only [rule62, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, Hg1, H1, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : n = -p := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := (-p) + -1) (r := P.pow (c + d * x) (-p) * (c + d
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * x) (e := (-p) + 1) (r := P.pow (c + d * x) (-p) * (c + d
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : m + p + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn3 : e * ((-p) + -1 * m + -1 * 1) ≠ 0 := by
    rw [show e * ((-p) + -1 * m + -1 * 1) = (-1) * e * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2)
  have hn4 : d ^ 2 * ((-p) + -1 * m + -1 * 1) ≠ 0 := by
    rw [show d ^ 2 * ((-p) + -1 * m + -1 * 1) = (-1) * d ^ 2 * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (hn2)
  refine ⟨⟨⟨H9, hp5.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H10⟩, H11⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : (-p) + -1 * m + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) (-p) = X2 at *
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D2 at *
  generalize eD3 : (-p) + -1 * m + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule62_fractional_real : rule62.HoldsF .real := rule62_reduction Laws.real

theorem rule62_fractional_complex : rule62.HoldsF .complex := rule62_reduction Laws.complex

theorem rule63_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.reduction (derivative% rule63) rfl (by decide) fun env hc x hF => ?_
  simp only [rule63, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : n = -p := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := (-p) + -1 * 1) (r := P.pow (c + d * x) (-p) * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (c + d * x) (-p)
      * ((c + d * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H6) (hn2)
  refine ⟨⟨⟨hp6.1, hp1.1⟩, hp2.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) (-p) = X2 at *
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule63_fractional_real : rule63.HoldsF .real := rule63_reduction Laws.real .real

theorem rule63_fractional_complex : rule63.HoldsF .complex := rule63_reduction Laws.complex .complex

theorem rule67_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  refine L.reduction (derivative% rule67) rfl (by decide) fun env hc x hF => ?_
  simp only [rule67, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : n = (3 - 2 * (k1 : 𝕜)) / 2 := by linear_combination hq2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (2 - k1) H9 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x) := hz1
  have hp1 := L.half_pow (v := c + d * x) (e := (3 - 2 * (k1 : 𝕜)) / 2) (r := I.root (c + d
      * x) 2 * (((c + d * x) ^ k1)⁻¹ * (c + d * x))) (1 - k1) H9
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_shift (n := k1) H6 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz3 : (-c + d * x) ^ (k1 - 1) = (-c + d * x) ^ k1 * (-c + d
      * x)⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz5 : d ^ (2 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹
      * d ^ 2 := zpow_shift (n := k1) H3 (-2) 2 (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hb2 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (k1 - 1) = b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1
      * (-c + d * x)⁻¹) * ((c + d * x) ^ k1 * (c + d * x)⁻¹) * (((d ^ k1) ^ 2)⁻¹ * d ^ 2) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (k1 - 1) = 2 - 2 * k1 by ring, hz2, hz3, hz4, hz5]
  have hp2 := L.half_pow (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * (b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((c + d * x) ^ k1 * (c + d * x)⁻¹)
      * (((d ^ k1) ^ 2)⁻¹ * d ^ 2))) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb2])
  have hp3 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz6 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹ := hz6
  have hp4 := L.half_pow (v := c + d * x) (e := ((3 - 2 * (k1 : 𝕜)) / 2) + -1
      * 2) (r := I.root (c + d * x) 2 * (((c + d * x) ^ k1)⁻¹ * (c + d
      * x)⁻¹)) (-k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by rw [hb3])
  have hz7 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H3 (-2) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb4 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (c + d
      * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz7]
  have hp5 := L.half_pow (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * (b ^ k1 * (-c + d * x) ^ k1 * (c + d * x) ^ k1
      * ((d ^ k1) ^ 2)⁻¹)) k1 (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H10))
      (by ring) (by rw [hb4])
  have hp6 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz8 : (c + d * x) ^ (-k1 - 2) = ((c + d * x) ^ k1)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb5 : (c + d * x) ^ (-k1 - 2) = ((c + d * x) ^ k1)⁻¹ * ((c + d * x) ^ 2)⁻¹ := hz8
  have hp7 := L.half_pow (v := c + d * x) (e := ((3 - 2 * (k1 : 𝕜)) / 2) + -1
      * 2 + -1) (r := I.root (c + d * x) 2 * (((c + d * x) ^ k1)⁻¹ * ((c + d
      * x) ^ 2)⁻¹)) (-k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by rw [hb5])
  have hp8 := L.half_pow (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 + -1) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * (b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((c + d * x) ^ k1 * (c + d * x)⁻¹)
      * (((d ^ k1) ^ 2)⁻¹ * d ^ 2))) (k1 - 1) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by rw [hb2])
  have hz9 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb6 : (c + d * x) ^ (-k1) = ((c + d * x) ^ k1)⁻¹ := hz9
  have hp9 := L.half_pow (v := c + d * x) (e := ((3 - 2 * (k1 : 𝕜)) / 2) + -1
      * 1) (r := I.root (c + d * x) 2 * ((c + d
      * x) ^ k1)⁻¹) (-k1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by rw [hb6])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  have hn3 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * e * (m + 1) ≠ 0 := by
    rw [show b * e * (m + 1) = b * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H1)) (hn3)
  have hn5 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn3)
  refine ⟨⟨⟨hp3.1, hp9.1⟩, hp2.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, hp5.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn7 : m + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X4 at *
  generalize b ^ k1 = X5 at *
  generalize (-c + d * x) ^ k1 = X6 at *
  generalize d ^ k1 = X7 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : -c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule67_fractional_real : rule67.HoldsF .real := rule67_reduction Laws.real .real

theorem rule67_fractional_complex : rule67.HoldsF .complex := rule67_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_2_8

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_8.rule52_fractional_complex : OSR.Rubi.S1_1_2_8.rule52.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule52, OSR.Rubi.S1_1_2_8.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule52_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule52_fractional_real : OSR.Rubi.S1_1_2_8.rule52.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule52, OSR.Rubi.S1_1_2_8.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule52_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule52_real : OSR.Rubi.S1_1_2_8.rule52.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_8.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule52, OSR.Rubi.S1_1_2_8.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule52_nondegenerate_real

theorem OSR.Rubi.S1_1_2_8.rule72_fractional_complex : OSR.Rubi.S1_1_2_8.rule72.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule72_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule72, OSR.Rubi.S1_1_2_8.rule72_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule72_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule72_fractional_real : OSR.Rubi.S1_1_2_8.rule72.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule72_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule72, OSR.Rubi.S1_1_2_8.rule72_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule72_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule72_real : OSR.Rubi.S1_1_2_8.rule72.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_8.rule72_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule72, OSR.Rubi.S1_1_2_8.rule72_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule72_nondegenerate_real

theorem OSR.Rubi.S1_1_2_8.rule57_fractional_complex : OSR.Rubi.S1_1_2_8.rule57.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule57_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule57, OSR.Rubi.S1_1_2_8.rule57_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule57_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule57_fractional_real : OSR.Rubi.S1_1_2_8.rule57.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule57_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule57, OSR.Rubi.S1_1_2_8.rule57_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule57_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule61_fractional_complex : OSR.Rubi.S1_1_2_8.rule61.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule61_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule61, OSR.Rubi.S1_1_2_8.rule61_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule61_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule61_fractional_real : OSR.Rubi.S1_1_2_8.rule61.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule61_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule61, OSR.Rubi.S1_1_2_8.rule61_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule61_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule64_fractional_complex : OSR.Rubi.S1_1_2_8.rule64.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule64_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule64, OSR.Rubi.S1_1_2_8.rule64_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule64_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule64_fractional_real : OSR.Rubi.S1_1_2_8.rule64.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule64_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule64, OSR.Rubi.S1_1_2_8.rule64_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule64_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule66_fractional_complex : OSR.Rubi.S1_1_2_8.rule66.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule66_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule66, OSR.Rubi.S1_1_2_8.rule66_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule66_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule66_fractional_real : OSR.Rubi.S1_1_2_8.rule66.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule66_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule66, OSR.Rubi.S1_1_2_8.rule66_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule66_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule56_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule56.conditions rule56.body rule56.result rule56.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule56, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz1 : c ^ (2 * k1) = (c ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := c) (e := 2 * (k1 : 𝕜)) (r := (c ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := -(b * c ^ 2) / d ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * b ^ k1
      * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹) k1 (H5)
      (by ring) (by
      rw [show -(b * c ^ 2) / d ^ 2 = (-1 : 𝕜) * b * c ^ (2 : ℤ) * d ^ (-2 : ℤ) by (field_simp),
          mul_zpow, mul_zpow, mul_zpow, ← zpow_mul c, ← zpow_mul d,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1, hz2])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (c + d
      * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2]
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p * (b ^ k1
      * (-c + d * x) ^ k1 * (c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : c + -1 * d * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hp5 := L.int_pow (v := c + -1 * d * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-c + d
      * x) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show c + -1 * d * x = (-1 : 𝕜) * (-c + d * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hn4 : (-1 : 𝕜) ^ k1 * b ^ k1 * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (-1 : 𝕜) ^ k1 * b ^ k1 * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹ = ((-1 : 𝕜) ^ k1 * b ^ k1
        * (c ^ k1) ^ 2) / ((d ^ k1) ^ 2) by (generalize d ^ k1 = X7 at *; generalize b ^ k1 = X6 at *; generalize (-1 : 𝕜) ^ k1 = X5 at *; generalize c ^ k1 = X4 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 H6))) (pow_ne_zero _ (zpow_ne_zero k1 H3))) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨⟨H8, hp4.1⟩, hp5.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp2.1, hp3.1, hn4⟩,
      ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
    have hx5 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (e * x) m = X1 at *
    generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
    generalize (c + d * x) ^ k1 = X3 at *
    generalize c ^ k1 = X4 at *
    generalize b ^ k1 = X6 at *
    generalize d ^ k1 = X7 at *
    generalize (-c + d * x) ^ k1 = X8 at *
    field_simp
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
    have hx5 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (e * x) m = X1 at *
    generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
    generalize (c + d * x) ^ k1 = X3 at *
    generalize c ^ k1 = X4 at *
    generalize b ^ k1 = X6 at *
    generalize d ^ k1 = X7 at *
    generalize (-c + d * x) ^ k1 = X8 at *
    field_simp

theorem rule56_fractional_real : rule56.HoldsF .real := rule56_linear Laws.real

theorem rule56_fractional_complex : rule56.HoldsF .complex := rule56_linear Laws.complex

theorem rule71_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule71.conditions rule71.body rule71.result rule71.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule71, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz1 : c ^ (2 * k1) = (c ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := c) (e := 2 * (k1 : 𝕜)) (r := (c ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := -(b * c ^ 2) / d ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * b ^ k1
      * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹) k1 (H5)
      (by ring) (by
      rw [show -(b * c ^ 2) / d ^ 2 = (-1 : 𝕜) * b * c ^ (2 : ℤ) * d ^ (-2 : ℤ) by (field_simp),
          mul_zpow, mul_zpow, mul_zpow, ← zpow_mul c, ← zpow_mul d,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1, hz2])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (c + d
      * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹ := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2]
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p * (b ^ k1
      * (-c + d * x) ^ k1 * (c + d * x) ^ k1 * ((d ^ k1) ^ 2)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : c + -1 * d * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hp5 := L.int_pow (v := c + -1 * d * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-c + d
      * x) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show c + -1 * d * x = (-1 : 𝕜) * (-c + d * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hn4 : (-1 : 𝕜) ^ k1 * b ^ k1 * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (-1 : 𝕜) ^ k1 * b ^ k1 * (c ^ k1) ^ 2 * ((d ^ k1) ^ 2)⁻¹ = ((-1 : 𝕜) ^ k1 * b ^ k1
        * (c ^ k1) ^ 2) / ((d ^ k1) ^ 2) by (generalize d ^ k1 = X7 at *; generalize b ^ k1 = X6 at *; generalize (-1 : 𝕜) ^ k1 = X5 at *; generalize c ^ k1 = X4 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 H6))) (pow_ne_zero _ (zpow_ne_zero k1 H3))) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨⟨H8, hp4.1⟩, hp5.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp2.1, hp3.1, hn4⟩,
      ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
    have hx5 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (e * x) m = X1 at *
    generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
    generalize (c + d * x) ^ k1 = X3 at *
    generalize c ^ k1 = X4 at *
    generalize b ^ k1 = X6 at *
    generalize d ^ k1 = X7 at *
    generalize (-c + d * x) ^ k1 = X8 at *
    field_simp
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
    have hx5 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (e * x) m = X1 at *
    generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
    generalize (c + d * x) ^ k1 = X3 at *
    generalize c ^ k1 = X4 at *
    generalize b ^ k1 = X6 at *
    generalize d ^ k1 = X7 at *
    generalize (-c + d * x) ^ k1 = X8 at *
    field_simp

theorem rule71_fractional_real : rule71.HoldsF .real := rule71_linear Laws.real

theorem rule71_fractional_complex : rule71.HoldsF .complex := rule71_linear Laws.complex

end

end OSR.Rubi.S1_1_2_8
