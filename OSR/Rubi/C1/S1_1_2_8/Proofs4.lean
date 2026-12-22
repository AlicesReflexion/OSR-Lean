module

public import OSR.Toolkit.LinearCombinationNear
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
public import OSR.Rubi.C1.S1_1_2_5.Proofs2
public import OSR.Rubi.C1.S1_1_2_8.Proofs2
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus

def rule94_nondegenerate : CRule := {rule94 with
  id := rule94.id ++ "_nondegenerate", conditions := [.gt (.var "p") (.int (0)), .int (.var "n"), .gt (.int (0)) (.var "n")] ++ [.ne (.var "c") (.int 0)]}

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

theorem r1128c94Nondeg_proof  : AntiderivRecHolds Interp.real "x" rule94_nondegenerate.conditions rule94_nondegenerate.body rule94_nondegenerate.result rule94_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "c" ≠ 0 := by
    have tmp := guards (rule94_nondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rule94_nondegenerate,rule94,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have pos : 0<env "p" := by
    have tmp := guards (rule94_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule94_nondegenerate,rule94,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  rcases hn : intValue? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [rule94_nondegenerate,rule94,Defined,eval,im,i2,i3,i4,Interp.real,hn] at hs
  have vn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rule94_nondegenerate,rule94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  have sn : intValue? (env "n"+(1:ℝ))=some (jn+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vn];push_cast;ring)
  have sp : intValue? (env "p"+(-1:ℝ))=some (jp+(-1:ℤ)) := (intValue?_eq _ _).2 (by rw [vp];push_cast;ring)
  have ppos : 0<jp := by exact_mod_cast (show (0:ℝ)<jp by rwa [←vp])
  constructor
  · intro j mem
    esimp [rule94_nondegenerate,rule94,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule94_nondegenerate,rule94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule94_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule94_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule94_nondegenerate,rule94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule94_nondegenerate,rule94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp,recEnv,nz]
    · have h := (h1.const_mul (((env "a")*((env "c")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((1:ℝ)*((env "c")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule94_nondegenerate,rule94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp] at hs
      convert h using 1
      · funext z
        esimp [rule94_nondegenerate,rule94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp,recEnv]
      · esimp [rule94_nondegenerate,rule94,Defined,eval,im,i2,i3,i4,Interp.real,hn,hp,sn,sp]
        rw [Lp41ShiftedPower.next (env "c"+env "d"*t) jn (by grind)]
        rw [Toolkit.zpow_eq_zpow_add_neg_one_mul (env "a"+env "b"*t^2) jp ppos]
        generalize (env "c"+env "d"*t)^jn = Wn
        generalize (env "a"+env "b"*t^2)^(jp+ -1) = Wp
        field_simp [nz, (show t≠0 by grind)]
        ring

theorem rule94_nondegenerate_real : rule94_nondegenerate.Holds .real := r1128c94Nondeg_proof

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #143: raising `p` by 1. -/
theorem rubi1128r143_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule81.conditions
      rule81.body rule81.result
      rule81.integrals := by
  intro env hcs t hF
  simp [rule81, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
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

theorem rule81_fractional_real : rule81.HoldsF .real :=
  rubi1128r143_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule81_fractional_complex : rule81.HoldsF .complex :=
  rubi1128r143_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.1.2.8 #144: raising `n` by 1. -/
theorem rubi1128r144_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule82.conditions
      rule82.body rule82.result
      rule82.integrals := by
  intro env hcs t hF
  simp [rule82, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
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
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule82_fractional_real : rule82.HoldsF .real :=
  rubi1128r144_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule82_fractional_complex : rule82.HoldsF .complex :=
  rubi1128r144_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.1.2.8 #165: rewriting as the same integral. -/
theorem rubi1128r165_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule103.conditions
      rule103.body rule103.result
      rule103.integrals := by
  intro env hcs t hF
  simp [rule103, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule103_fractional_real : rule103.HoldsF .real :=
  rubi1128r165_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule103_fractional_complex : rule103.HoldsF .complex :=
  rubi1128r165_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r141` with the conditions `d ≠ 0`, `n + 2 p + 1 ≠ 0` and `n + 2 p + 2 ≠ 0`. -/
def rule79_nondegenerate : CRule :=
  { rule79 with
    id := rule79.id ++ "_nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 0) (.var "n"),
    .or (.nint (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p")))) (.ge (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 0))] ++ [.ne (.var "d") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0), .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #141: lowering `p` by 1. -/
theorem rubi1128r141Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule79_nondegenerate.conditions
      rule79_nondegenerate.body
        rule79_nondegenerate.result
      rule79_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule79_nondegenerate, rule79, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, -, -, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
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
  generalize hw1 : n + 2 * p + 1 = w1 at *
  generalize hw2 : n + 2 * p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule79_nondegenerate_fractional_real : rule79_nondegenerate.HoldsF
  .real :=
  rubi1128r141Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule79_nondegenerate_fractional_complex : rule79_nondegenerate.HoldsF
  .complex :=
  rubi1128r141Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r150` with the condition `d ≠ 0`. -/
def rule88_nondegenerate : CRule :=
  { rule88 with
    id := rule88.id ++ "_nondegenerate"
    conditions := [.gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #150: splitting into two integrals. -/
theorem rubi1128r150Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule88_nondegenerate.conditions
      rule88_nondegenerate.body
        rule88_nondegenerate.result
      rule88_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule88_nondegenerate, rule88, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨⟨hn1, ho1⟩, hn2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2) 2 = 0 ∨ P.powDefined (I.root (a + b * x ^ 2) 2)
    (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize I.root (a + b * t ^ 2) 2 = z1 at *
  generalize I.root (c + d * t) 2 = z2 at *
  field_simp
  grind

theorem rule88_nondegenerate_fractional_real : rule88_nondegenerate.HoldsF
  .real :=
  rubi1128r150Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule88_nondegenerate_fractional_complex : rule88_nondegenerate.HoldsF
  .complex :=
  rubi1128r150Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r155` with the condition `d ≠ 0`. -/
def rule93_nondegenerate : CRule :=
  { rule93 with
    id := rule93.id ++ "_nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #155: splitting into two integrals. -/
theorem rubi1128r155Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule93_nondegenerate.conditions
      rule93_nondegenerate.body
        rule93_nondegenerate.result
      rule93_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule93_nondegenerate, rule93, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, ho2, ho3, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho23n := oc.ne _ _ (oc.trans _ _ _ ho2 ho3)
  have ho3n := oc.ne _ _ ho3
  have ho31n := oc.ne _ _ (oc.trans _ _ _ ho3 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow t (m + (-1)) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule93_nondegenerate_fractional_real : rule93_nondegenerate.HoldsF
  .real :=
  rubi1128r155Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule93_nondegenerate_fractional_complex : rule93_nondegenerate.HoldsF
  .complex :=
  rubi1128r155Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r157` with the condition `b ≠ 0`. -/
def rule95_nondegenerate : CRule :=
  { rule95 with
    id := rule95.id ++ "_nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 0),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #157: splitting into two integrals. -/
theorem rubi1128r157Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule95_nondegenerate.conditions
      rule95_nondegenerate.body
        rule95_nondegenerate.result
      rule95_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule95_nondegenerate, rule95, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-2)) = P.pow (c + d * t) n / (c + d * t) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-2)) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule95_nondegenerate_fractional_real : rule95_nondegenerate.HoldsF
  .real :=
  rubi1128r157Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule95_nondegenerate_fractional_complex : rule95_nondegenerate.HoldsF
  .complex :=
  rubi1128r157Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r158` with the condition `b ≠ 0`. -/
def rule96_nondegenerate : CRule :=
  { rule96 with
    id := rule96.id ++ "_nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .gt (.var "m") (.int 1),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #158: splitting into two integrals. -/
theorem rubi1128r158Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule96_nondegenerate.conditions
      rule96_nondegenerate.body
        rule96_nondegenerate.result
      rule96_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule96_nondegenerate, rule96, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, hl1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + (-2)) = P.pow (e * t) m / (e * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (e * t) (m + (-2)) = W1 at *
  generalize P.pow (c + d * t) n = W2 at *
  generalize P.pow (e * t) m = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule96_nondegenerate_fractional_real : rule96_nondegenerate.HoldsF
  .real :=
  rubi1128r158Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule96_nondegenerate_fractional_complex : rule96_nondegenerate.HoldsF
  .complex :=
  rubi1128r158Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r159` with the condition `b ≠ 0`. -/
def rule97_nondegenerate : CRule :=
  { rule97 with
    id := rule97.id ++ "_nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #159: splitting into two integrals. -/
theorem rubi1128r159Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule97_nondegenerate.conditions
      rule97_nondegenerate.body
        rule97_nondegenerate.result
      rule97_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule97_nondegenerate, rule97, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, ho3, ho4, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho34n := oc.ne _ _ (oc.trans _ _ _ ho3 ho4)
  have ho4n := oc.ne _ _ ho4
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule97_nondegenerate_fractional_real : rule97_nondegenerate.HoldsF
  .real :=
  rubi1128r159Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule97_nondegenerate_fractional_complex : rule97_nondegenerate.HoldsF
  .complex :=
  rubi1128r159Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r161` with the condition `a ≠ 0`. -/
def rule99_nondegenerate : CRule :=
  { rule99 with
    id := rule99.id ++ "_nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #161: splitting into two integrals. -/
theorem rubi1128r161Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule99_nondegenerate.conditions
      rule99_nondegenerate.body
        rule99_nondegenerate.result
      rule99_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule99_nondegenerate, rule99, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hl1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (e * t) (m + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule99_nondegenerate_fractional_real : rule99_nondegenerate.HoldsF
  .real :=
  rubi1128r161Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule99_nondegenerate_fractional_complex : rule99_nondegenerate.HoldsF
  .complex :=
  rubi1128r161Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.linearParts_affine _root_.OSR.Toolkit.Statements.evenPower
  _root_.OSR.Toolkit.Statements.evenBinomial_weight _root_.OSR.Toolkit.Statements.evenBinomial_coeff _root_.OSR.Rubi.S1_1_2_8.rule52 _root_.OSR.Rubi.S1_1_2_8.rule72
  _root_.OSR.Rubi.S1_1_2_8.rule94 _root_.OSR.Rubi.S1_1_2_8.rule106
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #94: raising the exponent of `c + d x` and lowering that of `a + b x^2`. -/
theorem r1128c94Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule94_nondegenerate.conditions rule94_nondegenerate.body
      rule94_nondegenerate.result rule94_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule94_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hc⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hX⟩ := hF
  have ht := K.ne_of_closed_neg_one hX.self_of_nhds
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a * c⁻¹)).add (h2.const_mul (-c⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one n hL0]
  generalize P.pow (c + d * t) n = V
  generalize P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rule94_nondegenerate_fractional_real : rule94_nondegenerate.HoldsF .real :=
  r1128c94Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule94_nondegenerate_fractional_complex : rule94_nondegenerate.HoldsF .complex :=
  r1128c94Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_2_8

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_8.rule94_fractional_complex : OSR.Rubi.S1_1_2_8.rule94.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule94_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule94, OSR.Rubi.S1_1_2_8.rule94_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule94_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule94_fractional_real : OSR.Rubi.S1_1_2_8.rule94.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule94_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule94, OSR.Rubi.S1_1_2_8.rule94_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule94_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule94_real : OSR.Rubi.S1_1_2_8.rule94.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_8.rule94_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule94, OSR.Rubi.S1_1_2_8.rule94_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule94_nondegenerate_real

theorem OSR.Rubi.S1_1_2_8.rule88_fractional_complex : OSR.Rubi.S1_1_2_8.rule88.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule88_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule88, OSR.Rubi.S1_1_2_8.rule88_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule88_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule88_fractional_real : OSR.Rubi.S1_1_2_8.rule88.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule88_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule88, OSR.Rubi.S1_1_2_8.rule88_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule88_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule93_fractional_complex : OSR.Rubi.S1_1_2_8.rule93.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule93_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule93, OSR.Rubi.S1_1_2_8.rule93_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule93_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule93_fractional_real : OSR.Rubi.S1_1_2_8.rule93.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule93_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule93, OSR.Rubi.S1_1_2_8.rule93_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule93_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule95_fractional_complex : OSR.Rubi.S1_1_2_8.rule95.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule95_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule95, OSR.Rubi.S1_1_2_8.rule95_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule95_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule95_fractional_real : OSR.Rubi.S1_1_2_8.rule95.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule95_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule95, OSR.Rubi.S1_1_2_8.rule95_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule95_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule96_fractional_complex : OSR.Rubi.S1_1_2_8.rule96.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule96_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule96, OSR.Rubi.S1_1_2_8.rule96_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule96_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule96_fractional_real : OSR.Rubi.S1_1_2_8.rule96.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule96_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule96, OSR.Rubi.S1_1_2_8.rule96_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule96_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule97_fractional_complex : OSR.Rubi.S1_1_2_8.rule97.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule97_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule97, OSR.Rubi.S1_1_2_8.rule97_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule97_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule97_fractional_real : OSR.Rubi.S1_1_2_8.rule97.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule97_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule97, OSR.Rubi.S1_1_2_8.rule97_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule97_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule99_fractional_complex : OSR.Rubi.S1_1_2_8.rule99.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule99_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule99, OSR.Rubi.S1_1_2_8.rule99_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule99_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule99_fractional_real : OSR.Rubi.S1_1_2_8.rule99.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule99_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule99, OSR.Rubi.S1_1_2_8.rule99_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule99_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule98_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule98.conditions rule98.body rule98.result rule98.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule98, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) + 1 / 2 := by linear_combination hi2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hb1 : (e * x) ^ k2 = e ^ k2 * x ^ k2 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp1 := L.half_pow (v := e * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (e * x) 2 * (e ^ k2
      * x ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H9 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp2 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H9
      (by push_cast; ring) (by rw [hb2])
  have hz2 : e ^ (k2 + 1) = e ^ k2
      * e := zpow_shift (n := k2) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := e) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := e ^ k2 * e) (k2 + 1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 + 1) = x ^ k2
      * x := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := x ^ k2 * x) (k2 + 1) (hn1)
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn3 : I.root (e * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 = I.root (c + d * x) 2 * I.root (e
        * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne hr2 (L.pow.ne_zero _ _ H9))) ((L.root_ne hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨⟨⟨hr1, hr2⟩, hn3⟩, ⟨hp4.1, hp5.1⟩, H10⟩, hp3.1, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H9))
  have hx2 : I.root (e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ hr2
  generalize I.root (e * x) 2 = X1 at *
  generalize e ^ k2 = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x) + X4 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule98_fractional_real : rule98.HoldsF .real := rule98_linear Laws.real

theorem rule98_fractional_complex : rule98.HoldsF .complex := rule98_linear Laws.complex

theorem rule102_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule102.conditions rule102.body rule102.result rule102.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule102, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp1 := L.half_pow (v := e * x) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (e * x) 2 * (e ^ k1
      * x ^ k1)) k1 H7
      (by ring) (by rw [hb1])
  have hz1 : e ^ (k1 + 1) = e ^ k1
      * e := zpow_shift (n := k1) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := e ^ k1 * e) (k1 + 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := x) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := x ^ k1 * x) (k1 + 1) (hn1)
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn3 : I.root (c + d * x) 2 ≠ 0 := fun h => H9 (by linear_combination (a + b * x ^ 2) * h)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 = I.root (c + d * x) 2 * I.root (e
        * x) 2 by ring]
    exact mul_ne_zero (hn3) ((L.root_ne hr1 (L.pow.ne_zero _ _ H7)))
  have hn5 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H8⟩, hn4⟩, hp3.1, hn6⟩, hp2.1, ?_⟩
  have hx1 : I.root (e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  generalize I.root (e * x) 2 = X1 at *
  generalize e ^ k1 = X2 at *
  generalize x ^ k1 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp

theorem rule102_fractional_real : rule102.HoldsF .real := rule102_linear Laws.real

theorem rule102_fractional_complex : rule102.HoldsF .complex := rule102_linear Laws.complex

/-- RUBI 1.1.2.8 #162, with b c^2 + a d^2 ≠ 0. -/
def rule100_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_8_r162_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:162"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "c")) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["e", "m", "c", "d", "n", "a", "b"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 0),
    .nint (.var "m"),
    .nint (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 200796
  description := "RUBI 1.1.2.8 #162"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:162" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#162"

theorem rule100_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule100_nondegenerate.conditions rule100_nondegenerate.body rule100_nondegenerate.result rule100_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule100_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨-, Hg1, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H8⟩, ⟨hp1.1, hp2.1⟩, H9⟩, ⟨H6, H6⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c ^ 2 + a * d ^ 2 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule100_nondegenerate_fractional_real : rule100_nondegenerate.HoldsF .real := rule100_nondegenerate_linear Laws.real

theorem rule100_nondegenerate_fractional_complex : rule100_nondegenerate.HoldsF .complex := rule100_nondegenerate_linear Laws.complex

/-- RUBI 1.1.2.8 #163, with -a b^(-1) ≥ 0. -/
def rule101_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_8_r163_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:163"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .mul (.int (-1)) (.var "x")))) (.int (-1)))))]
  independent := ["e", "c", "d", "a", "b"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 200797
  description := "RUBI 1.1.2.8 #163"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:163" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#163"

theorem rule101_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule101_nondegenerate.conditions rule101_nondegenerate.body rule101_nondegenerate.result rule101_nondegenerate.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule101_nondegenerate, Away, Conds, CondVal, Doms, Dom, val, withHoles,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.radicand_linear (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H3
  have hr2 : e * x ≠ 0 := L.radicand_linear (a := 0) (b := e) (f := fun y => e * y)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hq_1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp
  have hn1 : x + I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x - I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn2 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a
        * b⁻¹) 2 + x) = I.root (c + d * x) 2 * I.root (e * x) 2 * (x + I.root (-1 * a
        * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H8 hr1)) ((L.root_ne H7 hr2))) (hn1)
  have hn3 : x - I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x + I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) = (-1)
        * I.root (c + d * x) 2 * I.root (e * x) 2 * (x - I.root (-1 * a * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne H8 hr1))) ((L.root_ne H7 hr2))) (hn3)
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H5, (L.root_of_nonneg _ Hg1)⟩, hn2⟩, ⟨⟨H7, H8⟩, H5,
      (L.root_of_nonneg _ Hg1)⟩, hn4⟩, ⟨mul_ne_zero (by norm_num) (H5),
      mul_ne_zero (by norm_num) (H5)⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * b⁻¹) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H5))))
  have hn5 : x ≠ 0 := fun h => hr2 (by linear_combination e * h)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H8 hr1)
  have hx3 : I.root (e * x) 2 ≠ 0 := (L.root_ne H7 hr2)
  have hn6 : I.root (-1 * a * b⁻¹) 2 + x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : I.root (-1 * a * b⁻¹) 2 + -1 * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn9 : a + b * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hd1 : x ≠ 0 := hn5
  have hs2 := L.root_sq _ H8
  have hs3 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp
  generalize I.root (e * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (-1 * a * b⁻¹) 2 = X3 at *
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H1).1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : a = -(b * X3 ^ 2) := by linear_combination hs3
  generalize eD1 : X3 + x = D1 at *
  generalize eD2 : X3 + -1 * x = D2 at *
  generalize eD3 : (-(b * X3 ^ 2)) + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule101_nondegenerate_fractional_real : rule101_nondegenerate.HoldsF .real := rule101_nondegenerate_linear NearLaws.real

theorem rule101_nondegenerate_fractional_complex : rule101_nondegenerate.HoldsF .complex := rule101_nondegenerate_linear NearLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule80_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule80.conditions rule80.body rule80.result rule80.integrals := by
  refine L.reduction (derivative% rule80) rfl (by decide) fun env hc x hF => ?_
  simp only [rule80, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Ho1, Hg1, -, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule80_fractional_real : rule80.HoldsF .real := rule80_reduction Laws.real .real

theorem rule80_fractional_complex : rule80.HoldsF .complex := rule80_reduction Laws.complex .complex

theorem rule83_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule83.conditions rule83.body rule83.result rule83.integrals := by
  refine L.reduction (derivative% rule83) rfl (by decide) fun env hc x hF => ?_
  simp only [rule83, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp2.1, H6⟩, ⟨⟨H5, mul_ne_zero (H4) ((L.root_of_pos _ Hg1).2)⟩, H4⟩, ?_⟩
  have hx1 : n ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule83_fractional_real : rule83.HoldsF .real := rule83_reduction Laws.real

theorem rule83_fractional_complex : rule83.HoldsF .complex := rule83_reduction Laws.complex

theorem rule84_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals := by
  refine L.reduction (derivative% rule84) rfl (by decide) fun env hc x hF => ?_
  simp only [rule84, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H8⟩, ⟨⟨⟨H7, hp1.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule84_fractional_real : rule84.HoldsF .real := rule84_reduction Laws.real

theorem rule84_fractional_complex : rule84.HoldsF .complex := rule84_reduction Laws.complex

theorem rule92_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92.conditions rule92.body rule92.result rule92.integrals := by
  refine L.reduction (derivative% rule92) rfl (by decide) fun env hc x hF => ?_
  simp only [rule92, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, ⟨k2, hi1⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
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
  have hp3 := L.shift (v := a + b * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x ^ 2) ((k2 : 𝕜) / 2) * (a + b * x ^ 2)) 1 1 H10 rfl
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
  have hp7 := L.shift (v := a + b * x ^ 2) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x ^ 2) ((k2 : 𝕜) / 2)) 1 0 H10 rfl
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
      hp5.1, mul_ne_zero (mul_ne_zero (H6) ((zpow_ne_zero k1 H3))) (H1)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (a + b * x ^ 2) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize x ^ k1 = X3 at *
  generalize (c + d * x) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + n + 2 * ((k2 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule92_fractional_real : rule92.HoldsF .real := rule92_reduction Laws.real

theorem rule92_fractional_complex : rule92.HoldsF .complex := rule92_reduction Laws.complex

end

end OSR.Rubi.S1_1_2_8
