module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.C4.S4_1_3_1.Stated
public import OSR.Rubi.C4.S4_1_4_1.Stated
public import OSR.Rubi.C4.S4_1_4_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp39ElementaryProofs
public import OSR.Toolkit.LocalSimp.Lp43ElementaryProofs
public import OSR.Toolkit.Lp43ElementaryTriple
public import OSR.Toolkit.Lp60Cx1
public import OSR.Toolkit.Lp60Cx21
public import OSR.Toolkit.Lp62Cx1
public import OSR.Toolkit.Lp62Cx19
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_1_1

@[expose] public section
noncomputable section

/-! # Rubi section 4.1: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem bad_argument {r : CRule} (shape : r.shape = .antiderivSubst) {env : String → ℝ} {t : ℝ}
    (guards : ∀ k ∈ r.conditions, k.Holds Interp.real env)
    (input : ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env r.x v) r.body)
    {i : String × Expr} (mem : i ∈ r.integrals) {g : Expr} (lookup : r.substs.lookup i.1 = some g)
    (bad : ¬Defined Interp.real (Function.update env r.x t) g) : ¬r.Holds .real := by
  intro holds
  have h : AntiderivSubstHolds Interp.real r.x r.conditions r.body r.result r.integrals r.substs := by
    simpa [CRule.Holds, shape] using holds
  exact bad ((((h env guards t input).1 i mem).1.self_of_nhds _ lookup))

noncomputable def envPole (rad : Bool) (s : String) : ℝ :=
  if rad then match s with
    | "a" | "c" | "f" => 1 | "b" => -1 | "e" => Real.pi/2 | _ => 0
  else if s="d" then 1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.readTwoC _root_.OSR.Toolkit.lp39ElementaryProofs_readTwo _root_.OSR.Toolkit.readNegOneC _root_.OSR.Toolkit.lp39ElementaryProofs_readNegOne
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Replacing a single residual integrand requires its domain and value at every
    admissible input. The consumer may choose any primitive for the residual. -/
theorem replace_one {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (F H : Expr) (cs : List Cond)
    (step : ∀ env : String → K, Defined I env F → Defined I env H ∧ eval I env H = eval I env F) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    exact (step _ hv).1
  · intro Φ hΦ
    have d := hΦ ("I1", H) (by simp)
    rw [(step _ source.self_of_nhds).2] at d
    exact ⟨Eventually.of_forall fun _ => trivial, by simpa [eval, recEnv] using d⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.lp43ElementaryProofs_intZ _root_.OSR.Toolkit.lp43ElementaryProofs_intTh _root_.OSR.Toolkit.lp43ElementaryProofs_intT _root_.OSR.Toolkit.lp43ElementaryProofs_intS _root_.OSR.Toolkit.lp43ElementaryProofs_intO _root_.OSR.Toolkit.lp43ElementaryProofs_intM6 _root_.OSR.Toolkit.lp43ElementaryProofs_intM4 _root_.OSR.Toolkit.lp43ElementaryProofs_intM3 _root_.OSR.Toolkit.lp43ElementaryProofs_intM2 _root_.OSR.Toolkit.lp43ElementaryProofs_intM1 _root_.OSR.Toolkit.lp43ElementaryProofs_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem bump (w : ℝ) (j : ℤ) (k : ℕ) (defined : j < 0 → w ≠ 0) :
    w^(j+(k:ℤ)) = w^j*w^k := by
  by_cases h : w = 0
  · have hj : 0 ≤ j := by by_contra! hneg; exact defined hneg h
    lift j to ℕ using hj with j
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast,pow_add]
  · rw [zpow_add₀ h, zpow_natCast]

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def coeffs3 : Expr → Expr × Expr × Expr
  | .app2 .add (.app2 .add (.app2 .mul A _) (.app2 .mul _ (.app2 .mul B _))) (.app2 .mul _ (.app2 .mul C _)) => (A,B,C)
  | _ => (.int 0,.int 0,.int 0)

theorem triple {cs : List Cond} (F X Y Z A B C : Expr)
    (hA : "x" ∉ A.varList ∧ ∀ h ∈ Toolkit.lp43ElementaryTriple_holes, h ∉ A.varList)
    (hB : "x" ∉ B.varList ∧ ∀ h ∈ Toolkit.lp43ElementaryTriple_holes, h ∉ B.varList)
    (hC : "x" ∉ C.varList ∧ ∀ h ∈ Toolkit.lp43ElementaryTriple_holes, h ∉ C.varList)
    (work : ∀ env : String → ℝ, (∀ g ∈ cs, g.Holds .real env) → ∀ t,
      let e := Function.update env "x" t
      Defined .real e F →
        Defined .real env A ∧ Defined .real env B ∧ Defined .real env C ∧
        Defined .real e X ∧ Defined .real e Y ∧ Defined .real e Z ∧
        eval .real e F = eval .real env A * eval .real e X -
          eval .real env B * eval .real e Y - eval .real env C * eval .real e Z) :
    AntiderivRecHolds Interp.real "x" cs F (Toolkit.sum3 A B C) [("I1",X),("I2",Y),("I3",Z)] := by
  intro env gs t source
  obtain ⟨a,b,c,_,_,_,eq⟩ := work env gs t source.self_of_nhds
  refine ⟨?_,fun Φ hΦ => ?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.1
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.2.1
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.2.2.1
  · have x := hΦ ("I1",X) (by simp)
    have y := hΦ ("I2",Y) (by simp)
    have z := hΦ ("I3",Z) (by simp)
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons,List.map_nil,Defined,
        (eval_recEnv_const hA.1 hA.2 env Φ v).2,(eval_recEnv_const hB.1 hB.2 env Φ v).2,
        (eval_recEnv_const hC.1 hC.2 env Φ v).2,a,b,c,true_and]
    · rw [eq]
      convert ((x.const_mul (eval .real env A)).sub (y.const_mul (eval .real env B))).sub
        (z.const_mul (eval .real env C)) using 1
      funext v
      simp only [List.map_cons,List.map_nil,eval,
        (eval_recEnv_const hA.1 hA.2 env Φ v).1,(eval_recEnv_const hB.1 hB.2 env Φ v).1,
        (eval_recEnv_const hC.1 hC.2 env Φ v).1]
      simp [recEnv, sub_eq_add_neg]

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx1_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp60Cx1_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp60Cx1_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp60Cx1_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp60Cx1_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp60Cx1_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp60Cx1_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp60Cx1_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp60Cx1_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp60Cx1_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp60Cx1_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp60Cx1_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp60Cx1_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp60Cx1_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp60Cx1_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp60Cx1_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp60Cx1_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp60Cx1_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp60Cx1_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp60Cx1_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp60Cx1_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp60Cx1_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp60Cx1_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp60Cx1_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp60Cx1_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp60Cx1_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx1_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx1_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp60Cx1_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx21_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp60Cx21_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp60Cx21_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp60Cx21_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp60Cx21_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp60Cx21_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp60Cx21_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp60Cx21_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp60Cx21_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp60Cx21_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp60Cx21_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp60Cx21_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp60Cx21_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp60Cx21_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp60Cx21_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp60Cx21_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp60Cx21_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp60Cx21_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp60Cx21_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp60Cx21_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp60Cx21_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp60Cx21_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp60Cx21_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp60Cx21_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp60Cx21_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp60Cx21_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx21_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx21_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp60Cx21_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx1_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx1_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx1_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx1_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx1_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx1_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx1_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx1_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx1_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx1_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx1_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx1_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx1_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx1_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx1_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx1_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx1_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx1_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx1_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx1_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx1_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx1_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx1_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx1_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx1_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx1_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx1_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx1_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx1_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx19_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx19_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx19_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx19_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx19_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx19_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx19_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx19_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx19_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx19_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx19_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx19_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx19_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx19_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx19_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx19_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx19_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx19_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx19_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx19_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx19_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx19_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx19_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx19_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx19_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx19_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx19_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx19_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx19_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec211_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec264_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec264_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec280_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec280_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec280_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec280_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec280_zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec281_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec281_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec281_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec281_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec281_zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec282_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec282_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec282_zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec293_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec296_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec296_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem sin_r (u : ℝ) : Interp.real.sin u = Real.sin u := rfl

theorem cos_r (u : ℝ) : Interp.real.cos u = Real.cos u := rfl

theorem tan_r (u : ℝ) : Interp.real.tan u = Real.tan u := rfl

theorem tanDef_r (u : ℝ) : Interp.real.tanDefined u ↔ Real.cos u ≠ 0 := Iff.rfl

theorem one_sub_sin (u : ℝ) : 1 + -Real.sin u ^ 2 = Real.cos u ^ 2 := by
  rw [Real.sin_sq]; ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_0_1.rule2
  _root_.OSR.Rubi.S4_1_1_3.rule1_listRule1
  _root_.OSR.Rubi.S4_1_1_2.rule33
  _root_.OSR.Rubi.S4_1_0_2.rule17
  _root_.OSR.Rubi.S4_1_1_2.rule3_x
  _root_.OSR.Rubi.S4_1_1_2.rule25
  _root_.OSR.Rubi.S4_1_1_2.rule26
  _root_.OSR.Rubi.S4_1_1_3.rule24
  _root_.OSR.Rubi.S4_1_0_1.rule10
  _root_.OSR.Rubi.S4_1_0_1.rule7
  _root_.OSR.Rubi.S4_1_0_1.rule8
  _root_.OSR.Rubi.S4_1_0_1.rule9
  _root_.OSR.Rubi.S4_1_1_1.rule19
  _root_.OSR.Rubi.S4_1_1_1.rule26
  _root_.OSR.Rubi.S4_1_1_1.rule3
  _root_.OSR.Rubi.S4_1_1_1.rule4
  _root_.OSR.Rubi.S4_1_0_2.rule11
  _root_.OSR.Rubi.S4_1_0_2.rule20
  _root_.OSR.Rubi.S4_1_0_2.rule21
  _root_.OSR.Rubi.S4_1_0_2.rule22
  _root_.OSR.Rubi.S4_1_0_2.rule23
  _root_.OSR.Rubi.S4_1_0_2.rule24
  _root_.OSR.Rubi.S4_1_0_2.rule25
  _root_.OSR.Rubi.S4_1_1_1.rule34
  _root_.OSR.Rubi.S4_1_0_3.rule10
  _root_.OSR.Rubi.S4_1_0_3.rule7
  _root_.OSR.Rubi.S4_1_0_3.rule8
  _root_.OSR.Rubi.S4_1_0_3.rule9
  _root_.OSR.Rubi.S4_1_0_1.rule5
  _root_.OSR.Rubi.S4_1_0_1.rule6
  _root_.OSR.Rubi.S4_1_0_3.rule14
  _root_.OSR.Rubi.S4_1_1_3.rule23
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4_1_1_real_trig : (∀ z, HasDerivAt Interp.real.sin (Interp.real.cos z) z) ∧
    (∀ z, HasDerivAt Interp.real.cos (-Interp.real.sin z) z) ∧
      ∀ z, Interp.real.sin z ^ 2 + Interp.real.cos z ^ 2 = 1 :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, Real.sin_sq_add_cos_sq⟩

theorem section4_1_1_complex_trig : (∀ z, HasDerivAt Interp.complex.sin (Interp.complex.cos z) z) ∧
    (∀ z, HasDerivAt Interp.complex.cos (-Interp.complex.sin z) z) ∧
      ∀ z, Interp.complex.sin z ^ 2 + Interp.complex.cos z ^ 2 = 1 :=
  ⟨Complex.hasDerivAt_sin, Complex.hasDerivAt_cos, Complex.sin_sq_add_cos_sq⟩

theorem section4_1_1_real_ord :
    (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.real] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> linarith

theorem section4_1_1_complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

theorem half_complex (k : ℤ) (h : (2 : ℂ)⁻¹ = k) : False :=
  Toolkit.section4_1_1_half_real k (by have := congrArg Complex.re h; simpa using this)

theorem real_tri : (∀ z, Interp.real.tan z = Interp.real.sin z * (Interp.real.cos z)⁻¹) ∧
    (∀ z, Interp.real.fn .sec z = (Interp.real.cos z)⁻¹) ∧
      (∀ z, Interp.real.fn .csc z = (Interp.real.sin z)⁻¹) ∧
      (∀ z, Interp.real.cos z ≠ 0 → Interp.real.fnDefined .sec z) ∧
      ∀ z, Interp.real.tanDefined z → Interp.real.cos z ≠ 0 :=
  ⟨fun z => by simpa [Interp.real, div_eq_mul_inv] using Real.tan_eq_sin_div_cos z,
    fun z => by simp [Interp.real, Fn.sec, one_div], fun z => by simp
      [Interp.real, Fn.csc, one_div], fun _ h => h, fun _ h => h⟩

theorem complex_tri :
    (∀ z, Interp.complex.tan z = Interp.complex.sin z * (Interp.complex.cos z)⁻¹) ∧
    (∀ z, Interp.complex.fn .sec z = (Interp.complex.cos z)⁻¹) ∧
      (∀ z, Interp.complex.fn .csc z = (Interp.complex.sin z)⁻¹) ∧
      (∀ z, Interp.complex.cos z ≠ 0 → Interp.complex.fnDefined .sec z) ∧
      ∀ z, Interp.complex.tanDefined z → Interp.complex.cos z ≠ 0 :=
  ⟨fun z => by simpa [Interp.complex, div_eq_mul_inv] using Complex.tan_eq_sin_div_cos z,
    fun z => by simp [Interp.complex, FnC.sec, one_div], fun z => by simp
      [Interp.complex, FnC.csc, one_div], fun _ h => h, fun _ h => h⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_3_1.rule21_listRule21
  _root_.OSR.Rubi.S4_1_3_1.rule37_listRule37
  _root_.OSR.Rubi.S4_1_3_1.rule9
  _root_.OSR.Rubi.S4_1_4_1.rule7
  _root_.OSR.Rubi.S4_1_4_2.rule13
  _root_.OSR.Rubi.S4_1_4_2.rule35
  _root_.OSR.Rubi.S4_1_4_2.rule4
  _root_.OSR.Rubi.S4_1_3_1.rule6_listRule6
  _root_.OSR.Rubi.S4_1_4_1.rule1
  _root_.OSR.Rubi.S4_1_4_1.rule10
  _root_.OSR.Rubi.S4_1_4_1.rule13
  _root_.OSR.Rubi.S4_1_4_1.rule6
  _root_.OSR.Rubi.S4_1_4_2.rule20
  _root_.OSR.Rubi.S4_1_4_2.rule3_listRule3
  _root_.OSR.Rubi.S4_1_3_1.rule24
  _root_.OSR.Rubi.S4_1_3_1.rule5
  _root_.OSR.Rubi.S4_1_4_1.rule11
  _root_.OSR.Rubi.S4_1_4_1.rule12
  _root_.OSR.Rubi.S4_1_4_1.rule2
  _root_.OSR.Rubi.S4_1_4_2.rule1
  _root_.OSR.Rubi.S4_1_4_2.rule14
  _root_.OSR.Rubi.S4_1_4_2.rule19
  _root_.OSR.Rubi.S4_1_4_2.rule2
  _root_.OSR.Rubi.S4_1_4_2.rule36
  _root_.OSR.Rubi.S4_1_3_1.rule34
  _root_.OSR.Rubi.S4_1_3_1.rule23_listRule23
  _root_.OSR.Rubi.S4_1_4_1.rule3
  _root_.OSR.Rubi.S4_1_4_1.rule15
  _root_.OSR.Rubi.S4_1_4_2.rule17
  _root_.OSR.Rubi.S4_1_4_2.rule18
  _root_.OSR.Rubi.S4_1_4_2.rule6
  _root_.OSR.Rubi.S4_1_4_1.rule14
  _root_.OSR.Rubi.S4_1_4_1.rule5
  _root_.OSR.Rubi.S4_1_4_2.rule11
  _root_.OSR.Rubi.S4_1_4_2.rule12
  _root_.OSR.Rubi.S4_1_4_2.rule5
  _root_.OSR.Rubi.S4_1_3_1.rule18
  _root_.OSR.Rubi.S4_1_3_1.rule19
  _root_.OSR.Rubi.S4_1_4_2.rule15
  _root_.OSR.Rubi.S4_1_4_2.rule16
  _root_.OSR.Rubi.S4_1_4_2.rule7_listRule7
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4_1_3_real_trig : (∀ z, HasDerivAt Interp.real.sin (Interp.real.cos z) z) ∧
    (∀ z, HasDerivAt Interp.real.cos (-Interp.real.sin z) z) ∧
      ∀ z, Interp.real.sin z ^ 2 + Interp.real.cos z ^ 2 = 1 :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, Real.sin_sq_add_cos_sq⟩

theorem section4_1_3_complex_trig : (∀ z, HasDerivAt Interp.complex.sin (Interp.complex.cos z) z) ∧
    (∀ z, HasDerivAt Interp.complex.cos (-Interp.complex.sin z) z) ∧
      ∀ z, Interp.complex.sin z ^ 2 + Interp.complex.cos z ^ 2 = 1 :=
  ⟨Complex.hasDerivAt_sin, Complex.hasDerivAt_cos, Complex.sin_sq_add_cos_sq⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4_1_5_real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem section4_1_5_complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

end OSR.Rubi.S4_1
