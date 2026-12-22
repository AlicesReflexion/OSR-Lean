module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Toolkit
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
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Sine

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem sin_r (u : ℝ) : Interp.real.sin u = Real.sin u := rfl

theorem cos_r (u : ℝ) : Interp.real.cos u = Real.cos u := rfl

theorem tan_r (u : ℝ) : Interp.real.tan u = Real.tan u := rfl

theorem tanDef_r (u : ℝ) : Interp.real.tanDefined u ↔ Real.cos u ≠ 0 := Iff.rfl

theorem one_sub_sin (u : ℝ) : 1 + -Real.sin u ^ 2 = Real.cos u ^ 2 := by
  rw [Real.sin_sq]; ring

end

end OSR.Rubi.S4_1
