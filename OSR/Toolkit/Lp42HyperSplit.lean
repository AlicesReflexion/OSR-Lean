module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp42HyperRules

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

abbrev lp42HyperSplit_affine (u : Expr) := Statements.lp42HyperRules_add (.var "a") (Statements.lp42HyperRules_mul (.var "b") u)

abbrev output := Statements.lp42HyperRules_add (Statements.lp42HyperRules_mul (.var "a") (.var "I1")) (Statements.lp42HyperRules_mul (.var "b") (.var "I2"))

theorem splitAt (I : Interp K) (F H J : Expr)
    (point : ∀ env : String → K, Defined I env F → Defined I env H ∧ Defined I env J ∧
      eval I env F = env "a" * eval I env H + env "b" * eval I env J) :
    AntiderivRecHolds I "x" [] F output [("I1",H),("I2",J)] := by
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact source.mono fun _ h => (point _ h).1
    · exact source.mono fun _ h => (point _ h).2.1
  · exact Eventually.of_forall fun _ => ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  · have s := slopes ("I1",H) (by simp)
    have u := slopes ("I2",J) (by simp)
    rw [(point _ source.self_of_nhds).2.2]
    simp [eval,recEnv]
    exact (s.const_mul (env "a")).add (u.const_mul (env "b"))

theorem basic (I : Interp K) (W U : Expr) :
    AntiderivRecHolds I "x" [] (Statements.lp42HyperRules_mul W (lp42HyperSplit_affine U)) output [("I1",W),("I2",Statements.lp42HyperRules_mul W U)] := by
  apply splitAt
  intro env h
  refine ⟨h.1, ⟨h.1,h.2.2.2⟩,?_⟩
  simp only [eval]
  ring

theorem rightWeight (I : Interp K) (W U D : Expr) :
    AntiderivRecHolds I "x" [] (Statements.lp42HyperRules_mul (Statements.lp42HyperRules_mul W (lp42HyperSplit_affine U)) D) output
      [("I1",Statements.lp42HyperRules_mul W D),("I2",Statements.lp42HyperRules_mul (Statements.lp42HyperRules_mul W U) D)] := by
  apply splitAt
  intro env h
  refine ⟨⟨h.1.1,h.2⟩,⟨⟨h.1.1,h.1.2.2.2⟩,h.2⟩,?_⟩
  simp only [eval]
  ring

end

end OSR.Toolkit
