module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem ht : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem hf : intValue? (4:ℝ)=some 4 := (intValue?_eq _ _).2 (by norm_num)

theorem hm : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

def P (b c x : ℝ) := b*x^2+c*x^4

noncomputable def S (b c x : ℝ) := Real.sqrt (P b c x)

noncomputable def T (b c x : ℝ) := x*(S b c x)⁻¹

theorem source (env : String → ℝ) (x : ℝ) :
    Defined Interp.real (Function.update env "x" x) Rubi.S1_2_2_1.rule24.body ↔ 0<P (env "b") (env "c") x := by
  simp [Rubi.S1_2_2_1.rule24,Defined,eval,Interp.real,ht,hf,hm,P,Real.sqrt_eq_zero']
  exact le_of_lt

theorem identity (b c x:ℝ) (pos:0<P b c x) :
    (1-b*T b c x^2)*(S b c x)^2=c*x^4 := by
  have sq : S b c x ^ 2 = P b c x := Real.sq_sqrt pos.le
  have s0 : S b c x≠0 := (Real.sqrt_pos.mpr pos).ne'
  dsimp only [T]
  field_simp
  unfold P at sq
  linarith

def lp39QuarticSubst_sample (c : ℝ) : String → ℝ := fun s => if s="c" then c else 1

end

end OSR.Toolkit
