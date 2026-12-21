module

public import OSR.Calculus
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Rubi.C3.S3_2_3.Stated
public import OSR.Rule
public import OSR.Toolkit.Lp48LogProportional
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp48LogProportional

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]

/-- The nonzero-base power law also has a zero-base case when both component
powers have nonnegative exponents. -/
theorem addpowers (y : K) (p q : ℤ)
    (hp : p<0 → y≠0) (hq : q<0 → y≠0) :
    y^(p+q)=y^p*y^q := by
  by_cases hy : y=0
  · have pn : 0≤p := by by_contra! h; exact hp h hy
    have qn : 0≤q := by by_contra! h; exact hq h hy
    lift p to ℕ using pn with i
    lift q to ℕ using qn with j
    rw [← Nat.cast_add, zpow_natCast,zpow_natCast,zpow_natCast,_root_.pow_add]
  · exact zpow_add₀ hy _ _

theorem lp48LogTransfer_factor (A Y b d f : K) (p q : ℤ) (rel : A*d=b*Y)
    (safe : d≠0 ∨ p=0) (ha : p<0 → A≠0) (hy : q<0 → Y≠0) :
    (p<0 → b≠0) ∧ (p<0 → d≠0) ∧ d^p≠0 ∧ (p+q<0 → Y≠0) ∧
    f*A^p*Y^q = b^p*f*(d^p)⁻¹*Y^(p+q) := by
  rcases safe with hd|rfl
  · have split : A = b*d⁻¹*Y := by field_simp [hd]; linear_combination rel
    have yp (n : p<0) : Y≠0 := by intro h; exact ha n (by rw [split,h,mul_zero])
    refine ⟨?_,fun _ => hd,zpow_ne_zero _ hd,?_,?_⟩
    · intro h eq
      exact ha h (by simp [split,eq])
    · intro h
      by_cases neg : p<0
      · exact yp neg
      · exact hy (by omega)
    · rw [split,mul_zpow,mul_zpow,inv_zpow,addpowers Y p q yp hy]
      ring
  · simpa using hy

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem factor_at (I : Interp K) (env : String → K) (z weight : K)
    (guards : ∀ g ∈ lp48LogProportional_repaired.conditions, g.Holds I env)
    (source : Defined I (weightedEnv env z weight) Statements.inputBase) :
    Defined I (weightedEnv env z weight) Statements.outputBase ∧
    eval I (weightedEnv env z weight) Statements.inputBase=eval I (weightedEnv env z weight) Statements.outputBase := by
  have det := guards lp48LogProportional_repaired.conditions[0] (by exact List.getElem_mem ..)
  have cond := guards lp48LogProportional_repaired.conditions[2] (by exact List.getElem_mem ..)
  simp [Rubi.S3_2_3.rule1,lp48LogProportional_repaired,Cond.Holds,Defined,eval] at det cond
  have rel : (env "a"+env "b"*z)*env "d"=env "b"*(env "c"+env "d"*z) := by
    linear_combination -det
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  rcases hr : I.toInt? (env "p") with _|p
  · simp [Defined,eval,weightedEnv,hr] at source
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,weightedEnv,hq] at source
  have pe := (I.toInt?_eq _ _).1 hr
  have qe := (I.toInt?_eq _ _).1 hq
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by rw [pe,qe];simp)
  have safe : env "d"≠0 ∨ p=0 := cond.imp_right (fun h => by exact_mod_cast (pe.symm.trans h))
  simp [Defined,eval,weightedEnv,hr,hq] at source
  have facts := lp48LogTransfer_factor _ _ _ _ (env "f") p q rel safe source.1 source.2
  simpa [Defined,eval,weightedEnv,hr,hq,hs,im,and_assoc] using facts

end

end OSR.Toolkit
