module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp52LogWeights
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp52LogBoundary_necessary (I : Interp K) (sh : Bool) (env : String → K) (t : K) (Φ : String → K → K)
    (out : Defined I (recEnv env ["I1","I2"] Φ "x" t) (Lp52LogWeights.result sh)) : Lp52LogWeights.guard.Holds I env := by
  obtain ⟨_,_,k,hk,_⟩ := out.2.1.1.2
  exact ⟨by simp [Defined,Lp52LogWeights.signed],k,by simpa [eval,recEnv,Lp52LogWeights.signed] using hk⟩

def lp52LogBoundary_sample (b : K) (s : String) : K :=
  if s="b" then b else if s="m" ∨ s="n" then 0 else 1

theorem dom (I : Interp K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool) (b : K) :
    ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update (lp52LogBoundary_sample b) "x" z) (_root_.OSR.Lp52LogWeights.body sh) := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  filter_upwards with z
  have hfn := fn sh
  cases sh <;> simp_all [Defined,eval,lp52LogBoundary_sample]

theorem lp52LogBoundary_active (I : Interp K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool)
    (nz : I.fn (if sh then .sinh else .cosh) 1 ≠ 0) :
    ∃ env, (∀ g∈(Lp52LogWeights.fixRule sh).conditions,g.Holds I env) ∧
       (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) (_root_.OSR.Lp52LogWeights.body sh)) ∧ eval I env (_root_.OSR.Lp52LogWeights.body sh) ≠ 0 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨lp52LogBoundary_sample 1,?_,dom I ok fn sh 1,?_⟩
  · simp [Lp52LogWeights.fixRule,Cond.Holds,lp52LogBoundary_sample,Defined,eval,Lp52LogWeights.signed,one]
  · cases sh <;> simpa [lp52LogBoundary_sample,eval,zero,one,ok.2] using nz

theorem fr (s : Bool) : Interp.real.fnDefined (if s then .sinh else .cosh) 1 := by cases s <;> trivial

theorem fc (s : Bool) : Interp.complex.fnDefined (if s then .sinh else .cosh) 1 := by cases s <;> trivial

abbrev ActiveAtOne (I : Interp K) (s : Bool) := ∃ env, (∀ g∈(Lp52LogWeights.fixRule s).conditions,g.Holds I env) ∧
  (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) (_root_.OSR.Lp52LogWeights.body s)) ∧ eval I env (_root_.OSR.Lp52LogWeights.body s)≠0

theorem active_real (s : Bool) : ActiveAtOne .real s := @lp52LogBoundary_active ℝ _ .real (by norm_num [Interp.real]) fr s (by
  cases s
  · exact (Real.cosh_pos 1).ne'
  · exact (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne')

theorem active_complex (s : Bool) : ActiveAtOne .complex s := @lp52LogBoundary_active ℂ _ .complex (by simp [Interp.complex]) fc s (by
  cases s
  · change Complex.cosh 1≠0
    simpa only [← Complex.ofReal_one,← Complex.ofReal_cosh, ne_eq, Complex.ofReal_eq_zero] using (Real.cosh_pos 1).ne'
  · change Complex.sinh 1 ≠ 0
    simpa only [← Complex.ofReal_one,← Complex.ofReal_sinh, ne_eq, Complex.ofReal_eq_zero] using
      (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne')

end

end OSR.Toolkit
