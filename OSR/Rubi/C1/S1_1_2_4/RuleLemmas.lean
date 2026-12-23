module

public import OSR.Toolkit.BinomialProducts
public import OSR.Rubi.C1.S1_1_2_4.Stated

@[expose] public section
noncomputable section

/-! # Section 1.1.2.4: lemmas about its own rules

The subject: where the results of rules 2 and 3 are undefined.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem r1124c2_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_4.rule2.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_4.rule2.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_4.rule2.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_4.rule2.result := by
  let env (s:String) : K := if s="d" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule2,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [Rubi.S1_1_2_4.rule2,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,hz,hp,nz]
  · norm_num [Rubi.S1_1_2_4.rule2,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_4.rule2,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

theorem r1124c3_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_4.rule3.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_4.rule3.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_4.rule3.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_4.rule3.result := by
  let env (s:String) : K := if s="d" ∨ s="m" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule3,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [Rubi.S1_1_2_4.rule3,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,hz,hp,nz]
  · norm_num [Rubi.S1_1_2_4.rule3,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_4.rule3,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

end

end OSR.Toolkit
