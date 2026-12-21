module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_4.Stated
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem cast5n (I : Interp K) : I.toInt? (-5:K)=some (-5:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast4n (I : Interp K) : I.toInt? (-4:K)=some (-4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast3n (I : Interp K) : I.toInt? (-3:K)=some (-3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast2n (I : Interp K) : I.toInt? (-2:K)=some (-2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast1n (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast0p (I : Interp K) : I.toInt? (0:K)=some (0:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast1p (I : Interp K) : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast2p (I : Interp K) : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast3p (I : Interp K) : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast4p (I : Interp K) : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast5p (I : Interp K) : I.toInt? (5:K)=some (5:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast6p (I : Interp K) : I.toInt? (6:K)=some (6:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast7p (I : Interp K) : I.toInt? (7:K)=some (7:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

def Failure (I : Interp K) (r : CRule) : Prop := ∃ (env : String → K) (t:K),
    (∀ g∈r.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" t) r.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r.result

theorem r1122c3_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_2.rule3.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_2.rule3.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_2.rule3.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_2.rule3.result := by
  let env (s:String) : K := if s="p" then (-2:K) else if s="a" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_2.rule3,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_1_2_2.rule3,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_1_2_2.rule3,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_2.rule3,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]

theorem r1124c2_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_4.rule2.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_4.rule2.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_4.rule2.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_4.rule2.result := by
  let env (s:String) : K := if s="d" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule2,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [Rubi.S1_1_2_4.rule2,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,hz,hp,nz]
  · norm_num [Rubi.S1_1_2_4.rule2,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_4.rule2,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]

theorem r1124c3_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_4.rule3.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_4.rule3.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_4.rule3.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_4.rule3.result := by
  let env (s:String) : K := if s="d" ∨ s="m" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule3,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [Rubi.S1_1_2_4.rule3,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,hz,hp,nz]
  · norm_num [Rubi.S1_1_2_4.rule3,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_4.rule3,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]

theorem r1124c22_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_4.rule22.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_4.rule22.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_4.rule22.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_4.rule22.result := by
  let env (s:String) : K := if s="p" then (-2:K) else if s="a" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule22,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_1_2_4.rule22,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_1_2_4.rule22,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_4.rule22,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]

theorem r1127c10_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_7.rule10.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_7.rule10.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_7.rule10.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_7.rule10.result := by
  let env (s:String) : K := if s="a" ∨ s="p" then (-1:K) else if s="n" then (0:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_7.rule10,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    have H := (show ContinuousAt (fun w:K => -1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (-1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H] with z hz
    norm_num at hz
    norm_num [Rubi.S1_1_2_7.rule10,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,hz]
  · norm_num [Rubi.S1_1_2_7.rule10,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_7.rule10,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]

theorem r1129c6_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_9.rule6.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_9.rule6.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_9.rule6.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_9.rule6.result := by
  let env (s:String) : K := if s="b" then (-2:K) else if s="d" then (2:K) else if s="a" ∨ s="c" ∨ s="e" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_9.rule6,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_1_2_9.rule6,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_1_2_9.rule6,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_9.rule6,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]

theorem r1129c26_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_9.rule26.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_9.rule26.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_9.rule26.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_9.rule26.result := by
  let env (s:String) : K := if s="e" ∨ s="g" ∨ s="p" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_9.rule26,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_1_2_9.rule26,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_1_2_9.rule26,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_9.rule26,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]

theorem r1213c28_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_2_1_3.rule28.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_2_1_3.rule28.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_2_1_3.rule28.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_2_1_3.rule28.result := by
  let env (s:String) : K := if s="e" ∨ s="g" ∨ s="p" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_2_1_3.rule28,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_2_1_3.rule28,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_2_1_3.rule28,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_2_1_3.rule28,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]

end

end OSR.Toolkit
