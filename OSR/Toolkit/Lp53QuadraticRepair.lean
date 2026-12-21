module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_2_1_2.Proofs1
public import OSR.Rule
public import OSR.Toolkit.Lp53RepeatedQuadratic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem withoutC (I : Interp K) :
    ¬ AntiderivHoldsUnder I "x" (lp53RepeatedQuadratic_quadratic.conditions ++ [Rubi.S1_2_1_2.nonresonance]) lp53RepeatedQuadratic_quadratic.body lp53RepeatedQuadratic_quadratic.result :=
  failsWith I _ (by norm_num [Rubi.S1_2_1_2.nonresonance, Cond.Holds, Defined, eval, lp53RepeatedQuadratic_sample])

def slope (p : K) (s : String) : K :=
  if s = "p" then p else if s = "e" ∨ s = "c" ∨ s = "m" then 1 else 0

theorem withoutResonance (I : Interp K) :
    ¬ AntiderivHoldsUnder I "x" (lp53RepeatedQuadratic_quadratic.conditions ++ [Rubi.S1_2_1_2.nonzeroC]) lp53RepeatedQuadratic_quadratic.body lp53RepeatedQuadratic_quadratic.result := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  apply not_antiderivHoldsUnder (slope (-1:K)) (1 : K)
  · norm_num [lp53RepeatedQuadratic_quadratic, Rubi.S1_2_1_2.nonzeroC, Cond.Holds, Defined, eval, slope, h0, h1, h2, hm]
  · have nz : ∀ᶠ v : K in 𝓝 1, v≠0 := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nz] with v hv
    norm_num [lp53RepeatedQuadratic_quadratic, Defined, eval, slope, h0, h1, h2, hm,hv]
  · norm_num [lp53RepeatedQuadratic_quadratic, Defined, eval, slope, h0, h1, h2, hm]

theorem lp53QuadraticRepair_active (I : Interp K) :
    ∃ env, (∀ g∈Rubi.S1_2_1_2.rule2_nondegenerate.conditions,g.Holds I env) ∧
      (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) Rubi.S1_2_1_2.rule2_nondegenerate.body) ∧
      eval I (Function.update env "x" 1) Rubi.S1_2_1_2.rule2_nondegenerate.body≠0 := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  refine ⟨slope 0, ?_, ?_, ?_⟩
  · norm_num [Rubi.S1_2_1_2.rule2_nondegenerate, lp53RepeatedQuadratic_quadratic, Rubi.S1_2_1_2.nonzeroC, Rubi.S1_2_1_2.nonresonance, Cond.Holds, Defined, eval, slope, h0, h1, h2, hm]
  · filter_upwards with v
    norm_num [Rubi.S1_2_1_2.rule2_nondegenerate, lp53RepeatedQuadratic_quadratic, Defined, eval, slope, h0, h1, h2, hm]
  · norm_num [Rubi.S1_2_1_2.rule2_nondegenerate, lp53RepeatedQuadratic_quadratic, eval, slope, h0, h1, h2]

end

end OSR.Toolkit
