module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_5.Proofs
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi1235Fields_twice (x : 𝕜) (n : ℤ) : x^(2*n) = (x^n)^2 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

theorem rubi1235Fields_thrice (x : 𝕜) (n : ℤ) : x^(3*n) = (x^n)^3 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1235r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule3_nondegenerate.conditions Rubi.S1_2_3_5.rule3_nondegenerate.body Rubi.S1_2_3_5.rule3_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule3_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule3_nondegenerate])
  simp [Rubi.S1_2_3_5.rule3_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule3_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule3_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (Rubi.S1_2_3_5.rule3_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule3_nondegenerate])
  simp [Rubi.S1_2_3_5.rule3_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule3_nondegenerate.conditions[2]!) (by simp [Rubi.S1_2_3_5.rule3_nondegenerate])
  simp [Rubi.S1_2_3_5.rule3_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule3_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule3_nondegenerate])
  simp [Rubi.S1_2_3_5.rule3_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "d"
  let B := 0
  let D := env "a"
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(0)*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule3_nondegenerate, Defined, eval, hn2, hn, hp, h2n, rubi1235Fields_twice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule3_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, rubi1235Fields_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (env "d" * (env "b"*y + 2*env "c"*y^2))*coef1 - y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule3_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, rubi1235Fields_twice]
    simp [A,B,D,T] at hp'
    convert hp' using 1
    funext w
    ring

theorem rubi1235r6Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule5_nondegenerate.conditions Rubi.S1_2_3_5.rule5_nondegenerate.body Rubi.S1_2_3_5.rule5_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule5_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule5_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[4]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[5]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule5_nondegenerate, Defined, eval, hn2, hn, hp, h2n, rubi1235Fields_twice, hn3, h3n, rubi1235Fields_thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule5_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, rubi1235Fields_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule5_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, rubi1235Fields_twice, hn3, h3n, rubi1235Fields_thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r7Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule6_nondegenerate.conditions Rubi.S1_2_3_5.rule6_nondegenerate.body Rubi.S1_2_3_5.rule6_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule6_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule6_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[4]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[5]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule6_nondegenerate, Defined, eval, hn2, hn, hp, h2n, rubi1235Fields_twice, hn3, h3n, rubi1235Fields_thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule6_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, rubi1235Fields_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule6_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, rubi1235Fields_twice, hn3, h3n, rubi1235Fields_thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r8Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule7_nondegenerate.conditions Rubi.S1_2_3_5.rule7_nondegenerate.body Rubi.S1_2_3_5.rule7_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule7_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule7_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[4]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[5]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule7_nondegenerate, Defined, eval, hn2, hn, hp, h2n, rubi1235Fields_twice, hn3, h3n, rubi1235Fields_thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule7_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, rubi1235Fields_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule7_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, rubi1235Fields_twice, hn3, h3n, rubi1235Fields_thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r9Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule8_nondegenerate.conditions Rubi.S1_2_3_5.rule8_nondegenerate.body Rubi.S1_2_3_5.rule8_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule8_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule8_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[4]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[5]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule8_nondegenerate, Defined, eval, hn2, hn, hp, h2n, rubi1235Fields_twice, hn3, h3n, rubi1235Fields_thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule8_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, rubi1235Fields_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule8_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, rubi1235Fields_twice, hn3, h3n, rubi1235Fields_thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r3Nondeg_real : Rubi.S1_2_3_5.rule3_nondegenerate.Holds .real := rubi1235r3Nondeg_holds .real

theorem rubi1235r3Nondeg_complex : Rubi.S1_2_3_5.rule3_nondegenerate.Holds .complex := rubi1235r3Nondeg_holds .complex

theorem rubi1235r6Nondeg_real : Rubi.S1_2_3_5.rule5_nondegenerate.Holds .real := rubi1235r6Nondeg_holds .real

theorem rubi1235r6Nondeg_complex : Rubi.S1_2_3_5.rule5_nondegenerate.Holds .complex := rubi1235r6Nondeg_holds .complex

theorem rubi1235r7Nondeg_real : Rubi.S1_2_3_5.rule6_nondegenerate.Holds .real := rubi1235r7Nondeg_holds .real

theorem rubi1235r7Nondeg_complex : Rubi.S1_2_3_5.rule6_nondegenerate.Holds .complex := rubi1235r7Nondeg_holds .complex

theorem rubi1235r8Nondeg_real : Rubi.S1_2_3_5.rule7_nondegenerate.Holds .real := rubi1235r8Nondeg_holds .real

theorem rubi1235r8Nondeg_complex : Rubi.S1_2_3_5.rule7_nondegenerate.Holds .complex := rubi1235r8Nondeg_holds .complex

theorem rubi1235r9Nondeg_real : Rubi.S1_2_3_5.rule8_nondegenerate.Holds .real := rubi1235r9Nondeg_holds .real

theorem rubi1235r9Nondeg_complex : Rubi.S1_2_3_5.rule8_nondegenerate.Holds .complex := rubi1235r9Nondeg_holds .complex

end

end OSR.Toolkit
