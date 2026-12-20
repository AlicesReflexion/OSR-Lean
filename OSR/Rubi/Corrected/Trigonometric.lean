module

public import OSR.SymDeriv
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section4_1_0_2

@[expose] public section

/-!
# Corrected forms of Rubi's trigonometric rules

Corrected variants (V1-R-005g) of stated rules of Rubi 4.1.0.2: each keeps
the parent's pattern and legacy identifier and changes its replacement or conditions
as its docstring says; the parent stays stated.
-/

namespace OSR.Rubi.Corrected

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.SymDeriv OSR.Rubi.Section4_1_0_2


/-- `(a sec)^m (b tan)^n` with the factor `b^n` the record's reading of `(b tan)^n` needs. -/
def r16c : CRule := { rubi4102r16 with
  id := rubi4102r16.id ++ "_corrected"
  provenance := { rubi4102r16.provenance with method := .derived }
  result := .app2 .mul (.app2 .mul (.pow (.var "b") (.var "n"))
    (.app2 .mul (.var "a") (.pow (.var "f") (.int (-1))))) (.var "I1")
  conditions := rubi4102r16.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

set_option maxHeartbeats 1000000 in
theorem r16c_holds (I : Interp 𝕜) (C : Calc I)
    (hsecv : ∀ z, I.fn .sec z = 1 / I.cos z)
    (hsecd : ∀ z, I.fnDefined .sec z ↔ I.cos z ≠ 0)
    (hsecok : ∀ z, I.cos z ≠ 0 → C.fnOk .sec z)
    (htanv : ∀ z, I.tan z = I.sin z / I.cos z)
    (hpyth : ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivSubstHolds I "x" r16c.conditions r16c.body r16c.result r16c.integrals r16c.substs := by
  refine antiderivSubst_chain_open C _ (r16c.integrals.head!.2) (r16c.substs.head!.2)
    (.app2 .mul (.pow (.var "b") (.var "n")) (.app2 .mul (.var "a") (.pow (.var "f") (.int (-1)))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hk := hcs (.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))
    (.pow (.int 2) (.int (-1))))) (by simp [r16c, rubi4102r16])
  have ha := hcs (.ne (.var "a") (.int 0)) (by simp [r16c, rubi4102r16])
  have hf := hcs (.ne (.var "f") (.int 0)) (by simp [r16c, rubi4102r16])
  simp [Cond.Holds, Defined, eval] at hk ha hf
  have h0 := hF.self_of_nhds
  simp [r16c, rubi4102r16, Defined, eval, Function.update] at h0
  obtain ⟨k, hk⟩ := hk
  have hke : (env "n" + -1) * 2⁻¹ = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hsd, km, hkm, hpm⟩, htd, kn, hkn, hbn⟩ := h0
  have hc : I.cos (env "e" + env "f" * t) ≠ 0 := (hsecd _).1 hsd
  have hen : env "n" = (kn : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hem : env "m" = (km : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hknk : kn = 2 * k + 1 := by
    have : ((kn : 𝕜) + -1) * 2⁻¹ = (k : 𝕜) := hen ▸ hke
    have h2 : (kn : 𝕜) = 2 * k + 1 := by
      field_simp at this; linear_combination this
    exact_mod_cast h2
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hkm1 : I.toInt? (env "m" + -1) = some (km - 1) :=
    (I.toInt?_eq _ _).2 (by rw [hem]; push_cast; ring)
  simp [r16c, rubi4102r16, Defined, Ok, eval, d, Function.update, hsecv, htanv, hm1, hkm1, hk, hkn, hc, ha, hf]
  set z := env "e" + env "f" * t with hz
  have hid : -1 + (I.cos z ^ 2)⁻¹ = (I.sin z / I.cos z) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hc), add_mul, inv_mul_cancel₀ (pow_ne_zero 2 hc)]
    linear_combination -(hpyth z)
  have hkn0 : kn < 0 → I.sin z ≠ 0 := fun h hs => (hbn h).2 (by rw [htanv, hs, zero_div])
  rw [hid]
  refine ⟨fun h => (hbn h).1, hsecok _ hc, hsd, ⟨by decide, by decide, by decide, ?_⟩, ?_, ?_⟩
  · by_cases h : 0 ≤ k
    · exact Or.inr h
    · exact Or.inl (pow_ne_zero 2 (div_ne_zero (hkn0 (by omega)) hc))
  · intro h; exact pow_ne_zero 2 (div_ne_zero (hkn0 (by omega)) hc)
  · rw [hkm]
    simp only
    rw [hknk]
    by_cases hs : I.sin z = 0
    · have hk0 : (2 * k + 1) ≠ 0 := by omega
      simp [hs, zero_zpow _ hk0]
    · have hT : I.sin z / I.cos z ≠ 0 := div_ne_zero hs hc
      have hA : env "a" * (I.cos z)⁻¹ ≠ 0 := mul_ne_zero ha (inv_ne_zero hc)
      have e1 : (env "b" * (I.sin z / I.cos z)) ^ (2 * k + 1) =
          env "b" ^ (2 * k + 1) * (((I.sin z / I.cos z) ^ 2) ^ k * (I.sin z / I.cos z)) := by
        rw [mul_zpow, zpow_add_one₀ hT, ← zpow_natCast, ← zpow_mul]
        norm_num
      rw [e1, zpow_sub_one₀ hA]
      generalize (env "a" * (I.cos z)⁻¹) ^ km = X
      generalize ((I.sin z / I.cos z) ^ 2) ^ k = P
      generalize env "b" ^ (2 * k + 1) = B
      field_simp

end

theorem r16c_real : r16c.Holds .real :=
  r16c_holds Interp.real Calc.real (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h)
    (fun z => Real.tan_eq_sin_div_cos z) (fun z => Real.sin_sq_add_cos_sq z)

theorem r16c_complex : r16c.Holds .complex :=
  r16c_holds Interp.complex Calc.complex (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h)
    (fun z => Complex.tan_eq_sin_div_cos z) (fun z => Complex.sin_sq_add_cos_sq z)

end OSR.Rubi.Corrected
