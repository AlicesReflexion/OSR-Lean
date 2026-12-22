module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem polyBinomBinomSplit_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  intro env hc t hF
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule52, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule52, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule52, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule52, Defined, eval, hkq] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule52, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rule52, Defined, eval, hkm, hkn, hkp, hkq] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [rule52, Defined, recEnv]
  · simp only [rule52, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule52.integrals.map (·.1)) Φ "x" w)
        rule52.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w; simp [rule52, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule52, eval]
    ring

theorem rule52_real : rule52.Holds .real := polyBinomBinomSplit_holds Interp.real

theorem rule52_complex : rule52.Holds .complex := polyBinomBinomSplit_holds Interp.complex

end

end OSR.Rubi.S1_1_3_7
