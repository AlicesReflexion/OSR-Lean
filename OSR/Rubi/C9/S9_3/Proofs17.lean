module

public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `∫ u (a v^m w^n z^q)^p dx` for unknown functions

Over ℝ the powers of the bases become powers of their absolute values, which have a value for both signs. Over ℂ
the points where a new base is on the branch cut are left out. -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule40` over ℝ for both signs of the bases. -/
def rule40_both_signs : CRule := {rule40 with
  id := rule40.id ++ "_both_signs"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.pow (.app1 .abs (.fn "z" (.args [(.var "x")]))) (.app2 .mul (.var "q") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.var "p")))) (.pow (.app1 .abs (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.fn "z" (.args [(.var "x")]))) (.app2 .mul (.var "p") (.var "q")))))]}

noncomputable def rule40_both_signs.heads : List OSR.HeadSem := []

theorem rule40_both_signs_v2fractional_real : CRule.HoldsFX rule40_both_signs.heads rule40_both_signs .real :=
  ⟨by simp [Supported, rule40_both_signs.heads], fun E _ => by
    refine (Laws.realWith E).reduction_deriv (by decide) fun env hc t hF => ?_
    simp only [rule40_both_signs, rule40] at hc hF ⊢
    read_powers at hc hF ⊢
    skip
    obtain ⟨hp, k0, k, hk⟩ := hc
    have key := real_factor (E := E) (U := fun v => env "a" * (PowerExt.realWith E).pow ((Interp.real.withExt E).ext.fn "v" [v]) (env "m") * (PowerExt.realWith E).pow ((Interp.real.withExt E).ext.fn "w" [v]) (env "n") * (PowerExt.realWith E).pow ((Interp.real.withExt E).ext.fn "z" [v]) (env "q")) (V := fun v => (Interp.real.withExt E).ext.fn "v" [v]) (W := fun v => (Interp.real.withExt E).ext.fn "w" [v])
      (Z := fun v => (Interp.real.withExt E).ext.fn "z" [v]) (a := env "a") (m := env "m") (n := env "n") (q := env "q") (p := env "p")
      (t := t) (e := env "p" + -1 * (Interp.real.withExt E).ext.fn "k" [env "p"]) (k := k) (by rw [hk]) (hF.mono fun v ⟨_, ⟨⟨⟨d1, p1⟩, d2, p2⟩, d3, p3⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (Laws.realWith E), abs_one_real, mul_one, ← hk] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (absDefined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => powDefined_abs (E := E) h
      obtain ⟨u1, ⟨⟨⟨d1, p1⟩, d2, p2⟩, d3, p3⟩, hu⟩ := hF.self_of_nhds
      rw [mul_comm (env "p") (env "q")]
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ (abs_pow_real p3).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ (abs_pow_real p3).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (Interp.real.withExt E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, (abs_pow_real p2).1, (abs_pow_real p3).1, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2, (abs_pow_real p2).2, (abs_pow_real p3).2]⟩

/-- `rule40` over ℂ, off the branch cuts of the bases, which are differentiable and not constant. -/
def rule40_nonconstant : CRule := {rule40 with
  id := rule40.id ++ "_nonconstant"
  conditions := [.int (.fn "k" (.args [.var "p"])), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "z" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "z" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.fn "v" (.args [(.var "x")])), (.fn "w" (.args [(.var "x")])), (.fn "z" (.args [(.var "x")]))]}

noncomputable def rule40_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule40_nonconstant_v2fractional_complex :
    CRule.HoldsFX rule40_nonconstant.heads rule40_nonconstant .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule40_nonconstant])
    (by simp [Supported, rule40_nonconstant.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  have rd := readsDifferentiable_complex (by simp [rule40_nonconstant.heads]) hE
  have rn := readsNonconstant_complex (by simp [rule40_nonconstant.heads]) hE
  simp only [rule40_nonconstant, rule40] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨⟨k0, k, hk⟩, ⟨-, dfv⟩, ⟨-, dfw⟩, ⟨-, dfz⟩, ⟨-, ncv⟩, ⟨-, ncw⟩, ⟨-, ncz⟩⟩ := hc
  have ov := hF.mono fun v hv => hv.2.1.1.1.1
  have cv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v :=
    ov.eventually_nhds.mono fun v hv => (rd _).1 dfv v hv
  have ow := hF.mono fun v hv => hv.2.1.1.2.1
  have cw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v :=
    ow.eventually_nhds.mono fun v hv => (rd _).1 dfw v hv
  have oz := hF.mono fun v hv => hv.2.1.2.1
  have cz : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "z" [v]) v :=
    oz.eventually_nhds.mono fun v hv => (rd _).1 dfz v hv
  refine ⟨⟨⟨ov, Varies.of_nonconstant cv ((rn _).1 ncv t ov)⟩, ⟨ow, Varies.of_nonconstant cw ((rn _).1 ncw t ow)⟩, ⟨oz, Varies.of_nonconstant cz ((rn _).1 ncz t oz)⟩⟩, fun ⟨s1, s2, s3⟩ => ?_⟩
  obtain ⟨u1, hv, hu⟩ := hF.self_of_nhds
  have key := L.product_factor (U := fun v => env "a" * (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [v]) (env "m") * (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "w" [v]) (env "n") * (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "z" [v]) (env "q")) (V := fun v => (Interp.complex.withExt E).ext.fn "v" [v])
    (W := fun v => (Interp.complex.withExt E).ext.fn "w" [v]) (Z := fun v => (Interp.complex.withExt E).ext.fn "z" [v]) (a := env "a") (m := env "m") (n := env "n") (q := env "q")
    (p := env "p") (t := t) (e := env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
    (.of_forall fun v => by simp only [pow_one_zero L, mul_one]) hu (.of_deriv cv.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s1))
    (.of_deriv cw.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s2)) (.of_deriv cz.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s3))
    (fun _ => .inl s1) (fun _ => .inl s2) (fun _ => .inl s3)
  simp only [zero_mul, pow_one_zero L, mul_one, ← L.pow.pow_int, ← hk] at key
  obtain ⟨a0, k1, k2, k3, k4⟩ := key
  have ka : (PowerExt.complexWith E).powDefined (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "p"]) := hk ▸ L.pow.int_defined _ _ a0
  rw [mul_comm (env "p") (env "q")]
  refine ⟨?_, ?_, k3, by linear_combination (Interp.complex.withExt E).ext.fn "u" [t] * k4⟩
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact k2
      | tauto
      | exact .inl s1 | exact .inl s2 | exact .inl s3

/-- `rule41` over ℝ for both signs of the bases. -/
def rule41_both_signs : CRule := {rule41 with
  id := rule41.id ++ "_both_signs"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.var "p")))) (.pow (.app1 .abs (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.var "p")))))]}

noncomputable def rule41_both_signs.heads : List OSR.HeadSem := []

theorem rule41_both_signs_v2fractional_real : CRule.HoldsFX rule41_both_signs.heads rule41_both_signs .real :=
  ⟨by simp [Supported, rule41_both_signs.heads], fun E _ => by
    refine (Laws.realWith E).reduction_deriv (by decide) fun env hc t hF => ?_
    simp only [rule41_both_signs, rule41] at hc hF ⊢
    read_powers at hc hF ⊢
    skip
    obtain ⟨hp, k0, k, hk⟩ := hc
    have key := real_factor (E := E) (U := fun v => env "a" * (PowerExt.realWith E).pow ((Interp.real.withExt E).ext.fn "v" [v]) (env "m") * (PowerExt.realWith E).pow ((Interp.real.withExt E).ext.fn "w" [v]) (env "n")) (V := fun v => (Interp.real.withExt E).ext.fn "v" [v]) (W := fun v => (Interp.real.withExt E).ext.fn "w" [v])
      (Z := fun _ => 1) (a := env "a") (m := env "m") (n := env "n") (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (Interp.real.withExt E).ext.fn "k" [env "p"]) (k := k) (by rw [hk]) (hF.mono fun v ⟨_, ⟨⟨d1, p1⟩, d2, p2⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (Laws.realWith E), abs_one_real, mul_one, ← hk] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (absDefined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => powDefined_abs (E := E) h
      obtain ⟨u1, ⟨⟨d1, p1⟩, d2, p2⟩, hu⟩ := hF.self_of_nhds
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (Interp.real.withExt E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, (abs_pow_real p2).1, one_ne_zero, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2, (abs_pow_real p2).2]⟩

/-- `rule41` over ℂ, off the branch cuts of the bases, which are differentiable and not constant. -/
def rule41_nonconstant : CRule := {rule41 with
  id := rule41.id ++ "_nonconstant"
  conditions := [.int (.fn "k" (.args [.var "p"])), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.fn "v" (.args [(.var "x")])), (.fn "w" (.args [(.var "x")]))]}

noncomputable def rule41_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule41_nonconstant_v2fractional_complex :
    CRule.HoldsFX rule41_nonconstant.heads rule41_nonconstant .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule41_nonconstant])
    (by simp [Supported, rule41_nonconstant.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  have rd := readsDifferentiable_complex (by simp [rule41_nonconstant.heads]) hE
  have rn := readsNonconstant_complex (by simp [rule41_nonconstant.heads]) hE
  simp only [rule41_nonconstant, rule41] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨⟨k0, k, hk⟩, ⟨-, dfv⟩, ⟨-, dfw⟩, ⟨-, ncv⟩, ⟨-, ncw⟩⟩ := hc
  have ov := hF.mono fun v hv => hv.2.1.1.1
  have cv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v :=
    ov.eventually_nhds.mono fun v hv => (rd _).1 dfv v hv
  have ow := hF.mono fun v hv => hv.2.1.2.1
  have cw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v :=
    ow.eventually_nhds.mono fun v hv => (rd _).1 dfw v hv
  refine ⟨⟨⟨ov, Varies.of_nonconstant cv ((rn _).1 ncv t ov)⟩, ⟨ow, Varies.of_nonconstant cw ((rn _).1 ncw t ow)⟩⟩, fun ⟨s1, s2⟩ => ?_⟩
  obtain ⟨u1, hv, hu⟩ := hF.self_of_nhds
  have key := L.product_factor (U := fun v => env "a" * (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [v]) (env "m") * (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "w" [v]) (env "n")) (V := fun v => (Interp.complex.withExt E).ext.fn "v" [v])
    (W := fun v => (Interp.complex.withExt E).ext.fn "w" [v]) (Z := fun _ => 1) (a := env "a") (m := env "m") (n := env "n") (q := 0)
    (p := env "p") (t := t) (e := env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
    (.of_forall fun v => by simp only [pow_one_zero L, mul_one]) hu (.of_deriv cv.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s1))
    (.of_deriv cw.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s2)) (.const one_ne_zero t)
    (fun _ => .inl s1) (fun _ => .inl s2) (fun _ => .inl Complex.one_mem_slitPlane)
  simp only [zero_mul, pow_one_zero L, mul_one, ← L.pow.pow_int, ← hk] at key
  obtain ⟨a0, k1, k2, k3, k4⟩ := key
  have ka : (PowerExt.complexWith E).powDefined (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "p"]) := hk ▸ L.pow.int_defined _ _ a0
  refine ⟨?_, ?_, k3, by linear_combination (Interp.complex.withExt E).ext.fn "u" [t] * k4⟩
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact k2
      | tauto
      | exact .inl s1 | exact .inl s2

/-- `rule42` over ℝ for both signs of the bases. -/
def rule42_both_signs : CRule := {rule42 with
  id := rule42.id ++ "_both_signs"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.var "p")))))]}

noncomputable def rule42_both_signs.heads : List OSR.HeadSem := []

theorem rule42_both_signs_v2fractional_real : CRule.HoldsFX rule42_both_signs.heads rule42_both_signs .real :=
  ⟨by simp [Supported, rule42_both_signs.heads], fun E _ => by
    refine (Laws.realWith E).reduction_deriv (by decide) fun env hc t hF => ?_
    simp only [rule42_both_signs, rule42] at hc hF ⊢
    read_powers at hc hF ⊢
    skip
    obtain ⟨hp, k0, k, hk⟩ := hc
    have key := real_factor (E := E) (U := fun v => env "a" * (PowerExt.realWith E).pow ((Interp.real.withExt E).ext.fn "v" [v]) (env "m")) (V := fun v => (Interp.real.withExt E).ext.fn "v" [v]) (W := fun _ => 1)
      (Z := fun _ => 1) (a := env "a") (m := env "m") (n := 0) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (Interp.real.withExt E).ext.fn "k" [env "p"]) (k := k) (by rw [hk]) (hF.mono fun v ⟨_, ⟨d1, p1⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (Laws.realWith E), abs_one_real, mul_one, ← hk] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (absDefined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => powDefined_abs (E := E) h
      obtain ⟨u1, ⟨d1, p1⟩, hu⟩ := hF.self_of_nhds
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (Interp.real.withExt E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, one_ne_zero, one_ne_zero, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2]⟩

/-- `rule42` over ℂ, off the branch cuts of the bases, which are differentiable and not constant. -/
def rule42_nonconstant : CRule := {rule42 with
  id := rule42.id ++ "_nonconstant"
  conditions := [.int (.fn "k" (.args [.var "p"])), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.fn "v" (.args [(.var "x")]))]}

noncomputable def rule42_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule42_nonconstant_v2fractional_complex :
    CRule.HoldsFX rule42_nonconstant.heads rule42_nonconstant .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule42_nonconstant])
    (by simp [Supported, rule42_nonconstant.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  have rd := readsDifferentiable_complex (by simp [rule42_nonconstant.heads]) hE
  have rn := readsNonconstant_complex (by simp [rule42_nonconstant.heads]) hE
  simp only [rule42_nonconstant, rule42] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨⟨k0, k, hk⟩, ⟨-, dfv⟩, ⟨-, ncv⟩⟩ := hc
  have ov := hF.mono fun v hv => hv.2.1.1
  have cv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v :=
    ov.eventually_nhds.mono fun v hv => (rd _).1 dfv v hv
  refine ⟨⟨ov, Varies.of_nonconstant cv ((rn _).1 ncv t ov)⟩, fun s1 => ?_⟩
  obtain ⟨u1, hv, hu⟩ := hF.self_of_nhds
  have key := L.product_factor (U := fun v => env "a" * (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [v]) (env "m")) (V := fun v => (Interp.complex.withExt E).ext.fn "v" [v])
    (W := fun _ => 1) (Z := fun _ => 1) (a := env "a") (m := env "m") (n := 0) (q := 0)
    (p := env "p") (t := t) (e := env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
    (.of_forall fun v => by simp only [pow_one_zero L, mul_one]) hu (.of_deriv cv.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s1))
    (.const one_ne_zero t) (.const one_ne_zero t)
    (fun _ => .inl s1) (fun _ => .inl Complex.one_mem_slitPlane) (fun _ => .inl Complex.one_mem_slitPlane)
  simp only [zero_mul, pow_one_zero L, mul_one, ← L.pow.pow_int, ← hk] at key
  obtain ⟨a0, k1, k2, k3, k4⟩ := key
  have ka : (PowerExt.complexWith E).powDefined (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "p"]) := hk ▸ L.pow.int_defined _ _ a0
  refine ⟨?_, ?_, k3, by linear_combination (Interp.complex.withExt E).ext.fn "u" [t] * k4⟩
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact k2
      | tauto
      | exact .inl s1

end

end OSR.Rubi.S9_3
