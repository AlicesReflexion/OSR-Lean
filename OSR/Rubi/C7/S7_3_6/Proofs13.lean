module

public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: `exp(n arctanh(w))` as powers of `1 + w` and `1 - w`

`exp(n arctanh(w)) = (1 + w)^(n/2)/(1 - w)^(n/2)` wherever `arctanh(w)` has a value (`conjugatePowers_arctanh`), for every `n`. -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule1, Toolkit.Statements.src, Toolkit.Statements.num, Toolkit.Statements.inv, Toolkit.Statements.lp39HyperRules_den, Toolkit.Statements.y, Toolkit.Statements.one, Toolkit.Statements.mone, Toolkit.Statements.two, Toolkit.Statements.oddHalf, Toolkit.Statements.plusHalf, Toolkit.Statements.n, Toolkit.Statements.a, Toolkit.Statements.x, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have hs := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -e1

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule2_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule2, Toolkit.Statements.src, Toolkit.Statements.num, Toolkit.Statements.inv, Toolkit.Statements.lp39HyperRules_den, Toolkit.Statements.y, Toolkit.Statements.one, Toolkit.Statements.mone, Toolkit.Statements.two, Toolkit.Statements.oddHalf, Toolkit.Statements.plusHalf, Toolkit.Statements.n, Toolkit.Statements.a, Toolkit.Statements.x, weight, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -P.pow (env "c" * t) (env "m") * e1

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule3_exponent_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule3_exponent.conditions rule3_exponent.body rule3_exponent.result rule3_exponent.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule3_exponent, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have hs := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

theorem rule3_exponent_v2fractional_real : CRule.HoldsFX rule3_exponent.heads rule3_exponent .real :=
  ⟨by simp [Supported, rule3_exponent.heads], fun E _ => rule3_exponent_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule3_exponent_v2fractional_complex : CRule.HoldsFX rule3_exponent.heads rule3_exponent .complex :=
  ⟨by simp [Supported, rule3_exponent.heads], fun E _ => rule3_exponent_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule4_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule16_exponent_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule16_exponent.conditions rule16_exponent.body rule16_exponent.result rule16_exponent.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule16_exponent, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.left_only L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + -1 * env "n" * 2⁻¹) (s := env "n")
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * e1

theorem rule16_exponent_v2fractional_real : CRule.HoldsFX rule16_exponent.heads rule16_exponent .real :=
  ⟨by simp [Supported, rule16_exponent.heads], fun E _ => rule16_exponent_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule16_exponent_v2fractional_complex : CRule.HoldsFX rule16_exponent.heads rule16_exponent .complex :=
  ⟨by simp [Supported, rule16_exponent.heads], fun E _ => rule16_exponent_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule17_exponent_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule17_exponent.conditions rule17_exponent.body rule17_exponent.result rule17_exponent.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule17_exponent, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.right_only L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "n")
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * e1

theorem rule17_exponent_v2fractional_real : CRule.HoldsFX rule17_exponent.heads rule17_exponent .real :=
  ⟨by simp [Supported, rule17_exponent.heads], fun E _ => rule17_exponent_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule17_exponent_v2fractional_complex : CRule.HoldsFX rule17_exponent.heads rule17_exponent .complex :=
  ⟨by simp [Supported, rule17_exponent.heads], fun E _ => rule17_exponent_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule18_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule18, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.both L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * e1

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule27_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule27, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.left_only L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + -1 * env "n" * 2⁻¹) (s := env "n")
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * P.pow t (env "m") * e1

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule28_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule28, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.right_only L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "n")
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * P.pow t (env "m") * e1

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule29_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule29, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.both L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * P.pow t (env "m") * e1

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule33_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule33, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.both L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * I.ext.fn "u" [t] * e1

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule41_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule41, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have hs := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + env "a" * env "c" + env "b" * env "c" * t = 1 + env "c" * (env "a" + env "b" * t) := by ring
  have eB : 1 + -1 * env "a" * env "c" + -1 * env "b" * env "c" * t = 1 + -(env "c" * (env "a" + env "b" * t)) := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eA, eB, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads], fun E _ => rule41_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads], fun E _ => rule41_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

end OSR.Rubi.S7_3_6
