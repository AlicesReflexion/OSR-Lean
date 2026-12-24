module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_4.Stated
public import OSR.Rubi.C7.S7_1_4.Stated2
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: the factors `(d + e x)^p (f + g x)^q` with `e f + d g = 0` and `c² d² + e² = 0`, over ℂ

`e (d + e x) (f + g x) = -d² g (1 + c² x²)`. No real parameters meet the conditions with `e ≠ 0`. -/

namespace OSR.Rubi.S7_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule30.heads : List OSR.HeadSem := []

theorem rule30_linear (L : NearLaws I P) (R : ConjugatePowers I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "f" = f, env "g" = g, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "h" = h, env "m" = m at *
  obtain ⟨hq1, hq2, ⟨k, hk⟩, hd, ⟨he, hg⟩⟩ := hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hF
  have hw := L.lt_neg _ hg
  have h4 : f + g * x = -(g * e⁻¹) * (d - e * x) := by
    field_simp
    linear_combination hq1
  have h5 : d ^ 2 * (1 + c ^ 2 * x ^ 2) = (d + e * x) * (d - e * x) := by
    linear_combination x ^ 2 * hq2
  rw [h4] at h2 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q (.inr hw) h2
  have h9 := (L.shift (e := q) 1 (-k) h1 rfl (by push_cast; linear_combination -hk) rfl).1
  obtain ⟨h11, h12⟩ := R.mul d (e * x) q hd h9 h7
  rw [← h5] at h11 h12
  obtain ⟨h13, h14, h15⟩ := L.scale _ _ q (.inr hd) h11
  have hw0 := (L.root_of_pos _ hw).2
  have h16 := L.scale_mul _ _ q (.inr hw) hw0 h13
  have h17 := (L.scale _ _ q (.inr hw) h16).2.2
  have p1 := L.shift₂ (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * d ^ 2 by ring, h17, h8, p1.2]
  refine ⟨⟨⟨⟨h0, p1.1⟩, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arcsinh (c * x)) n = X1 at *
  generalize P.pow (h * x) m = X0 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d - e * x) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d ^ 2) q = X6 at *
  generalize P.pow (1 + c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination X0 * X5 * X3 * X1 * h12

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_linear (.complexWith E) (.complexWith E)⟩

theorem rule31_factor [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule31] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨kd, j, hj⟩, h1, h2, ⟨k, hk⟩, e0⟩ := hc
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have dU : P.powDefined (env "d" + env "e" * t) (env "p") := by tauto
  have dV : P.powDefined (env "f" + env "g" * t) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ dU
  have V0 := L.pow.ne_zero _ _ dV
  have d0 : env "d" ≠ 0 := fun h => U0 (by
    have e0 : env "e" = 0 := by simpa [h] using h2
    rw [h, e0]
    ring)
  obtain ⟨hr, Z0⟩ := ic.arcsinh_root _ hf
  rw [show 1 + (env "c" * t) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 by ring] at hr Z0
  have eUV : env "e" * ((env "d" + env "e" * t) * (env "f" + env "g" * t)) = -1 * env "d" ^ 2 * env "g" * (1 + env "c" ^ 2 * t ^ 2) := by
    linear_combination (env "d" + env "e" * t) * h1 + env "g" * t ^ 2 * h2
  have hZ : ∀ s, P.powDefined (1 + env "c" ^ 2 * t ^ 2) s := fun s => L.root_pow _ _ hr Z0
  have dUq : P.powDefined (env "d" + env "e" * t) (env "q") := by
    have h3 := L.pow.shift_defined _ _ (-k) dU
    rwa [show env "p" + ((-k : ℤ) : 𝕜) = env "q" by push_cast; linear_combination hk] at h3
  have eUp : P.pow (env "d" + env "e" * t) (env "p") = P.pow (env "d" + env "e" * t) (env "q") * (env "d" + env "e" * t) ^ k := by
    rw [← L.pow.pow_add_int _ _ _ U0]
    congr 1
    linear_combination hk
  have eUk : P.pow (env "d" + env "e" * t) (env "p" + -1 * env "q") = (env "d" + env "e" * t) ^ k := by rw [hk, L.pow.pow_int]
  have dUk : P.powDefined (env "d" + env "e" * t) (env "p" + -1 * env "q") := hk ▸ L.pow.int_defined _ _ U0
  have sU : SlopeAt (fun v => (env "d" + env "e" * v)) (env "e" * (env "d" + env "e" * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")) U0
  have sV : SlopeAt (fun v => (env "f" + env "g" * v)) (env "g" * (env "f" + env "g" * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")) V0
  have sZ : SlopeAt (fun v => (1 + env "c" ^ 2 * v ^ 2)) (2 * env "c" ^ 2 * t * (1 + env "c" ^ 2 * t ^ 2)⁻¹) t :=
    .of_deriv ((((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).const_add 1).congr_deriv (by
      push_cast
      ring)) Z0
  have key : (env "e" * (env "f" + env "g" * t) + env "g" * (env "d" + env "e" * t)) * (1 + env "c" ^ 2 * t ^ 2) - 2 * env "c" ^ 2 * t * ((env "d" + env "e" * t) * (env "f" + env "g" * t)) = 0 := by
    refine (mul_eq_zero.1 (?_ : env "d" * _ = 0)).resolve_left d0
    linear_combination (env "d" * (1 - env "c" ^ 2 * t ^ 2) + 2 * t * env "e") * h1 - 2 * t * env "f" * h2
  have slope : env "e" * (env "d" + env "e" * t)⁻¹ + env "g" * (env "f" + env "g" * t)⁻¹ + -(2 * env "c" ^ 2 * t * (1 + env "c" ^ 2 * t ^ 2)⁻¹) = 0 := by
    generalize (env "d" + env "e" * t) = u at *
    generalize (env "f" + env "g" * t) = v at *
    generalize (1 + env "c" ^ 2 * t ^ 2) = z at *
    field_simp
    linear_combination key
  have ed : (env "q" + -1 * I.ext.fn "k" [env "q"]) = env "q" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have K0 : (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) ≠ 0 := fun h => by
    have h3 : (env "d" + env "e" * t) * (env "f" + env "g" * t) = (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) * (1 + env "c" ^ 2 * t ^ 2) := by
      field_simp
      linear_combination eUV
    exact mul_ne_zero U0 V0 (by rw [h3, h, zero_mul])
  have eK : (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) ^ j * (1 + env "c" ^ 2 * t ^ 2) ^ j = (env "d" + env "e" * t) ^ j * (env "f" + env "g" * t) ^ j := by
    rw [← mul_zpow, ← mul_zpow]
    congr 1
    field_simp
    linear_combination -1 * eUV
  have dK : P.powDefined (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) (I.ext.fn "k" [env "q"]) := hj ▸ L.pow.int_defined _ _ K0
  have qK : P.pow (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) (I.ext.fn "k" [env "q"]) = (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) ^ j := by rw [hj, L.pow.pow_int]
  have d1 : P.powDefined (env "d" + env "e" * t) (env "q" + -1 * I.ext.fn "k" [env "q"]) := ed ▸ L.pow.shift_defined _ _ (-j) dUq
  have d2 : P.powDefined (env "f" + env "g" * t) (env "q" + -1 * I.ext.fn "k" [env "q"]) := ed ▸ L.pow.shift_defined _ _ (-j) dV
  have sh : ∀ z, z ≠ 0 → P.pow z (env "q") = P.pow z (env "q" + -1 * I.ext.fn "k" [env "q"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have d3 : P.powDefined (1 + env "c" ^ 2 * t ^ 2) (env "q" + -1 * I.ext.fn "k" [env "q"]) := hZ _
  have hφ := (((sU.pow L d1).mul (sV.pow L d2)).mul (sZ.pow L d3).inv).deriv_zero (by
    linear_combination (env "q" + -1 * I.ext.fn "k" [env "q"]) * slope)
  replace hφ := (hφ.const_mul (P.pow (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) (I.ext.fn "k" [env "q"]))).congr_deriv (mul_zero _)
  have y := L.alg.ne_zero _ _ d3
  have hZq := hZ (env "q")
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) (I.ext.fn "k" [env "q"]) * P.pow (env "d" + env "e" * v) (env "q" + -1 * I.ext.fn "k" [env "q"]) * P.pow (env "f" + env "g" * v) (env "q" + -1 * I.ext.fn "k" [env "q"]) * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "q" + -1 * I.ext.fn "k" [env "q"]))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    hφ.congr_of_eventuallyEq (.of_forall fun v => by ring), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hφ sU sV sZ
     have hk2 : (1 + env "c" ^ 2 * t ^ 2) ^ j ≠ 0 := zpow_ne_zero _ Z0
     beta_reduce
     rw [eUp, eUk, sh _ U0, sh _ V0, sh _ Z0, qK]
     generalize (-1 * env "d" ^ 2 * env "g" * (env "e")⁻¹) ^ j = k1 at *
     generalize (1 + env "c" ^ 2 * t ^ 2) ^ j = k2 at *
     generalize (env "d" + env "e" * t) ^ j = k3 at *
     generalize (env "f" + env "g" * t) ^ j = k4 at *
     generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "q" + -1 * I.ext.fn "k" [env "q"]) = y1 at *
     have k5 : k1 = k3 * k4 * k2⁻¹ := (eq_mul_inv_iff_mul_eq₀ hk2).2 eK
     rw [k5]
     field_simp
     try ring)

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_factor (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S7_1_4
