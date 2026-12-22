module

public import OSR.Toolkit.LinearCombination
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.FractionalPower.TrinomialToolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule76_real : rule76.Holds .real := by
  apply S1.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rule76,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule76,Defined,eval,Interp.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rule76,Defined,eval,Interp.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule76,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rule76,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rule76])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule76])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq _ _).2 (by rw [val];push_cast;ring)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [rule76,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [rule76,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0] at sourceW
    normalise [rule76,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0]
    constructor
    · tauto
    · ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #76: the substitution `u = 1 / x`. -/
theorem r1234c76_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule76.conditions rule76.body
      rule76.result rule76.integrals
      rule76.substs := by
  intro env hcs t hF
  simp [rule76, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  have e4 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, e3, e4, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ (-(2 * N))) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.int_defined_nhds hi (-N)
  have i2 := K.int_defined_nhds hi (-(2 * N))
  have i3 := K.int_defined_nhds hi (M + 2)
  push_cast at i1 i2 i3
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i3, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem rule76_fractional_real : rule76.HoldsF .real :=
  r1234c76_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule76_fractional_complex : rule76.HoldsF .complex :=
  r1234c76_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule96_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule96.conditions rule96.body rule96.result rule96.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule96, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  exact ⟨⟨⟨H11, H12, H13⟩, ⟨H12, H15⟩, H16⟩, rfl⟩

theorem rule96_fractional_real : rule96.HoldsF .real := rule96_linear Laws.real

theorem rule96_fractional_complex : rule96.HoldsF .complex := rule96_linear Laws.complex

theorem rule97_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule97.conditions rule97.body rule97.result rule97.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule97, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H10, H11, H12⟩, H13, H14⟩, rfl⟩

theorem rule97_fractional_real : rule97.HoldsF .real := rule97_linear Laws.real

theorem rule97_fractional_complex : rule97.HoldsF .complex := rule97_linear Laws.complex

theorem rule100_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule100.conditions rule100.body rule100.result rule100.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule100, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a,
      env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift₂ (v := x) (e := m + -1 * n * (k1 : 𝕜)) (r := P.pow x m * P.pow x (-1
      * n) ^ k1) 1 k1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H14 ⊢
  have hn1 : P.pow x (-1 * n)
      * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.int_pow (v := d + e * P.pow x (-1 * n)) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n)
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d + e * P.pow x (-1 * n) = (P.pow x (-1 * n) * e + d) by ring, ])
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H10)
  have hn2 : e + d * (P.pow x (-1 * n))⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x (-1 * n))⁻¹ = ((P.pow x (-1 * n) * e + d)) / (P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := e + d * (P.pow x (-1 * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1
      * n) * e + d) ^ k1 * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) * e + d) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp3.1, hp1.1, hp5.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x (-1 * n) = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize P.pow (a + b * X2⁻¹ + c * (X2 ^ 2)⁻¹) p = X4 at *
  generalize (X2 * e + d) ^ k1 = X5 at *
  field_simp

theorem rule100_fractional_real : rule100.HoldsF .real := rule100_linear Laws.real

theorem rule100_fractional_complex : rule100.HoldsF .complex := rule100_linear Laws.complex

end

end OSR.Rubi.S1_2_3_4
