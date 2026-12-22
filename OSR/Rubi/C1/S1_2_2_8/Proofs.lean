module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_2_8.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_8

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Product rule for the explicit term, with the polynomial residual supplied by each rule. -/
theorem derivativeRec {d e T K t p : ℝ} {Q Φ : ℝ → ℝ} {k : ℤ} {q' : ℝ}
    (dq : HasDerivAt Q q' t) (pq : 0 < Q t)
    (dl : d+e*t≠0) (nz : ((k:ℝ)+1)*T≠0)
    (identity : ((k:ℝ)+1)*T=e^3*(((k:ℝ)+1)*e*Q t+(d+e*t)*q'/2)+K*(d+e*t)*p)
    (res : HasDerivAt Φ ((d+e*t)^(k+1)*(√(Q t))⁻¹*p) t) :
    HasDerivAt (fun x => e^3*(d+e*x)^(k+1)*√(Q x)*(((k:ℝ)+1)*T)⁻¹ + K*(((k:ℝ)+1)*T)⁻¹*Φ x)
      ((d+e*t)^k*(√(Q t))⁻¹) t := by
  let L := d+e*t
  let S := √(Q t)
  let V := ((k:ℝ)+1)*T
  have sp : S≠0 := (Real.sqrt_pos.mpr pq).ne'
  have ss : S^2 = Q t := Real.sq_sqrt pq.le
  have nzl : L ≠ 0 := dl
  have zz : V ≠ 0 := nz
  have dp := (hasDerivAt_zpow (k+1) L (Or.inl nzl)).comp t (Toolkit.hasDerivAt_real_linear d e t)
  have ds := dq.sqrt pq.ne'
  have dh := (((dp.const_mul (e^3)).mul ds).mul_const V⁻¹).add (res.const_mul (K*V⁻¹))
  apply dh.congr_deriv
  simp only [Int.add_sub_cancel,Int.cast_add,Int.cast_one]
  change ((e^3*((↑k+1)*L^k*e)*S+e^3*L^(k+1)*(q'/(2*S)))*V⁻¹ +
    K*V⁻¹*(L^(k+1)*S⁻¹*p)) = L^k*S⁻¹
  rw [zpow_add_one₀ nzl]
  change V = e^3*(((k:ℝ)+1)*e*Q t+L*q'/2)+K*L*p at identity
  rw [← ss] at identity
  generalize he : L^k = H
  field_simp [sp,zz]
  linear_combination -2*H*identity

theorem rule3_source_real : rule3_source.Holds .real := by
  intro env guards t source
  have g0 := guards _ (show rule3_source.conditions[0]! ∈ rule3_source.conditions by simp [rule3_source])
  have g1 := guards _ (show rule3_source.conditions[1]! ∈ rule3_source.conditions by simp [rule3_source])
  have g2 := guards _ (show rule3_source.conditions[2]! ∈ rule3_source.conditions by simp [rule3_source])
  normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv] at g0 g1 g2
  obtain ⟨k, hk⟩ := g1
  have eqk := (intValue?_eq _ _).1 hk
  have hk1 : intValue? (env "q"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [eqk]; push_cast; ring)
  have klt : k < -1 := by rw [eqk] at g2; exact_mod_cast g2
  have nzq : env "q"+1≠0 := by linarith
  have kt : k<0 := by omega
  have kt1 : k+1<0 := by omega
  normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at source
  constructor
  · intro i hi
    simp [rule3_source] at hi
    subst i
    change ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) (rule3_source.integrals[0]!).2
    normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
    tauto
  · intro Φ slopes
    have slope := slopes ("osrIntegral1",rule3_source.integrals[0]!.2) (by simp [rule3_source])
    normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at slope
    constructor
    · normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      tauto
    · normalise [rule3_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      let Q (x:ℝ) := env "a"+env "b"*x^2+env "c"*x^4
      let T := env "c"*env "d"^4+env "b"*env "d"^2*env "e"^2+env "a"*env "e"^4
      have pos : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
      have dq := (((hasDerivAt_id' t).pow 2).const_mul (env "b")).const_add (env "a") |>.add (((hasDerivAt_id' t).pow 4).const_mul (env "c"))
      have der := derivativeRec (Q:=Q) (d:=env "d") (e:=env "e") (T:=T) (K:=1) (k:=k)
        dq pos source.1.self_of_nhds (mul_ne_zero (eqk ▸ nzq) g0)
        (by dsimp only [T,Q,id]; rw [eqk]; ring) slope
      simpa only [Q,T,mul_inv_rev,one_mul,←eqk] using der

theorem rule4_source_real : rule4_source.Holds .real := by
  intro env guards t source
  have g0 := guards _ (show rule4_source.conditions[0]! ∈ rule4_source.conditions by simp [rule4_source])
  have g1 := guards _ (show rule4_source.conditions[1]! ∈ rule4_source.conditions by simp [rule4_source])
  have g2 := guards _ (show rule4_source.conditions[2]! ∈ rule4_source.conditions by simp [rule4_source])
  normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv] at g0 g1 g2
  obtain ⟨k, hk⟩ := g1
  have eqk := (intValue?_eq _ _).1 hk
  have hk1 : intValue? (env "q"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [eqk]; push_cast; ring)
  have klt : k < -1 := by rw [eqk] at g2; exact_mod_cast g2
  have nzq : env "q"+1≠0 := by linarith
  have kt : k<0 := by omega
  have kt1 : k+1<0 := by omega
  normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at source
  constructor
  · intro i hi
    simp [rule4_source] at hi
    subst i
    change ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) (rule4_source.integrals[0]!).2
    normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
    tauto
  · intro Φ slopes
    have slope := slopes ("osrIntegral1",rule4_source.integrals[0]!.2) (by simp [rule4_source])
    normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1] at slope
    constructor
    · normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      tauto
    · normalise [rule4_source,Cond.Holds, Defined, eval, Interp.real,recEnv,hk,hk1,kt,kt1]
      let Q (x:ℝ) := env "a"+env "c"*x^4
      let T := env "c"*env "d"^4+env "a"*env "e"^4
      have pos : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
      have dq := (((hasDerivAt_id' t).pow 4).const_mul (env "c")).const_add (env "a")
      have der := derivativeRec (Q:=Q) (d:=env "d") (e:=env "e") (T:=T) (K:=env "c") (k:=k)
        dq pos source.1.self_of_nhds (mul_ne_zero (eqk ▸ nzq) g0)
        (by dsimp only [T,Q,id]; rw [eqk]; ring) slope
      simpa only [Q,T,mul_inv_rev,one_mul,←eqk] using der

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi.S1_2_2_8
