module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Reductions for powers of hyperbolic sine and cosine, and corrected rules -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.BoundsHyperbolic

section

/-- Two integrations by parts. The sign is +1 for sinh and −1 for cosh.
Writing the input exponent as k+2 keeps the calculation valid at zeros of S. -/
theorem descendingDeriv (S C : ℝ → ℝ) (σ : ℝ)
    (dS : ∀ w, HasDerivAt S (C w) w) (dC : ∀ w, HasDerivAt C (S w) w)
    (hyp : ∀ w, C w ^ 2 = S w ^ 2 + σ)
    (a b t : ℝ) (m n : ℤ) (k : ℕ) (nz : t ≠ 0)
    (dm : (m:ℝ)+1 ≠ 0) (dmn : (m:ℝ)+(n:ℝ)+1 ≠ 0)
    (P Q : ℝ → ℝ)
    (dp : HasDerivAt P (t^(m+2*n) * S (a+b*t^n)^(k+2)) t)
    (dq : HasDerivAt Q (t^(m+2*n) * S (a+b*t^n)^k) t) :
    HasDerivAt (fun x : ℝ =>
      x^(m+1)*S (a+b*x^n)^(k+2)*((m:ℝ)+1)⁻¹ +
      ((-1*b*(n:ℝ)*((k:ℝ)+2))*x^(m+n+1)*C (a+b*x^n)*S (a+b*x^n)^(k+1))*
        (((m:ℝ)+1)*((m:ℝ)+(n:ℝ)+1))⁻¹ +
      (b^2*(n:ℝ)^2*((k:ℝ)+2)^2*(((m:ℝ)+1)*((m:ℝ)+(n:ℝ)+1))⁻¹)*P x +
      (σ*b^2*(n:ℝ)^2*((k:ℝ)+2)*((k:ℝ)+1)*(((m:ℝ)+1)*((m:ℝ)+(n:ℝ)+1))⁻¹)*Q x)
      (t^m * S (a+b*t^n)^(k+2)) t := by
  let w (x : ℝ) := a+b*x^n
  let u := S (w t)
  let v := C (w t)
  let slope := b*(n:ℝ)*t^(n-1)
  have dw : HasDerivAt w slope t := by
    convert (((hasDerivAt_zpow n t (Or.inl nz)).const_mul b).const_add a) using 1
    dsimp [w,slope]
    ring
  have ds := (dS (w t)).comp t dw
  have dc := (dC (w t)).comp t dw
  change HasDerivAt (fun x => S (w x)) (v*slope) t at ds
  change HasDerivAt (fun x => C (w x)) (u*slope) t at dc
  have dY : HasDerivAt (fun x => S (w x)^(k+2)) (((k:ℝ)+2)*u^(k+1)*v*slope) t := by
    apply (ds.pow (k+2)).congr_deriv
    simp only [u, Nat.cast_add, Nat.cast_ofNat, Nat.add_succ_sub_one]
    ring
  have dZ : HasDerivAt (fun x => C (w x)*S (w x)^(k+1))
      ((((k:ℝ)+2)*u^(k+2)+σ*((k:ℝ)+1)*u^k)*slope) t := by
    apply (dc.mul (ds.pow (k+1))).congr_deriv
    simp only [u,v,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,Pi.pow_apply]
    linear_combination (S (w t)^k * ((k:ℝ)+1)*slope) * hyp (w t)
  have dA := (hasDerivAt_zpow (m+1) t (Or.inl nz)).mul dY
  have dB := (hasDerivAt_zpow (m+n+1) t (Or.inl nz)).mul dZ
  let invD := (((m:ℝ)+1)*((m:ℝ)+(n:ℝ)+1))⁻¹
  have termA := dA.mul_const (((m:ℝ)+1)⁻¹)
  have termB := (dB.const_mul (-1*b*(n:ℝ)*((k:ℝ)+2))).mul_const invD
  have termP := dp.const_mul (b^2*(n:ℝ)^2*((k:ℝ)+2)^2*invD)
  have termQ := dq.const_mul (σ*b^2*(n:ℝ)^2*((k:ℝ)+2)*((k:ℝ)+1)*invD)
  have deriv := ((termA.add termB).add termP).add termQ
  convert deriv using 1
  · funext x
    simp only [w,invD,Pi.add_apply,Pi.mul_apply]
    ring
  · dsimp [w,u,v,slope,invD]
    push_cast
    simp only [add_sub_cancel_right, zpow_add₀ nz, zpow_one, zpow_sub₀ nz,
      show (2:ℤ)*n=n+n by ring]
    field_simp [dm,dmn,nz]
    ring

end

end OSR.BoundsHyperbolic

namespace OSR.HyperbolicRepair

section

theorem joinPower (x : ℝ) (i j : ℤ)
    (ok : x ≠ 0 ∨ (0 ≤ i ∧ 0 ≤ j)) : x ^ i * x ^ j = x ^ (i+j) := by
  rcases ok with hx | ⟨hi,hj⟩
  · exact (zpow_add₀ hx _ _).symm
  · lift i to ℕ using hi
    lift j to ℕ using hj
    norm_cast
    exact (pow_add _ _ _).symm

/-- Product rule for the one-residual recurrence, including x = 0. -/
theorem oneStep (S C : ℝ → ℝ) (dS : ∀ z, HasDerivAt S (C z) z)
    (a b t : ℝ) (m n p : ℤ) (hn : 0 < n) (hm : n ≤ m)
    (ok : S (a+b*t^n) ≠ 0 ∨ 0 ≤ p) :
    HasDerivAt (fun x : ℝ => x^(m-n+1) * S (a+b*x^n)^(p+1))
      (((m:ℝ)-(n:ℝ)+1) * (t^(m-n) * S (a+b*t^n)^(p+1)) +
       b*(n:ℝ)*((p:ℝ)+1) * (t^m * S (a+b*t^n)^p * C (a+b*t^n))) t := by
  let w (x : ℝ) := a+b*x^n
  have dw : HasDerivAt w (b*((n:ℝ)*t^(n-1))) t :=
    (((hasDerivAt_zpow n t (Or.inr (by omega))).const_mul b).const_add a)
  have ds := (dS (w t)).comp t dw
  have dz := (hasDerivAt_zpow (p+1) (S (w t)) (ok.imp_right (by omega))).comp t ds
  have deriv := (hasDerivAt_zpow (m-n+1) t (Or.inr (by omega))).mul dz
  have j : t^(m-n+1)*t^(n-1)=t^m := by
    rw [joinPower _ _ _ (Or.inr ⟨by omega,by omega⟩)]
    congr 1; omega
  apply deriv.congr_deriv
  simp only [Function.comp_apply,w,add_sub_cancel_right,Int.cast_add,Int.cast_sub,Int.cast_one]
  linear_combination (b*(n:ℝ)*((p:ℝ)+1)*S (a+b*t^n)^p*C (a+b*t^n))*j

/-- The two-residual recurrence uses the same product rule with the other
hyperbolic function. Its sign records cosh² − sinh² = 1. -/
theorem twoStep (S C : ℝ → ℝ) (σ : ℝ)
    (dS : ∀ z, HasDerivAt S (C z) z) (dC : ∀ z, HasDerivAt C (S z) z)
    (identity : ∀ z, C z ^ 2 = S z ^ 2 + σ)
    (a b t : ℝ) (m n q : ℤ) (hn : 0<n) (hm : 2*n≤m)
    (ok : S (a+b*t^n) ≠ 0 ∨ 2≤q) :
    HasDerivAt (fun x : ℝ => x^(m-n+1)*C (a+b*x^n)*S (a+b*x^n)^(q-1))
      (((m:ℝ)-(n:ℝ)+1)*(t^(m-n)*C (a+b*t^n)*S (a+b*t^n)^(q-1)) +
        b*(n:ℝ)*((q:ℝ)*(t^m*S (a+b*t^n)^q) +
          σ*((q:ℝ)-1)*(t^m*S (a+b*t^n)^(q-2)))) t := by
  let w (x : ℝ) := a+b*x^n
  let u := S (w t)
  let v := C (w t)
  have dw : HasDerivAt w (b*((n:ℝ)*t^(n-1))) t :=
    (((hasDerivAt_zpow n t (Or.inr (by omega))).const_mul b).const_add a)
  have ds := (dS (w t)).comp t dw
  have dc := (dC (w t)).comp t dw
  have dz := (hasDerivAt_zpow (q-1) u (ok.imp_right (by omega))).comp t ds
  have deriv := ((hasDerivAt_zpow (m-n+1) t (Or.inr (by omega))).mul dc).mul dz
  have j : t^(m-n+1)*t^(n-1)=t^m := by
    rw [joinPower _ _ _ (Or.inr ⟨by omega,by omega⟩)]
    congr 1; omega
  have j1 : u^(q-1) = u^(q-2)*u := by
    have h := joinPower u (q-2) 1 (ok.imp_right (by omega))
    simpa [show q-2+1=q-1 by omega] using h.symm
  have j2 : u^q = u^(q-2)*u^2 := by
    have h := joinPower u (q-2) 2 (ok.imp_right (by omega))
    simpa using h.symm
  have hv : v^2=u^2+σ := identity (w t)
  apply deriv.congr_deriv
  change _ = _ + b * (n:ℝ) * ((q:ℝ) * (t^m*u^q) + σ*((q:ℝ)-1)*(t^m*u^(q-2)))
  simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_sub,Int.cast_one,
    show q-1-1=q-2 by omega]
  change (((m:ℝ)-(n:ℝ)+1)*t^(m-n)*v + t^(m-n+1)*(u*(b*((n:ℝ)*t^(n-1))))) * u^(q-1) +
    t^(m-n+1)*v*((((q:ℝ)-1)*u^(q-2))*(v*(b*((n:ℝ)*t^(n-1))))) = _
  change _ = ((m:ℝ)-(n:ℝ)+1)*(t^(m-n)*v*u^(q-1)) + _
  rw [←j,j1,j2]
  linear_combination (t^(m-n+1)*t^(n-1)*b*(n:ℝ)*((q:ℝ)-1)*u^(q-2))*hv

/-- Eliminate a single residual derivative by integration by parts. -/
theorem eliminateOne {T P : ℝ → ℝ} {k d H F t : ℝ} (hd : d ≠ 0)
    (ht : HasDerivAt T (k*H+d*F) t) (hp : HasDerivAt P H t) :
    HasDerivAt (fun x => T x*d⁻¹ + (-k*d⁻¹)*P x) F t := by
  apply ((ht.mul_const d⁻¹).add (hp.const_mul (-k*d⁻¹))).congr_deriv
  field_simp
  ring

/-- Obtain derivatives of both elementary boundary terms with a shared middle term. -/
theorem boundaryTerms (S C : ℝ → ℝ) (σ : ℝ)
    (dS : ∀ z, HasDerivAt S (C z) z) (dC : ∀ z, HasDerivAt C (S z) z)
    (identity : ∀ z, C z ^ 2 = S z ^ 2 + σ)
    (a b t : ℝ) (m n q : ℤ) (hn : 0<n) (hm : 2*n≤m)
    (ok : S (a+b*t^n) ≠ 0 ∨ 2≤q) :
    let Sx := fun x : ℝ => S (a+b*x^n)
    let Cx := fun x : ℝ => C (a+b*x^n)
    let M := t^(m-n)*Cx t*Sx t^(q-1)
    HasDerivAt (fun x : ℝ => x^(m-2*n+1)*Sx x^q)
      (((m:ℝ)-2*(n:ℝ)+1)*(t^(m-2*n)*Sx t^q) + (b*(n:ℝ))*(q:ℝ)*M) t ∧
    HasDerivAt (fun x : ℝ => x^(m-n+1)*Cx x*Sx x^(q-1))
      (((m:ℝ)-(n:ℝ)+1)*M + (b*(n:ℝ))*((q:ℝ)*(t^m*Sx t^q) +
        σ*((q:ℝ)-1)*(t^m*Sx t^(q-2)))) t := by
  constructor
  · have h := oneStep S C dS a b t (m-n) n (q-1) hn (by omega) (ok.imp_right (by omega))
    simpa only [show m-n-n=m-2*n by omega, sub_add_cancel, Int.cast_sub,Int.cast_one,
      show (m:ℝ)-(n:ℝ)-(n:ℝ) = (m:ℝ)-2*(n:ℝ) by ring, mul_right_comm (t^(m-n))] using h
  · exact twoStep S C σ dS dC identity a b t m n q hn hm ok

theorem solveUpper {U V P Q : ℝ → ℝ} {t k l d q σ M E H F : ℝ}
    (hd : d≠0) (hq : q≠0) (hu : HasDerivAt U (l*E+d*q*M) t)
    (hv : HasDerivAt V (k*M+d*(q*F+σ*(q-1)*H)) t)
    (hp : HasDerivAt P H t) (hr : HasDerivAt Q E t) :
    HasDerivAt (fun x => ((-k*(d^2*q^2)⁻¹)*U x + V x*(d*q)⁻¹) +
      (-σ*(q-1)*q⁻¹)*P x + (k*l*(d^2*q^2)⁻¹)*Q x) F t := by
  apply ((((hu.const_mul _).add (hv.mul_const _)).add (hp.const_mul _)).add (hr.const_mul _)).congr_deriv
  field_simp
  ring

theorem solveLower {U V P Q : ℝ → ℝ} {t k l d q σ M E H F : ℝ}
    (hd : d≠0) (hq : q≠0) (hprev : q-1≠0) (hs : σ^2=1)
    (hu : HasDerivAt U (l*E+d*q*M) t)
    (hv : HasDerivAt V (k*M+d*(q*H+σ*(q-1)*F)) t)
    (hp : HasDerivAt P H t) (hr : HasDerivAt Q E t) :
    HasDerivAt (fun x => ((σ*(d*(q-1))⁻¹)*V x + (-σ*k*(d^2*(q-1)*q)⁻¹)*U x) +
      (-σ*q*(q-1)⁻¹)*P x + (σ*k*l*(d^2*(q-1)*q)⁻¹)*Q x) F t := by
  apply ((((hv.const_mul _).add (hu.const_mul _)).add (hp.const_mul _)).add (hr.const_mul _)).congr_deriv
  field_simp
  ring_nf
  rw [hs]
  ring

end

end OSR.HyperbolicRepair

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- Preserve the published recurrence and add its nonzero parameter guard. -/
def withNonzeroB (r : CRule) : CRule :=
  { r with conditions := .ne (.var "b") (.int 0) :: r.conditions }

theorem split_eq {K : Type} [Field K] (a b w : K) (n : ℤ) (hw : w ≠ 0) :
    a + b * w ^ n = w ^ n * (b + a * (w ^ n)⁻¹) := by
  have e : w ^ n * (w ^ n)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero n hw)
  linear_combination (-a) * e

theorem real_sinh_one_ne_zero : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'

def r349 : CRule where
  id := "integration.release4173_6_1_13_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d"))) (.int (0))]
  independent := ["a", "b", "c", "d", "e"]
  priority := 5997
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- RUBI 6.1.12 #25 -/
def rubi6112r25 : CRule where
  id := "integration.rubi_6_1_12_r25"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "n") (.int 0)]
  priority := 9719
  description := "RUBI 6.1.12 #25"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:25" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#25"

/-- RUBI 6.1.12 #26 -/
def rubi6112r26 : CRule where
  id := "integration.rubi_6_1_12_r26"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "n") (.int 0)]
  priority := 9720
  description := "RUBI 6.1.12 #26"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:26" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#26"

/-- RUBI 6.1.12 #35 -/
def rubi6112r35 : CRule where
  id := "integration.rubi_6_1_12_r35"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.var "p") (.int 1),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0)]
  priority := 9723
  description := "RUBI 6.1.12 #35"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:35" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#35"

/-- RUBI 6.1.12 #36 -/
def rubi6112r36 : CRule where
  id := "integration.rubi_6_1_12_r36"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.var "p") (.int 1),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0)]
  priority := 9724
  description := "RUBI 6.1.12 #36"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:36" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#36"

/-- RUBI 6.1.12 #37 -/
def rubi6112r37 : CRule where
  id := "integration.rubi_6_1_12_r37"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.var "p") (.int 1),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)]
  priority := 9725
  description := "RUBI 6.1.12 #37"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:37" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#37"

/-- RUBI 6.1.12 #38 -/
def rubi6112r38 : CRule where
  id := "integration.rubi_6_1_12_r38"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.var "p") (.int 1),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)]
  priority := 9726
  description := "RUBI 6.1.12 #38"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:38" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#38"

/-- RUBI 6.1.12 #43 -/
def rubi6112r43 : CRule where
  id := "integration.rubi_6_1_12_r43"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0)]
  priority := 9729
  description := "RUBI 6.1.12 #43"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:43" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#43"

/-- RUBI 6.1.12 #44 -/
def rubi6112r44 : CRule where
  id := "integration.rubi_6_1_12_r44"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0)]
  priority := 9730
  description := "RUBI 6.1.12 #44"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:44" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#44"

/-- RUBI 6.1.12 #67 -/
def rubi6112r67 : CRule where
  id := "integration.rubi_6_1_12_r67"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "p", "m", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1))]
  priority := 9733
  description := "RUBI 6.1.12 #67"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:67" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#67"

/-- RUBI 6.1.12 #68 -/
def rubi6112r68 : CRule where
  id := "integration.rubi_6_1_12_r68"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "p", "m", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1))]
  priority := 9734
  description := "RUBI 6.1.12 #68"
  provenance := Statements.Helpers.integrationRec122_migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:68" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#68"

end

end OSR.Toolkit
