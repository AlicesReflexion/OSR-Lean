module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp37TrigChart
public import OSR.Toolkit.LocalSimp.Lp40ElementaryProofs
public import OSR.Toolkit.LocalSimp.Lp41ElementaryAlgebra
public import OSR.Toolkit.LocalSimp.Lp42ElementaryProofs
public import OSR.Toolkit.LocalSimp.Lp47ElementaryPowers
public import OSR.Toolkit.Lp40ElementaryProofs
public import OSR.Toolkit.Lp42ElementarySupport
public import OSR.Toolkit.Lp60Cx20
public import OSR.Toolkit.Lp60Cx22
public import OSR.Toolkit.Lp60Cx24
public import OSR.Toolkit.Lp60Cx25
public import OSR.Toolkit.Lp60Cx5
public import OSR.Toolkit.Lp62Cx15
public import OSR.Toolkit.Lp62Cx20
public import OSR.Toolkit.Lp62Cx21
public import OSR.Toolkit.Lp62Cx22
public import OSR.Toolkit.Lp62Cx23
public import OSR.Toolkit.Lp62Cx24
public import OSR.Toolkit.Lp62Cx5
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section2_7StatedCounterexamplesMore

@[expose] public section
noncomputable section

/-! # Rubi section 4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4

section
attribute [local simp] _root_.OSR.Toolkit.lp37TrigChart_readTwo _root_.OSR.Toolkit.lp37TrigChart_readNegOne
open OSR OSR.Calculus Filter Topology

/-- A continuous coefficient of fixed nonzero magnitude has locally constant sign. -/
theorem locallyConstantOfSquare {q : ℝ → ℝ} {t v : ℝ} (cont : ContinuousAt q t) (nz : q t ≠ 0)
    (sq : ∀ᶠ w in 𝓝 t, q w ^ 2 = v) : ∀ᶠ w in 𝓝 t, q w = q t := by
  have hn : ∀ᶠ w in 𝓝 t, q w + q t ≠ 0 :=
    (cont.add continuousAt_const).eventually_ne (by dsimp; intro heq; apply nz; linarith)
  have st := sq.self_of_nhds
  filter_upwards [sq, hn] with w hw hp
  have h : (q w - q t) * (q w + q t) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp)

end

section
attribute [local simp] _root_.OSR.Toolkit.lp40ElementaryProofs_iZeroreal _root_.OSR.Toolkit.lp40ElementaryProofs_iZerocomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iTworeal _root_.OSR.Toolkit.lp40ElementaryProofs_iTwocomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iOnereal _root_.OSR.Toolkit.lp40ElementaryProofs_iOnecomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iNegreal _root_.OSR.Toolkit.lp40ElementaryProofs_iNegcomplex
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Replacing a single residual integrand requires its domain and value at every
    admissible input. The consumer may choose any primitive for the residual. -/
theorem lp40ElementaryProofs_replace_one {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (F H : Expr) (cs : List Cond)
    (step : ∀ env : String → K, Defined I env F → Defined I env H ∧ eval I env H = eval I env F) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    exact (step _ hv).1
  · intro Φ hΦ
    have d := hΦ ("I1", H) (by simp)
    rw [(step _ source.self_of_nhds).2] at d
    exact ⟨Eventually.of_forall fun _ => trivial, by simpa [eval, recEnv] using d⟩

def lp40ElementaryProofs_coeff1 : Expr → Expr
  | .app2 .add a _ => Toolkit.lp40ElementaryProofs_leftFactor a
  | _ => .int 0

def lp40ElementaryProofs_coeff2 : Expr → Expr
  | .app2 .add _ b => Toolkit.lp40ElementaryProofs_leftFactor b
  | _ => .int 0

theorem lp40ElementaryProofs_pair {K : Type} [NontriviallyNormedField K] {I : Interp K}
    {cs : List Cond} (F H₁ H₂ K₁ K₂ : Expr)
    (hc1 : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₁.varList)
    (hc2 : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₂.varList)
    (h : ∀ env : String → K, (∀ g ∈ cs, g.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F =
        eval I env K₁ * eval I (Function.update env "x" t) H₁ +
        eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "I1")) (.app2 .mul K₂ (.var "I2")))
      [("I1",H₁),("I2",H₂)] := by
  apply SymDeriv.antiderivRec_lin2_def F H₁ H₂ K₁ K₂ hc1 hc2
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source.self_of_nhds
  exact ⟨k1,k2,source.mono fun w hw => (h env guards w hw).2.2.1,
    source.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.lp41ElementaryAlgebra_iZeroreal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iZerocomplex _root_.OSR.Toolkit.lp41ElementaryAlgebra_iTworeal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iTwocomplex _root_.OSR.Toolkit.lp41ElementaryAlgebra_iOnereal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iOnecomplex _root_.OSR.Toolkit.lp41ElementaryAlgebra_iNegreal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iNegcomplex _root_.OSR.Toolkit.lp41ElementaryAlgebra_iNegThreereal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iNegThreecomplex
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp41ElementaryAlgebra_replace_one {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (F H : Expr) (cs : List Cond)
    (step : ∀ env : String → K, (∀ g ∈ cs, g.Holds I env) → ∀ t, Defined I (Function.update env "x" t) F → Defined I (Function.update env "x" t) H ∧ eval I (Function.update env "x" t) H = eval I (Function.update env "x" t) F) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    exact (step _ guards v hv).1
  · intro Φ hΦ
    have d := hΦ ("I1", H) (by simp)
    rw [(step _ guards t source.self_of_nhds).2] at d
    exact ⟨Eventually.of_forall fun _ => trivial, by simpa [eval, recEnv] using d⟩

theorem scaled_div {K : Type} [Field K] (w y z s : K) (n : ℤ)
    (hs : s ≠ 0) (hy : y = z*s) :
    w*y^n*(s^n)⁻¹ = w*z^n := by
  rw [hy, mul_zpow]
  field_simp [zpow_ne_zero n hs]

theorem numerator_iff {K : Type} [Field K] {y z s : K} (hs : s ≠ 0)
    (hy : y = z*s) {n : ℤ} (hz : n < 0 → z ≠ 0) : n < 0 → y ≠ 0 := by
  intro hn
  rw [hy]
  exact mul_ne_zero (hz hn) hs

end

section
attribute [local simp] _root_.OSR.Toolkit.lp42ElementaryProofs_intZ _root_.OSR.Toolkit.lp42ElementaryProofs_intTh _root_.OSR.Toolkit.lp42ElementaryProofs_intT _root_.OSR.Toolkit.lp42ElementaryProofs_intS _root_.OSR.Toolkit.lp42ElementaryProofs_intO _root_.OSR.Toolkit.lp42ElementaryProofs_intM6 _root_.OSR.Toolkit.lp42ElementaryProofs_intM4 _root_.OSR.Toolkit.lp42ElementaryProofs_intM3 _root_.OSR.Toolkit.lp42ElementaryProofs_intM2 _root_.OSR.Toolkit.lp42ElementaryProofs_intM1 _root_.OSR.Toolkit.lp42ElementaryProofs_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem bump (w : ℝ) (j : ℤ) (k : ℕ) (defined : j < 0 → w ≠ 0) :
    w^(j+(k:ℤ)) = w^j*w^k := by
  by_cases h : w = 0
  · have hj : 0 ≤ j := by by_contra! hneg; exact defined hneg h
    lift j to ℕ using hj with j
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast,pow_add]
  · rw [zpow_add₀ h, zpow_natCast]

end

section
open OSR OSR.Calculus Filter Topology

def lp42ElementarySupport_coeff1 : Expr → Expr
  | .app2 .add a _ => Toolkit.lp42ElementarySupport_leftFactor a
  | _ => .int 0

def lp42ElementarySupport_coeff2 : Expr → Expr
  | .app2 .add _ b => Toolkit.lp42ElementarySupport_leftFactor b
  | _ => .int 0

theorem lp42ElementarySupport_pair {K : Type} [NontriviallyNormedField K] {I : Interp K}
    {cs : List Cond} (F H₁ H₂ K₁ K₂ : Expr)
    (hc1 : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₁.varList)
    (hc2 : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₂.varList)
    (h : ∀ env : String → K, (∀ g ∈ cs, g.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F =
        eval I env K₁ * eval I (Function.update env "x" t) H₁ +
        eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "I1")) (.app2 .mul K₂ (.var "I2")))
      [("I1",H₁),("I2",H₂)] := by
  apply SymDeriv.antiderivRec_lin2_def F H₁ H₂ K₁ K₂ hc1 hc2
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source.self_of_nhds
  exact ⟨k1,k2,source.mono fun w hw => (h env guards w hw).2.2.1,
    source.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩

def secondInner : Expr → Expr
  | .app2 .add _ (.app2 .mul _ (.app2 .mul k _)) => k
  | _ => .int 0

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryPowers_intZ _root_.OSR.Toolkit.lp47ElementaryPowers_intTh _root_.OSR.Toolkit.lp47ElementaryPowers_intT _root_.OSR.Toolkit.lp47ElementaryPowers_intS _root_.OSR.Toolkit.lp47ElementaryPowers_intO _root_.OSR.Toolkit.lp47ElementaryPowers_intM6 _root_.OSR.Toolkit.lp47ElementaryPowers_intM4 _root_.OSR.Toolkit.lp47ElementaryPowers_intM3 _root_.OSR.Toolkit.lp47ElementaryPowers_intM2 _root_.OSR.Toolkit.lp47ElementaryPowers_intM1 _root_.OSR.Toolkit.lp47ElementaryPowers_intF _root_.OSR.Toolkit.lp47ElementaryPowers_cintZ _root_.OSR.Toolkit.lp47ElementaryPowers_cintTh _root_.OSR.Toolkit.lp47ElementaryPowers_cintT _root_.OSR.Toolkit.lp47ElementaryPowers_cintS _root_.OSR.Toolkit.lp47ElementaryPowers_cintO _root_.OSR.Toolkit.lp47ElementaryPowers_cintM6 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM4 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM3 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM2 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM1 _root_.OSR.Toolkit.lp47ElementaryPowers_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem distribute {K : Type} [Field K] (g u z w : K) (m n p : ℤ)
    (hu : u ≠ 0) (hn : n<0 → g≠0) (hpn : p<n → g≠0) :
    g^n*((g*u)^(p+(-n))*w^m*(z*u)^n) = (g*u)^p*w^m*z^n := by
  have split : g^(p+(-n))*g^n=g^p := by
    by_cases h:g=0
    · have h1 : 0 ≤ n := by by_contra! h'; exact hn h' h
      have h2 : 0 ≤ p-n := by by_contra! h'; exact hpn (by omega) h
      lift n to ℕ using h1 with k
      obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le h2
      have had : p+(-(k:ℤ))=(j:ℤ) := by omega
      have pp : p=↑(j+k:ℕ) := by omega
      rw [had,pp,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
    · rw [← zpow_add₀ h];congr 1;omega
  have usplit : u^(p+(-n))*u^n = u^p := by rw [← zpow_add₀ hu]; congr 1; omega
  simp only [mul_zpow]
  linear_combination w^m*z^n*u^(p+(-n))*u^n*split + w^m*z^n*g^p*usplit

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx20_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp60Cx20_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp60Cx20_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp60Cx20_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp60Cx20_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp60Cx20_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp60Cx20_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp60Cx20_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp60Cx20_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp60Cx20_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp60Cx20_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp60Cx20_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp60Cx20_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp60Cx20_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp60Cx20_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp60Cx20_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp60Cx20_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp60Cx20_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp60Cx20_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp60Cx20_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp60Cx20_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp60Cx20_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp60Cx20_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp60Cx20_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp60Cx20_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp60Cx20_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx20_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx20_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp60Cx20_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx22_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp60Cx22_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp60Cx22_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp60Cx22_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp60Cx22_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp60Cx22_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp60Cx22_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp60Cx22_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp60Cx22_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp60Cx22_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp60Cx22_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp60Cx22_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp60Cx22_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp60Cx22_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp60Cx22_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp60Cx22_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp60Cx22_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp60Cx22_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp60Cx22_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp60Cx22_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp60Cx22_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp60Cx22_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp60Cx22_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp60Cx22_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp60Cx22_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp60Cx22_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx22_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx22_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp60Cx22_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx24_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp60Cx24_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp60Cx24_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp60Cx24_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp60Cx24_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp60Cx24_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp60Cx24_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp60Cx24_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp60Cx24_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp60Cx24_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp60Cx24_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp60Cx24_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp60Cx24_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp60Cx24_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp60Cx24_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp60Cx24_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp60Cx24_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp60Cx24_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp60Cx24_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp60Cx24_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp60Cx24_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp60Cx24_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp60Cx24_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp60Cx24_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp60Cx24_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp60Cx24_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx24_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx24_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp60Cx24_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx25_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp60Cx25_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp60Cx25_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp60Cx25_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp60Cx25_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp60Cx25_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp60Cx25_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp60Cx25_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp60Cx25_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp60Cx25_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp60Cx25_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp60Cx25_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp60Cx25_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp60Cx25_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp60Cx25_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp60Cx25_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp60Cx25_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp60Cx25_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp60Cx25_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp60Cx25_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp60Cx25_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp60Cx25_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp60Cx25_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp60Cx25_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp60Cx25_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp60Cx25_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx25_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx25_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp60Cx25_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx5_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp60Cx5_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp60Cx5_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx5_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp60Cx5_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx5_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx8_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp60Cx8_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp60Cx8_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp60Cx8_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp60Cx8_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp60Cx8_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp60Cx8_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp60Cx8_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp60Cx8_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp60Cx8_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp60Cx8_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp60Cx8_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp60Cx8_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp60Cx8_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp60Cx8_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp60Cx8_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp60Cx8_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp60Cx8_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp60Cx8_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp60Cx8_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp60Cx8_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp60Cx8_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp60Cx8_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp60Cx8_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx15_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx15_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx15_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx15_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx15_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx15_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx15_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx15_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx15_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx15_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx15_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx15_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx15_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx15_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx15_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx15_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx15_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx15_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx15_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx15_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx15_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx15_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx15_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx15_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx15_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx15_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx15_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx15_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx15_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx20_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx20_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx20_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx20_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx20_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx20_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx20_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx20_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx20_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx20_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx20_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx20_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx20_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx20_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx20_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx20_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx20_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx20_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx20_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx20_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx20_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx20_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx20_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx20_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx20_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx20_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx20_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx20_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx20_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx21_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx21_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx21_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx21_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx21_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx21_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx21_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx21_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx21_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx21_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx21_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx21_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx21_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx21_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx21_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx21_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx21_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx21_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx21_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx21_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx21_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx21_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx21_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx21_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx21_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx21_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx21_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx21_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx21_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx22_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx22_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx22_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx22_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx22_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx22_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx22_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx22_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx22_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx22_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx22_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx22_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx22_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx22_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx22_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx22_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx22_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx22_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx22_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx22_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx22_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx22_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx22_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx22_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx22_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx22_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx22_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx22_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx22_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx23_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx23_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx23_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx23_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx23_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx23_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx23_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx23_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx23_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx23_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx23_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx23_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx23_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx23_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx23_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx23_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx23_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx23_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx23_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx23_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx23_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx23_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx23_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx23_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx23_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx23_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx23_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx23_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx23_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx24_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx24_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx24_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx24_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx24_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx24_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx24_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx24_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx24_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx24_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx24_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx24_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx24_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx24_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx24_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx24_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx24_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx24_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx24_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx24_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx24_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx24_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx24_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx24_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx24_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx24_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx24_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx24_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx24_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx28_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx28_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx28_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx28_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx28_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx28_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx28_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx28_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx28_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx28_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx28_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx28_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx28_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx28_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx28_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx28_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx28_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx28_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx28_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx28_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx28_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx28_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx28_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx28_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx5_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp62Cx5_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp62Cx5_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp62Cx5_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp62Cx5_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx5_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp62Cx8_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp62Cx8_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp62Cx8_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp62Cx8_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp62Cx8_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp62Cx8_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp62Cx8_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp62Cx8_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp62Cx8_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp62Cx8_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp62Cx8_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp62Cx8_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp62Cx8_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp62Cx8_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp62Cx8_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp62Cx8_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp62Cx8_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp62Cx8_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp62Cx8_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp62Cx8_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp62Cx8_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp62Cx8_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp62Cx8_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp62Cx8_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus Filter Topology

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem badSubst (r : CRule) (shape : r.shape = .antiderivSubst) (env : String → ℝ) (t : ℝ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds Interp.real env)
    (source : ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined Interp.real (substEnv Interp.real env (r.integrals.map Prod.fst) r.substs Φ r.x t) r.result) :
    ¬ r.Holds .real := by
  simp only [CRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval Interp.real (Function.update env r.x (substAt Interp.real env r.substs r.x h t)))).getD 0
  let Φ (h : String) (w : ℝ) := w * slope h
  apply not_antiderivSubstHolds_result env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval Interp.real (Function.update env r.x (substAt Interp.real env r.substs r.x i.1 t)) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' (substAt Interp.real env r.substs r.x i.1 t)).mul_const (slope i.1)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem ivm5 : intValue? (-5 : α) = some (-5) := by simpa using intValue?_intCast (α := α) (-5)

theorem ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem ivm7 : intValue? (-7 : α) = some (-7) := by simpa using intValue?_intCast (α := α) (-7)

theorem ivm8 : intValue? (-8 : α) = some (-8) := by simpa using intValue?_intCast (α := α) (-8)

theorem ivm9 : intValue? (-9 : α) = some (-9) := by simpa using intValue?_intCast (α := α) (-9)

theorem ivm10 : intValue? (-10 : α) = some (-10) := by simpa using intValue?_intCast (α := α) (-10)

theorem ivm11 : intValue? (-11 : α) = some (-11) := by simpa using intValue?_intCast (α := α) (-11)

theorem ivm12 : intValue? (-12 : α) = some (-12) := by simpa using intValue?_intCast (α := α) (-12)

theorem ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec210_hasDerivAt_lin {𝕜 : Type} [NontriviallyNormedField 𝕜] (a b t : 𝕜) :
    HasDerivAt (fun w => a + b * w) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec211_hasDerivAt_lin {𝕜 : Type} [NontriviallyNormedField 𝕜] (a b t : 𝕜) :
    HasDerivAt (fun w => a + b * w) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem integrationRec211_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec245_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec245_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec245_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec245_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec246_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec246_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec246_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec246_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec248_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec248_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec249_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec249_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec249_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec249_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec250_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec250_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec251_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec251_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec251_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec251_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec254_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec254_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec254_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec254_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec263_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec263_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec263_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec263_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec264_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec264_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec264_zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec293_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec293_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec293_zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec296_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec296_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec296_zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem halves (x : ℤ) : ¬Interp.real.toInt? (1 / 2) = some x ∧
    ¬Interp.real.toInt? (3 / 2) = some x ∧
    ¬Interp.real.toInt? (5 / 2) = some x ∧
    ¬Interp.real.toInt? (7 / 2) = some x ∧
    ¬Interp.real.toInt? (-(1 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(3 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(5 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(7 / 2)) = some x := by
  simp only [Interp.real, intValue?_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := Toolkit.section2_7StatedCounterexamplesMore_not_int 1 x rfl
    norm_num at h ⊢
    exact h
  · have h := Toolkit.section2_7StatedCounterexamplesMore_not_int 3 x rfl
    norm_num at h ⊢
    exact h
  · have h := Toolkit.section2_7StatedCounterexamplesMore_not_int 5 x rfl
    norm_num at h ⊢
    exact h
  · have h := Toolkit.section2_7StatedCounterexamplesMore_not_int 7 x rfl
    norm_num at h ⊢
    exact h
  · have h := Toolkit.section2_7StatedCounterexamplesMore_not_int (-1) x rfl
    norm_num at h ⊢
    exact h
  · have h := Toolkit.section2_7StatedCounterexamplesMore_not_int (-3) x rfl
    norm_num at h ⊢
    exact h
  · have h := Toolkit.section2_7StatedCounterexamplesMore_not_int (-5) x rfl
    norm_num at h ⊢
    exact h
  · have h := Toolkit.section2_7StatedCounterexamplesMore_not_int (-7) x rfl
    norm_num at h ⊢
    exact h

theorem rats : (∃ q : ℚ, (1 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (5 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (7 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (-(1 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(3 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(5 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(7 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (0 : ℝ) = q) ∧
    (∃ q : ℚ, (1 : ℝ) = q) ∧
    (∃ q : ℚ, (2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 : ℝ) = q) ∧
    (∃ q : ℚ, (4 : ℝ) = q) ∧
    (∃ q : ℚ, (5 : ℝ) = q) ∧
    (∃ q : ℚ, (-1 : ℝ) = q) ∧
    (∃ q : ℚ, (-2 : ℝ) = q) ∧
    (∃ q : ℚ, (-3 : ℝ) = q) ∧
    (∃ q : ℚ, (-4 : ℝ) = q) :=
  ⟨⟨1 / 2, by norm_num⟩,
    ⟨3 / 2, by norm_num⟩,
    ⟨5 / 2, by norm_num⟩,
    ⟨7 / 2, by norm_num⟩,
    ⟨-1 / 2, by norm_num⟩,
    ⟨-3 / 2, by norm_num⟩,
    ⟨-5 / 2, by norm_num⟩,
    ⟨-7 / 2, by norm_num⟩,
    ⟨0, by norm_num⟩,
    ⟨1, by norm_num⟩,
    ⟨2, by norm_num⟩,
    ⟨3, by norm_num⟩,
    ⟨4, by norm_num⟩,
    ⟨5, by norm_num⟩,
    ⟨-1, by norm_num⟩,
    ⟨-2, by norm_num⟩,
    ⟨-3, by norm_num⟩,
    ⟨-4, by norm_num⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section3_4StatedVariantProofsG_real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem section3_4StatedVariantProofsG_complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4Stated_real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem section4Stated_complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Over ℝ, a power of `g u⁻¹` is defined whenever the power of `g u` is. -/
theorem real_def_inv {g u p : ℝ} (h : PowerExt.real.powDefined (g * u) p) :
    PowerExt.real.powDefined (g * u⁻¹) p := by
  have h0 : g * u ≠ 0 := PowerCalc.real.ne_zero _ _ h
  have hu : u ≠ 0 := right_ne_zero_of_mul h0
  rcases h with h | ⟨-, hk⟩
  · refine Or.inl ?_
    have e : g * u⁻¹ = g * u * (u⁻¹) ^ 2 := by field_simp
    rw [e]
    exact mul_pos h (by positivity)
  · exact Or.inr ⟨mul_ne_zero (left_ne_zero_of_mul h0) (inv_ne_zero hu), hk⟩

/-- The product `(g u)^p (h u⁻¹)^p` is locally constant. -/
theorem real_pair {u : ℝ → ℝ} {u' t g h p : ℝ} (hu : HasDerivAt u u' t)
    (h1 : PowerExt.real.powDefined (g * u t) p) (h2 : PowerExt.real.powDefined (h * (u t)⁻¹) p) :
    HasDerivAt (fun v => PowerExt.real.pow (g * u v) p * PowerExt.real.pow (h * (u v)⁻¹) p) 0 t :=
      by
  have K := PowerCalc.real
  have n1 := K.ne_zero _ _ h1
  have n2 := K.ne_zero _ _ h2
  have u0 : u t ≠ 0 := right_ne_zero_of_mul n1
  have g0 : g ≠ 0 := left_ne_zero_of_mul n1
  have h0 : h ≠ 0 := left_ne_zero_of_mul n2
  refine ((K.hasDerivAt_comp' (f := fun v => g * u v) h1 (hu.const_mul g)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => h * (u v)⁻¹) h2 ((hu.fun_inv u0).const_mul h))).congr_deriv
      ?_
  field_simp
  ring

theorem const_mul_d {C F : ℝ → ℝ} {t j r : ℝ} (hC : HasDerivAt C 0 t)
    (hF : HasDerivAt F j t) (e : C t * j = r) : HasDerivAt (fun v => C v * F v) r t :=
  (hC.fun_mul hF).congr_deriv (by rw [← e]; ring)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl

theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem ne_of_def {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : u ≠ 0 := by
  rcases h with h | h; exacts [h.ne', h.1]

/-- `u^(2k) = (u^2)^k` for real `u` and an integer `k`. -/
theorem pow_two_mul (u : ℝ) (k : ℤ) : u ^ (2 * (k : ℝ)) = (u ^ 2) ^ (k : ℝ) := by
  rw [show 2 * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    Real.rpow_intCast, zpow_mul]
  norm_num

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4StatedVariantProofs_real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem section4StatedVariantProofs_complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

end OSR.Rubi.S4
