module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OSR.Rubi.C3.S3_2_3.Stated
public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Toolkit.General
public import OSR.Toolkit.Logarithmic

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the logarithm products sections. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Lp46LogSubstitution

section

theorem chain {K : Type} [NontriviallyNormedField K] (log : K → K) (m : ℤ)
    (c t w : K) (hc : c*t ≠ 0) (dlog : HasDerivAt log (c*t)⁻¹ (c*t))
    (Φ : K → K) (hΦ : HasDerivAt Φ ((c*t)^(m+1)*w) (log (c*t))) :
    HasDerivAt (fun x => (c^(m+1))⁻¹ * Φ (log (c*x))) (t^m*w) t := by
  obtain ⟨cn,tn⟩ := mul_ne_zero_iff.mp hc
  have lin : HasDerivAt (fun x : K => c*x) c t := by simpa using (hasDerivAt_id' t).const_mul c
  apply ((hΦ.comp t (dlog.comp t lin)).const_mul _).congr_deriv
  rw [mul_zpow, zpow_add_one₀ tn]
  field_simp [zpow_ne_zero (m+1) cn]

/-- The factor w can be the value of any real branch at the new coordinate. -/
theorem real_chain (m : ℤ) (c t w : ℝ) (pos : 0<c*t) (Φ : ℝ → ℝ)
    (hΦ : HasDerivAt Φ (Real.exp (((m:ℝ)+1)*Real.log (c*t))*w) (Real.log (c*t))) :
    HasDerivAt (fun x => (c^(m+1))⁻¹ * Φ (Real.log (c*x))) (t^m*w) t := by
  apply chain _ _ _ _ _ pos.ne' (Real.hasDerivAt_log pos.ne') Φ
  have he : Real.exp (((m:ℝ)+1)*Real.log (c*t)) = (c*t)^(m+1) := by
    rw [mul_comm, show (m:ℝ)+1 = ((m+1:ℤ):ℝ) by simp, ← Real.rpow_def_of_pos pos, Real.rpow_intCast]
  rwa [he] at hΦ

/-- A local complex formulation on the actual holomorphic domain. -/
theorem complex_chain (m : ℤ) (c t w : ℂ) (cut : c*t ∈ Complex.slitPlane) (Φ : ℂ → ℂ)
    (hΦ : HasDerivAt Φ (Complex.exp (((m:ℂ)+1)*Complex.log (c*t))*w) (Complex.log (c*t))) :
    HasDerivAt (fun x => (c^(m+1))⁻¹ * Φ (Complex.log (c*x))) (t^m*w) t := by
  apply chain _ _ _ _ _ (Complex.slitPlane_ne_zero cut) (Complex.hasDerivAt_log cut) Φ
  rwa [show (m:ℂ)+1 = ((m+1:ℤ):ℂ) by simp, Complex.exp_int_mul, Complex.exp_log (Complex.slitPlane_ne_zero cut)] at hΦ

end

end OSR.Lp46LogSubstitution

namespace OSR.Lp37LogBoundary

section
open OSR OSR.Calculus Filter Topology

theorem equal_cut_values_at (P : ℂ × ℂ → ℂ) (hP : ContinuousAt P (-1, -((Real.pi : ℂ)*Complex.I)))
    (hc : ContinuousAt (fun z => P (z, Complex.log z)) (-1)) :
    P (-1, (Real.pi : ℂ)*Complex.I) = P (-1, -((Real.pi : ℂ)*Complex.I)) := by
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] (-1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simp)
  have hlog : Tendsto Complex.log (𝓝[s] (-1 : ℂ)) (𝓝 (-((Real.pi : ℂ)*Complex.I))) := by
    simpa [s] using Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := -1) (by norm_num) (by norm_num)
  have hbelow := hP.tendsto.comp
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := s)) |>.prodMk_nhds hlog)
  simpa [Complex.log_neg_one] using tendsto_nhds_unique hc.continuousWithinAt.tendsto hbelow

end

end OSR.Lp37LogBoundary

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem scale {K : Type} [Field K] (a d t : K) (n : ℤ)
    (ht : t ≠ 0) (hn : (n : K) ≠ 0) (hd : d ≠ 0) :
    (n : K)⁻¹ * ((a * (t^n * d)⁻¹) * ((n : K) * t^(n-1))) =
      a * (t * d)⁻¹ := by
  rw [zpow_sub₀ ht, zpow_one]
  have hpow := zpow_ne_zero n ht
  field_simp

def zeroAffine : List Cond := either [z "a",z "b"] [z "e",constFactor (lp38CBase_v "d") "n"]

def zeroBinomial : List Cond := either [z "a",z "b"] [.or (z "e") (z "n"),constFactor (lp38CBase_add (lp38CBase_v "d") (lp38CBase_v "e")) "p"]

def flatQuadratic : List Cond := either [z "e"] [eq0 (lp38CBase_mul (lp38CBase_v "b") (lp38CBase_v "g")),eq0 (lp38CBase_add (lp38CBase_mul (lp38CBase_v "b") (lp38CBase_v "f")) (lp38CBase_mul (lp38CBase_v "a") (lp38CBase_v "g")))]

def flatWeighted : List Cond := [.or (z "e") (z "b")]

def flatMixed : List Cond := either zeroAffine (either [z "m",.eq (lp38CBase_v "f") (.int 1)] [z "m",.or (z "e") (z "b")])

def lp46LogBranch_sample {K : Type} [Field K] (s : String) : K :=
  if s="m" then -1 else if s="p" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Every defined residual forces the disjunction in the repair. -/
theorem lp48LogBoundary_necessary (I : Interp K) (env : String → K) (z : K)
    (out : Defined I (Function.update env "x" z) (Statements.wrapped Statements.outputBase)) :
    env "d"≠0 ∨ env "p"=0 := by
  by_cases d : env "d"=0
  · right
    have inv := out.2.1.1.2.1.1.2
    have minus : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
    rcases hp : I.toInt? (env "p") with _|p
    · simp [Defined,eval,hp,d,minus] at inv
    have pe := (I.toInt?_eq _ _).1 hp
    by_cases zero : p=0
    · simp [pe,zero]
    · simp [Defined,eval,d,hp,minus,zero_zpow p zero] at inv
  · exact Or.inl d

def lp48LogBoundary_sample (p : K) (k : String) : K :=
  if k="b" ∨ k="d" ∨ k="s" then 0 else if k="p" then p else 1

end

section
open OSR OSR.Calculus Filter Topology

def r122 : CRule where
  id := "integration.release4173_3_2_1_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.var "m") (.int (-1)), .ne (.var "m") (.int (-2))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f", "g", "m", "n"]
  priority := 3031
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r123 : CRule where
  id := "integration.release4173_3_2_3_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "r") (.var "s")) (.app2 .add (.var "p") (.var "q"))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "s")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int (1)))))), ("I2", (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.var "p") (.var "q")) (.int (0)), .int (.var "s"), .gt (.var "s") (.int (0)), .gt (.int (4)) (.var "s")]
  independent := ["a", "b", "c", "d", "e", "f", "p", "q", "r", "s"]
  priority := 3063
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Toolkit

namespace OSR.Final322Late

section

/-- Cancel the Möbius chart factors while keeping the integer powers of the two
original affine factors intact, including their permitted zero values. -/
theorem affinePowers (F J D H N Y : ℝ) (m q : ℤ) (d : D≠0) (k : H≠0) (eqN : H*D=N) :
    F^m*(J*D)^q*Y = N^(q+1)*J^q*
      (((F*H)^m*Y)*(H^(m+q+2))⁻¹)*(N*(D^2)⁻¹) := by
  rw [←eqN, zpow_add_one₀ (mul_ne_zero k d), zpow_add₀ k, zpow_add₀ k]
  simp only [mul_zpow,zpow_ofNat]
  field_simp [d,k,zpow_ne_zero m k,zpow_ne_zero q k]

end

end OSR.Final322Late

namespace OSR.Final322Mobius

section
open Filter Topology

/-- The inverse chart transports a source neighbourhood to a residual neighbourhood
without assuming continuity of the residual integrand. -/
theorem chart {K : Type*} [NontriviallyNormedField K] (a b c d t : K)
    (hD : c+d*t ≠ 0) (hN : b*c-a*d ≠ 0) :
    let D (x : K) := c+d*x
    let U (x : K) := (a+b*x)*(D x)⁻¹
    let H (u : K) := b-d*u
    let N := b*c-a*d
    let W (u : K) := (c*u-a)*(H u)⁻¹
    H (U t)*D t=N ∧ H (U t)≠0 ∧
    HasDerivAt U (N*(D t^2)⁻¹) t ∧
    Tendsto W (𝓝 (U t)) (𝓝 t) ∧
    ∀ᶠ u in 𝓝 (U t), U (W u)=u ∧ D (W u)≠0 := by
  let D (x : K) := c+d*x
  let U (x : K) := (a+b*x)*(D x)⁻¹
  let H (u : K) := b-d*u
  let N := b*c-a*d
  let W (u : K) := (c*u-a)*(H u)⁻¹
  change H (U t)*D t=N ∧ H (U t)≠0 ∧ HasDerivAt U (N*(D t^2)⁻¹) t ∧ Tendsto W (𝓝 (U t)) (𝓝 t) ∧ _
  change N≠0 at hN
  change D t≠0 at hD
  have eqH : H (U t)*D t=N := by dsimp only [U,H]; field_simp [hD]; dsimp [D,N]; ring
  have hu : H (U t)≠0 := fun h => hN (by rw [← eqH,h,zero_mul])
  have de := ((hasDerivAt_id' t).const_mul d).const_add c
  have nu := ((hasDerivAt_id' t).const_mul b).const_add a
  have der : HasDerivAt U (N*(D t^2)⁻¹) t := by
    apply (nu.mul (de.inv hD)).congr_deriv
    change b*1*(D t)⁻¹+(a+b*t)*(-(d*1)/D t^2)=N*(D t^2)⁻¹
    field_simp [hD]
    dsimp [D,N]
    ring
  have wu : W (U t)=t := by
    dsimp only [W]
    field_simp [hu]
    dsimp only [U,H]
    field_simp [hD]
    dsimp [D]
    ring
  have invC : ContinuousAt W (U t) := by dsimp [W,H]; fun_prop (disch := exact hu)
  have nearH := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  refine ⟨eqH,hu,der,by simpa only [wu] using invC.tendsto,?_⟩
  filter_upwards [nearH] with u hun
  have idD : D (W u)*H u=N := by
    dsimp only [D,W]
    field_simp [hun]
    dsimp [H,N]
    ring
  have dn : D (W u)≠0 := fun h => hN (by rw [← idD,h,zero_mul])
  refine ⟨?_,dn⟩
  change (a+b*W u)*(D (W u))⁻¹=u
  field_simp [dn]
  dsimp only [D,W]
  field_simp [hun]
  dsimp [H]
  ring

end

end OSR.Final322Mobius

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem logThree : Complex.log 3 ≠ 0 := by
  intro h
  have hh := congrArg Complex.exp h
  rw [Complex.exp_log (by norm_num), Complex.exp_zero] at hh
  norm_num at hh

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_1_5_r27 with non-degeneracy conditions (numerically checked) -/
def rubi315r27Nondeg : CRule where
  id := "integration.rubi_3_1_5_r27_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "q"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.ne (.var "n") (.int 0)]
  priority := 19005
  description := "RUBI 3.1.5 #27"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:27" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#27"

/-- integration.rubi_3_2_2_r4 with non-degeneracy conditions (numerically checked) -/
def rubi322r4Nondeg : CRule where
  id := "integration.rubi_3_2_2_r4_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))) (.pow (.app2 .mul (.var "g") (.pow (.var "b") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "i") (.pow (.var "d") (.int (-1)))) (.var "q"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "n", "p", "m", "mn", "q"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "d") (.int 0)]
  priority := 19000
  description := "RUBI 3.2.2 #4"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:4" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#4"

/-- integration.rubi_3_2_2_r5 with non-degeneracy conditions (numerically checked) -/
def rubi322r5Nondeg : CRule where
  id := "integration.rubi_3_2_2_r5_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.var "b") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "i") (.int 2)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.var "i") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "m", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19642
  description := "RUBI 3.2.2 #5"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:5" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#5"

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lp49LogSwapBoundary_sample (f : K) (s : String) : K := if s="f" then f else 1

end

section
open OSR OSR.Calculus

abbrev domainCondition := Cond.or (.ne (Statements.lp48LogProportional_v "d") (.int 0)) (.eq (Statements.lp48LogProportional_v "p") (.int 0))

def lp48LogProportional_repaired : CRule := {Rubi.S3_2_3.rule1 with id := Rubi.S3_2_3.rule1.id ++ "_nondegenerate",conditions := [_root_.OSR.Rubi.S3_2_3.determinantCondition,.int (Toolkit.Statements.lp48LogProportional_v "p")] ++ [domainCondition]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]

theorem lp48LogTransfer_factor (A Y b d f : K) (p q : ℤ) (rel : A*d=b*Y)
    (safe : d≠0 ∨ p=0) (ha : p<0 → A≠0) (hy : q<0 → Y≠0) :
    (p<0 → b≠0) ∧ (p<0 → d≠0) ∧ d^p≠0 ∧ (p+q<0 → Y≠0) ∧
    f*A^p*Y^q = b^p*f*(d^p)⁻¹*Y^(p+q) := by
  rcases safe with hd|rfl
  · have split : A = b*d⁻¹*Y := by field_simp [hd]; linear_combination rel
    have yp (n : p<0) : Y≠0 := by intro h; exact ha n (by rw [split,h,mul_zero])
    refine ⟨?_,fun _ => hd,zpow_ne_zero _ hd,?_,?_⟩
    · intro h eq
      exact ha h (by simp [split,eq])
    · intro h
      by_cases neg : p<0
      · exact yp neg
      · exact hy (by omega)
    · rw [split,mul_zpow,mul_zpow,inv_zpow,zpow_add_of_defined Y p q yp hy]
      ring
  · simpa using hy

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem factor_at (I : Interp K) (env : String → K) (z weight : K)
    (guards : ∀ g ∈ lp48LogProportional_repaired.conditions, g.Holds I env)
    (source : Defined I (weightedEnv env z weight) Statements.inputBase) :
    Defined I (weightedEnv env z weight) Statements.outputBase ∧
    eval I (weightedEnv env z weight) Statements.inputBase=eval I (weightedEnv env z weight) Statements.outputBase := by
  have det := guards lp48LogProportional_repaired.conditions[0] (by exact List.getElem_mem ..)
  have cond := guards lp48LogProportional_repaired.conditions[2] (by exact List.getElem_mem ..)
  simp [Rubi.S3_2_3.rule1,lp48LogProportional_repaired,Cond.Holds,Defined,eval] at det cond
  have rel : (env "a"+env "b"*z)*env "d"=env "b"*(env "c"+env "d"*z) := by
    linear_combination -det
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  rcases hr : I.toInt? (env "p") with _|p
  · simp [Defined,eval,weightedEnv,hr] at source
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,weightedEnv,hq] at source
  have pe := (I.toInt?_eq _ _).1 hr
  have qe := (I.toInt?_eq _ _).1 hq
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by rw [pe,qe];simp)
  have safe : env "d"≠0 ∨ p=0 := cond.imp_right (fun h => by exact_mod_cast (pe.symm.trans h))
  simp [Defined,eval,weightedEnv,hr,hq] at source
  have facts := lp48LogTransfer_factor _ _ _ _ (env "f") p q rel safe source.1 source.2
  simpa [Defined,eval,weightedEnv,hr,hq,hs,im,and_assoc] using facts

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

def lp49LogSwap_repaired := {Rubi.S3_5.rule41 with id:=Rubi.S3_5.rule41.id++"_nondegenerate",conditions:=[.int (Statements.expo "f")]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Every defined residual requires exactly the appended integer-exponent condition. -/
theorem lp49LogSwap_necessary (I : Interp K) (env : String → K) (x : K)
    (dom : Defined I (Function.update env "x" x) (Statements.power "u" "f")) :
    (Cond.int (Statements.expo "f")).Holds I env := by
  obtain ⟨_,h,n,hn,_⟩ := dom
  exact ⟨by simpa [Defined,eval] using h, ⟨n,by simpa [eval] using hn⟩⟩

/-- Both principal powers use precisely the same product inside exp. -/
theorem lp49LogSwap_native (f u a : ℂ) (hf : f≠0) (hu : u≠0) :
    f^(a*Complex.log u)=u^(a*Complex.log f) := by
  rw [Complex.cpow_def_of_ne_zero hf,Complex.cpow_def_of_ne_zero hu]
  congr 1
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def constantLogTerm : Cond := .or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))

theorem hasDerivAt_power_primitive (d u a : ℂ) (k : ℤ)
    (hd : d ≠ 0) (hk : (k:ℂ)+1 ≠ 0) (base : d*u ≠ 0 ∨ 0 ≤ k) :
    HasDerivAt (fun z : ℂ => (d*z)^(k+1)*a*(d*((k:ℂ)+1))⁻¹) ((d*u)^k*a) u := by
  have within : d*u ≠ 0 ∨ 0 ≤ k + 1 := base.imp_right (by omega)
  have h := (((hasDerivAt_zpow (k+1) _ within).comp u ((hasDerivAt_id' u).const_mul d)).mul_const a).mul_const (d*((k:ℂ)+1))⁻¹
  apply h.congr_deriv
  simp only [Int.add_sub_cancel, Int.cast_add, Int.cast_one, mul_one]
  field_simp

end

end OSR.Toolkit
