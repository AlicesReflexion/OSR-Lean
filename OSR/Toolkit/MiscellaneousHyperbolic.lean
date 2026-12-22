module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Toolkit.General
public import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the miscellaneous hyperbolic sections. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Lp52LogWeights

section
open OSR OSR.Calculus

abbrev v := Expr.var

abbrev mul := Expr.app2 .mul

abbrev add := Expr.app2 .add

abbrev pow := Expr.pow

abbrev ln := Expr.app1 .ln

abbrev exp := Expr.app1 .exp

abbrev neg1 := Expr.int (-1)

abbrev signed (neg : Bool) (x : Expr) := if neg then mul neg1 x else x

abbrev yp := pow (v "x") (v "n")

abbrev y := mul (v "c") yp

abbrev bd (neg : Bool) := mul (signed neg (v "b")) (v "d")

abbrev zpowE (neg : Bool) := pow (v "x") (mul (bd neg) (v "n"))

abbrev angle := mul (v "d") (add (v "a") (mul (v "b") (ln y)))

abbrev weight := pow (mul (v "h") (add (v "e") (mul (v "f") (ln (mul (v "g") (pow (v "x") (v "m"))))))) (v "q")

abbrev body (sh : Bool) := mul weight (.app1 (if sh then .sinh else .cosh) angle)

abbrev residual (neg : Bool) := mul (zpowE neg) weight

abbrev coeff (sh neg : Bool) := mul
  (mul (signed (sh && neg) (exp (mul (signed neg (v "a")) (v "d")))) (pow y (bd neg)))
  (pow (mul (.int 2) (zpowE neg)) neg1)

abbrev result (sh : Bool) := add (mul (coeff sh true) (v "I1")) (mul (coeff sh false) (v "I2"))

abbrev ints : List (String × Expr) := [("I1",residual true),("I2",residual false)]

def mkRule (sh : Bool) : CRule :=
  let file := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m"
  let rev := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
  let n := if sh then "27" else "28"
  {id := "integration.release4173_6_7_8_r"++n, legacyId := some ("rubi@"++rev++":"++file++":"++n),
   x := "x",shape := .antiderivRec,body := body sh,result := result sh,integrals := ints,
   independent := ["a","b","c","d","e","f","g","h","m","n","q"],conditions := [],
   priority := if sh then 6154 else 6155,
   description := "Split a weighted hyperbolic function of a logarithm into two exponential integrals.",
   provenance := {method := .derived,sources := [{name := "Rubi",revision := some rev,locator := file++"#"++n,license := some "MIT"}]} }

abbrev guard := Cond.int (bd false)

def fixRule (sh : Bool) : CRule := {mkRule sh with id := (mkRule sh).id++"_nondegenerate",conditions := [guard]}

def sinhRule := mkRule true

def coshRule := mkRule false

def sinhFixed := fixRule true

def coshFixed := fixRule false

end

section
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

abbrev signVal (negative : Bool) (x : K) := if negative then -x else x

def fixedCoeff (I : Interp K) (sh neg : Bool) (a c d : K) (k : ℤ) :=
  signVal (sh && neg) (I.exp (signVal neg a*d)) * c^(if neg then -k else k) / 2

/-- All x-dependent powers in a released coefficient cancel on the source
domain. This includes x=0 when the inner exponent is zero. -/
theorem one_factor [CharZero K] (I : Interp K) (sh neg : Bool) (E : String → K) (k n : ℤ)
    (hk : I.toInt? (E "b"*E "d")=some k) (hn : I.toInt? (E "n")=some n)
    (hyn : Defined I E y) (hy0 : eval I E y≠0) :
    Defined I E (zpowE neg) ∧ Defined I E (coeff sh neg) ∧
    eval I E (zpowE neg) = (E "x"^n)^(if neg then -k else k) ∧
    eval I E (coeff sh neg) = fixedCoeff I sh neg (E "a") (E "c") (E "d") k := by
  let j := if neg then -k else k
  have he : eval I E (bd neg)=(j:K) := by
    have e := (I.toInt?_eq ..).1 hk
    cases neg <;> simp [j,signed,eval,e]
  have hi := (I.toInt?_eq ..).1 hn
  have hj : I.toInt? (eval I E (bd neg))=some j := (I.toInt?_eq ..).2 he
  have hm : I.toInt? (eval I E (mul (bd neg) (v "n")))=some (n*j) := (I.toInt?_eq ..).2 (by
    change eval I E (bd neg)*E "n"=_
    rw [he,hi,Int.cast_mul,mul_comm])
  have hm1 : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have hy : E "c"*E "x"^n ≠ 0 := by simpa [eval,hn] using hy0
  have xx := right_ne_zero_of_mul hy
  have u : (E "x")^(n*j)=(E "x"^n)^j := zpow_mul _ _ _
  have uj : E "x"^(n*j) ≠ 0 := u ▸ zpow_ne_zero _ xx
  have nz : n*j<0 → E "x"≠0 := by
    intro h hz
    apply uj
    rw [hz,zero_zpow _ h.ne]
  have zdom : Defined I E (zpowE neg) := by
    exact ⟨trivial,by cases neg <;> simp [signed,Defined],n*j,hm,nz⟩
  have ze : eval I E (zpowE neg)= (E "x"^n)^j := by
    calc
      _ = E "x"^(n*j) := eval_pow_of hm
      _ = _ := u
  have yd : Defined I E (pow y (bd neg)) :=
    ⟨hyn,by cases neg <;> simp [signed,Defined],j,hj,fun _ => hy0⟩
  have den : eval I E (mul (.int 2) (zpowE neg))≠0 := by
    change ((2:ℤ):K)*eval I E (zpowE neg)≠0
    rw [ze];exact mul_ne_zero (by norm_num) (zpow_ne_zero _ xx)
  have clean : Defined I E (coeff sh neg) := by
    refine ⟨⟨?_,yd⟩,⟨⟨trivial,zdom⟩,trivial,-1,?_,fun _ => den⟩⟩
    · cases neg <;> cases sh <;> simp [signed,Defined]
    · simpa [eval] using hm1
  refine ⟨zdom,clean,ze,?_⟩
  have a : eval I E (signed (sh && neg) (exp (mul (signed neg (v "a")) (v "d")))) =
      signVal (sh && neg) (I.exp (signVal neg (E "a")*E "d")) := by
    cases neg <;> cases sh <;> simp [signed,eval,signVal]
  have ey : eval I E y=E "c"*E "x"^n := by simp [eval,hn]
  change eval I E (signed (sh && neg) _) * eval I E (pow y (bd neg)) *
    eval I E (pow (mul (.int 2) (zpowE neg)) neg1) = _
  rw [a,eval_pow_of hj,ey]
  have le : I.toInt? (eval I E neg1)=some (-1) := by simpa [eval] using hm1
  rw [eval_pow_of le]
  change _ * _ * (((2:ℤ):K)*eval I E (zpowE neg))^(-1:ℤ) = _
  rw [ze,mul_zpow]
  simp only [Int.cast_ofNat,zpow_neg_one, fixedCoeff]
  change _ * (_ * (E "x"^n)^j) * (2*(E "x"^n)^j)⁻¹ = _ * _ / 2
  field_simp [zpow_ne_zero j xx]
  rfl

end

end OSR.Lp52LogWeights

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp52LogBoundary_necessary (I : Interp K) (sh : Bool) (env : String → K) (t : K) (Φ : String → K → K)
    (out : Defined I (recEnv env ["I1","I2"] Φ "x" t) (Lp52LogWeights.result sh)) : Lp52LogWeights.guard.Holds I env := by
  obtain ⟨_,_,k,hk,_⟩ := out.2.1.1.2
  exact ⟨by simp [Defined,Lp52LogWeights.signed],k,by simpa [eval,recEnv,Lp52LogWeights.signed] using hk⟩

def lp52LogBoundary_sample (b : K) (s : String) : K :=
  if s="b" then b else if s="m" ∨ s="n" then 0 else 1

theorem dom (I : Interp K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool) (b : K) :
    ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update (lp52LogBoundary_sample b) "x" z) (_root_.OSR.Lp52LogWeights.body sh) := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  filter_upwards with z
  have hfn := fn sh
  cases sh <;> simp_all [Defined,eval,lp52LogBoundary_sample]

theorem fr (s : Bool) : Interp.real.fnDefined (if s then .sinh else .cosh) 1 := by cases s <;> trivial

theorem fc (s : Bool) : Interp.complex.fnDefined (if s then .sinh else .cosh) 1 := by cases s <;> trivial

end

section
open OSR OSR.Calculus Filter Topology

def r353 : CRule where
  id := "integration.release4173_6_7_9_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 6193
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r355 : CRule where
  id := "integration.release4173_6_7_9_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 6195
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r356 : CRule where
  id := "integration.release4173_6_7_9_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 6201
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Toolkit

namespace OSR.Lp52LogWeights

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def Expansion (I : Interp K) (sh : Bool) :=
  ∀ (a b d y : K) (k : ℤ), b*d=(k:K) → I.lnDefined y →
    I.fn (if sh then .sinh else .cosh) (d*(a+b*I.ln y)) =
      signVal sh (I.exp (-a*d))*y^(-k)/2 + I.exp (a*d)*y^k/2

structure Point (I : Interp K) (sh : Bool) (E : String → K) (k : ℤ) : Prop where
  rd : ∀ neg, Defined I E (residual neg)
  cd : ∀ neg, Defined I E (coeff sh neg)
  cv : ∀ neg, eval I E (coeff sh neg)=fixedCoeff I sh neg (E "a") (E "c") (E "d") k
  value : eval I E (body sh)=
    fixedCoeff I sh true (E "a") (E "c") (E "d") k * eval I E (residual true) +
    fixedCoeff I sh false (E "a") (E "c") (E "d") k * eval I E (residual false)

theorem at_point [CharZero K] (I : Interp K) (sh : Bool) (law : Expansion I sh) (lognz : ∀ y, I.lnDefined y → y≠0)
    (E : String → K) (k : ℤ) (hk : I.toInt? (E "b"*E "d")=some k) (src : Defined I E (body sh)) :
    Point I sh E k := by
  have lng : Defined I E (ln y) := by cases sh <;> exact src.2.1.2.2.2
  obtain ⟨_,_,n,hn,_⟩ := lng.1.2
  change I.toInt? (E "n")=some n at hn
  have factors := fun neg => one_factor I sh neg E k n hk hn lng.1 (lognz _ lng.2)
  refine ⟨fun neg => ⟨(factors neg).1,src.1⟩,fun neg => (factors neg).2.1,
    fun neg => (factors neg).2.2.2,?_⟩
  have f := law (E "a") (E "b") (E "d") (eval I E y) k ((I.toInt?_eq ..).1 hk) lng.2
  have yy : eval I E y = E "c"*E "x"^n := by simp [eval,hn]
  have lt : eval I E (zpowE true)=(E "x"^n)^(-k) := (factors true).2.2.1
  have rt : eval I E (zpowE false)=(E "x"^n)^k := (factors false).2.2.1
  change eval I E weight * eval I E (.app1 _ angle) =
    _ * (eval I E (zpowE true)* eval I E weight) + _ * (eval I E (zpowE false)*eval I E weight)
  have vf : eval I E (.app1 (if sh then .sinh else .cosh) angle) =
      I.fn (if sh then .sinh else .cosh) (E "d"*(E "a"+E "b"*I.ln (eval I E y))) := by cases sh <;> rfl
  rw [vf,f,yy,lt,rt,mul_zpow,mul_zpow]
  cases sh <;> simp [fixedCoeff,signVal] <;> ring

theorem transfer [CharZero K] (I : Interp K) (sh : Bool) (law : Expansion I sh) (lognz : ∀ y, I.lnDefined y → y≠0) :
    AntiderivRecHolds I "x" [guard] (body sh) (result sh) ints := by
  intro env gs t src
  have g := gs guard (by simp)
  obtain ⟨_,k,hk⟩ := g
  let E (z : K) := Function.update env "x" z
  have pk (z : K) (hp : Defined I (E z) (body sh)) := at_point I sh law lognz (E z) k
    (by simpa [E,eval,signed] using hk) hp
  refine ⟨?_,fun Φ slopes => ?_⟩
  · intro j hj
    simp only [ints,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [src] with z h
    · exact (pk z h).rd true
    · exact (pk z h).rd false
  let L (n : Bool) := fixedCoeff I sh n (env "a") (env "c") (env "d") k
  let G (z : K) := recEnv env ["I1","I2"] Φ "x" z
  have compare (z : K) (hz : Defined I (E z) (body sh)) :
      Defined I (G z) (result sh) ∧ eval I (G z) (result sh)=L true*Φ "I1" z+L false*Φ "I2" z := by
    have same : Defined I (G z) (body sh) := by cases sh <;> exact hz
    have facts := at_point I sh law lognz (G z) k (by simpa [G,recEnv,eval,signed] using hk) same
    have cf (neg : Bool) : eval I (G z) (coeff sh neg)=L neg := facts.cv neg
    exact ⟨⟨⟨facts.cd true,trivial⟩,⟨facts.cd false,trivial⟩⟩,by
      change eval I (G z) (coeff sh true)*Φ "I1" z+eval I (G z) (coeff sh false)*Φ "I2" z=_
      rw [cf,cf]⟩
  have near := src.mono fun z hz => compare z hz
  refine ⟨near.mono (fun _ h => h.1),?_⟩
  have h₁ := slopes ("I1",residual true) (by simp [ints])
  have h₂ := slopes ("I2",residual false) (by simp [ints])
  have der := (h₁.const_mul (L true)).add (h₂.const_mul (L false))
  rw [(pk t src.self_of_nhds).value]
  exact der.congr_of_eventuallyEq (near.mono fun _ h => h.2)

end

end OSR.Lp52LogWeights

namespace OSR.Next2Rubi676

section
open OSR OSR.Calculus OSR.SymDeriv OSR.Trig4Proofs Filter Topology

/-- A recurrence can use a direct analytic derivative of its explicit term. -/
theorem direct {cs : List Cond} (F E H K : Expr)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (check : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds Interp.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) F) →
      Defined Interp.real env K ∧
      (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) H ∧
        Defined Interp.real (Function.update env "x" v) E) ∧
      ∃ e', HasDerivAt (fun v => eval Interp.real (Function.update env "x" v) E) e' t ∧
        eval Interp.real (Function.update env "x" t) F = e' +
          eval Interp.real env K * eval Interp.real (Function.update env "x" t) H) :
    AntiderivRecHolds Interp.real "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hK, dom, e', dE, heq⟩ := check env hcs t hF
  have hfree : ∀ h ∈ ["I1"], h ∉ K.varList := by simpa using hKI
  have hdH := dom.mono fun _ z => z.1
  have hdE := dom.mono fun _ z => z.2
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hdH
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards [hdE] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_free hEI env Φ v).2,
        (eval_recEnv_const hKx hfree env Φ v).2, hK, hv, true_and]
    · have hf : (fun v => eval Interp.real (recEnv env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .add E (.app2 .mul K (.var "I1")))) =
          fun v => eval Interp.real (Function.update env "x" v) E + eval Interp.real env K * Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_free hEI env Φ v).1,
          (eval_recEnv_const hKx hfree env Φ v).1]
        simp [recEnv]
      rw [hf, heq]
      exact dE.add (hΦ.const_mul _)

/-- Integer powers require a nonzero base only for negative exponents. -/
theorem powerDeriv {f : ℝ → ℝ} {x u : ℝ} (hf : HasDerivAt f u x) (k : ℤ)
    (hk : f x ≠ 0 ∨ 0 ≤ k) :
    HasDerivAt (fun t => f t ^ k) (((k:ℝ) * (f x)^(k-1))*u) x :=
  (hasDerivAt_zpow k (f x) hk).comp x hf

theorem sechDeriv (a : ℝ) :
    HasDerivAt (Interp.real.fn .sech) (-(Interp.real.fn .sech a) * Interp.real.fn .tanh a) a := by
  have h := (Calc.real.sech a (by trivial)).hasDerivAt
  refine h.congr_deriv ?_
  change -(Real.sinh a / Real.cosh a ^ (2:ℤ)) = -(Fn.sech a)*Real.tanh a
  simp only [Fn.sech, Real.tanh_eq_sinh_div_cosh, zpow_ofNat]
  field_simp [(Real.cosh_pos a).ne']

theorem cschDeriv {a : ℝ} (ha : Real.sinh a ≠ 0) :
    HasDerivAt (Interp.real.fn .csch) (-(Interp.real.fn .csch a) * Interp.real.fn .coth a) a := by
  have h := (Calc.real.csch a ha).hasDerivAt
  refine h.congr_deriv ?_
  change -(Real.cosh a / Real.sinh a ^ (2:ℤ)) = -(Fn.csch a)*Fn.coth a
  simp only [Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, zpow_ofNat]
  field_simp [(Real.cosh_pos a).ne', ha]

theorem tanhDeriv (a : ℝ) :
    HasDerivAt (Interp.real.fn .tanh) ((Interp.real.fn .sech a)^2) a := by
  have h := (Calc.real.tanh a (by trivial)).hasDerivAt
  refine h.congr_deriv ?_
  change 1 / Real.cosh a ^ (2:ℤ) = (Fn.sech a)^2
  simp [Fn.sech]

theorem cothDeriv {a : ℝ} (h : Real.sinh a ≠ 0) :
    HasDerivAt (Interp.real.fn .coth) (-((Interp.real.fn .csch a)^2)) a := by
  refine (RealDerivatives.coth_strict h).hasDerivAt.congr_deriv ?_
  change -1 / (Real.sinh a)^2 = -(Fn.csch a)^2
  simp [Fn.csch, div_eq_mul_inv]

end

end OSR.Next2Rubi676

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_8_r13 with non-degeneracy conditions (numerically checked) -/
def rubi678r13Nondeg : CRule where
  id := "integration.rubi_6_7_8_r13_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9829
  description := "RUBI 6.7.8 #13"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:13" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#13"

/-- integration.rubi_6_7_8_r14 with non-degeneracy conditions (numerically checked) -/
def rubi678r14Nondeg : CRule where
  id := "integration.rubi_6_7_8_r14_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9830
  description := "RUBI 6.7.8 #14"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:14" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#14"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

noncomputable def argument (w : ℂ) := Complex.cosh ((Real.pi:ℂ)*Complex.I + w^2)

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted

abbrev sh := Expr.app1 .sinh

abbrev ch := Expr.app1 .cosh

abbrev pairBody := lp49HyperProducts_mul (lp49HyperProducts_mul (lp49HyperProducts_v "u") (lp49HyperProducts_pow (sh (lp49HyperProducts_v "v")) (lp49HyperProducts_v "p"))) (lp49HyperProducts_pow (ch (lp49HyperProducts_v "w")) (lp49HyperProducts_v "p"))

abbrev doubled := lp49HyperProducts_mul (lp49HyperProducts_v "u") (lp49HyperProducts_pow (sh (lp49HyperProducts_mul (.int 2) (lp49HyperProducts_v "v"))) (lp49HyperProducts_v "p"))

def mkRule (n : Nat) (F H R : Expr) (vars : List String) (cs : List Cond) : CRule :=
  let file := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m"
  let rev := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
  { id := "integration.release4173_6_7_9_r" ++ toString n
    legacyId := some ("rubi@" ++ rev ++ ":" ++ file ++ ":" ++ toString n)
    x := "x", shape := .antiderivRec, body := F, result := R
    integrals := [("I1",H)], independent := vars, conditions := cs, priority := 6181+n
    description := "Reduce products of hyperbolic functions with equal arguments."
    provenance := {method := .derived, sources := [{name := "Rubi", revision := some rev, locator := file ++ "#" ++ toString n, license := some "MIT"}]} }

def mergeSinh := mkRule 55 (joined sh) (merged sh) (lp49HyperProducts_v "I1") ["p","q","u","v","w"] [equalArg]

def mergeCosh := mkRule 56 (joined ch) (merged ch) (lp49HyperProducts_v "I1") ["p","q","u","v","w"] [equalArg]

def doubleSinh := mkRule 61 pairBody doubled (lp49HyperProducts_mul lp49HyperProducts_coeff (lp49HyperProducts_v "I1")) ["p","u","v","w"] [equalArg,.int (lp49HyperProducts_v "p")]

/-- Reciprocal integer powers cancel before any principal-power branch issue arises. -/
theorem quotient_law {K : Type*} [Field K] (a b y z : K) (m n : ℤ)
    (hy : y≠0) (sum : m+n=0) (defined : n<0 → a+b*(z/y)≠0) :
    (n<0 → a*y+b*z≠0) ∧ (y⁻¹)^m*(a+b*(z/y))^n=(a*y+b*z)^n := by
  have term : a*y+b*z=(a+b*(z/y))*y := by field_simp
  have inn : m = -n := by omega
  rw [term,inn,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm ((a+b*(z/y))^n)]
  exact ⟨fun h => mul_ne_zero (defined h) hy,rfl⟩

theorem indices (m n : ℝ) (i j : ℤ) (hm : intValue? m=some i) (hn : intValue? n=some j)
    (e : m+n=0) : i+j=0 := by
  rw [(intValue?_eq ..).1 hm,(intValue?_eq ..).1 hn] at e
  exact_mod_cast e

end

section
open OSR OSR.Calculus Filter Topology

abbrev lp50ProductWitnesses_Active {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ c∈r.conditions,c.Holds I env) ∧
    (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) r.body) ∧ eval I env r.body≠0

def qenv (s : String) : ℝ := if s="n" then -1 else if s="b" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def lp50ProductWitnesses_sample (a n : K) (s : String) : K :=
  if s="a" ∨ s="b" then a else if s="n" then n else 1

end

section
open OSR OSR.Calculus

theorem scaleC (a b d y : ℂ) (k : ℤ) (e : b*d=(k:ℂ)) (nz : y≠0) :
    Complex.exp (d*(a+b*Complex.log y))=Complex.exp (a*d)*y^k := by
  calc
    _ = Complex.exp (a*d+(k:ℂ)*Complex.log y) := by rw [←e];congr 1;ring
    _ = _ := by rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_log nz]

theorem scaleR (a b d y : ℝ) (k : ℤ) (e : b*d=(k:ℝ)) (nz : 0<y) :
    Real.exp (d*(a+b*Real.log y))=Real.exp (a*d)*y^k := by
  calc
    _ = Real.exp (a*d+ (k:ℝ)*Real.log y) := by rw [←e];congr 1;ring
    _ = _ := by rw [Real.exp_add,real_exp_intCast_mul,Real.exp_log nz]

def lp41HyperRules_corrected (r:CRule) : CRule := {r with id:=r.id++"_nondegenerate",conditions:=r.conditions++[slopeGuard]}

def weightedCotTanhNondeg := lp41HyperRules_corrected Rubi.S5_3_7.rule50

def weightedCotCothNondeg := lp41HyperRules_corrected Rubi.S5_3_7.rule52

def weightedCothTanNondeg := lp41HyperRules_corrected Rubi.S7_3_7.rule48

def weightedCothCotNondeg := lp41HyperRules_corrected Rubi.S7_3_7.rule50

abbrev lp50HyperProducts_v := Expr.var

abbrev lp50HyperProducts_pow := Expr.pow

abbrev lp50HyperProducts_mul := Expr.app2 .mul

abbrev lp50HyperProducts_add := Expr.app2 .add

abbrev funAt (op : Op1) := Expr.app1 op (lp50HyperProducts_v "v")

abbrev combo (f g : Op1) := lp50HyperProducts_add (lp50HyperProducts_mul (lp50HyperProducts_v "a") (funAt f)) (lp50HyperProducts_mul (lp50HyperProducts_v "b") (funAt g))

abbrev fractions (f g : Op1) := lp50HyperProducts_mul (lp50HyperProducts_pow (funAt f) (lp50HyperProducts_v "m")) (lp50HyperProducts_pow (lp50HyperProducts_add (lp50HyperProducts_v "a") (lp50HyperProducts_mul (lp50HyperProducts_v "b") (funAt g))) (lp50HyperProducts_v "n"))

abbrev guards : List Cond :=
  [.int (lp50HyperProducts_mul (lp50HyperProducts_add (lp50HyperProducts_v "m") (lp50HyperProducts_mul (.int (-1)) (.int 1))) (lp50HyperProducts_pow (.int 2) (.int (-1)))),
   .eq (lp50HyperProducts_add (lp50HyperProducts_v "m") (lp50HyperProducts_v "n")) (.int 0)]

def sechReduce := mkRule 84 (fractions .sech .tanh) (lp50HyperProducts_pow (combo .cosh .sinh) (lp50HyperProducts_v "n"))
  (lp50HyperProducts_v "I1") ["a","b","m","n","v"] guards

def cschReduce := mkRule 85 (fractions .csch .coth)
  (lp50HyperProducts_pow (lp50HyperProducts_add (lp50HyperProducts_mul (lp50HyperProducts_v "b") (funAt .cosh)) (lp50HyperProducts_mul (lp50HyperProducts_v "a") (funAt .sinh))) (lp50HyperProducts_v "n"))
  (lp50HyperProducts_v "I1") ["a","b","m","n","v"] guards

abbrev lp50HyperProducts_residual := lp50HyperProducts_mul (lp50HyperProducts_v "u") (lp50HyperProducts_pow (lp50HyperProducts_mul (lp50HyperProducts_v "a") (.app1 .exp (lp50HyperProducts_mul (lp50HyperProducts_mul (lp50HyperProducts_v "a") (lp50HyperProducts_pow (lp50HyperProducts_v "b") (.int (-1)))) (lp50HyperProducts_v "v")))) (lp50HyperProducts_v "n"))

abbrev sameSquare := Cond.eq (lp50HyperProducts_add (lp50HyperProducts_pow (lp50HyperProducts_v "a") (.int 2)) (lp50HyperProducts_mul (.int (-1)) (lp50HyperProducts_pow (lp50HyperProducts_v "b") (.int 2)))) (.int 0)

def expReduce := mkRule 92 (lp50HyperProducts_mul (lp50HyperProducts_v "u") (lp50HyperProducts_pow (combo .cosh .sinh) (lp50HyperProducts_v "n")))
  lp50HyperProducts_residual (lp50HyperProducts_v "I1") ["a","b","n","u","v"] [sameSquare]

def lp50HyperProducts_repaired := {expReduce with id:=expReduce.id++"_nondegenerate",conditions:=expReduce.conditions++[Cond.ne (lp50HyperProducts_v "b") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem exp_base (sh ch exp : K → K) (plus : ∀ t, ch t+sh t=exp t)
    (minus : ∀ t, ch t-sh t=exp (-t)) (a b t : K) (sq : a^2=b^2) (hb : b≠0) :
    a*ch t+b*sh t=a*exp (a*b⁻¹*t) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h <;> subst a
  · rw [mul_inv_cancel₀ hb,one_mul,←plus];ring
  · rw [show -b*b⁻¹=(-1:K) by rw [neg_mul,mul_inv_cancel₀ hb],neg_one_mul,←minus];ring

theorem lp50HyperExp_necessary (I : Interp K) (env : String → K) (x : K)
    (h : Defined I (Function.update env "x" x) lp50HyperProducts_residual) : env "b"≠0 := by
  obtain ⟨_,_,j,hj,hneg⟩ := h.2.1.2.1.2
  have ie : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  simp [eval,ie] at hj
  subst j
  simpa [eval] using hneg (by decide)

end

section
open OSR OSR.Calculus Filter Topology

theorem slope_zero_of_eventually_integer {a b c t : ℂ}
    (h : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (c * (a + b * w)) = some k) : c * b = 0 := by
  by_contra hcb
  have path : ContinuousAt (fun s : ℝ => t + (s : ℂ) * (Complex.I / (c*b))) 0 := by
    fun_prop
  have hp : ∀ᶠ s : ℝ in 𝓝 0, ∃ k : ℤ,
      intValue? (c * (a + b * (t + (s : ℂ) * (Complex.I / (c*b))))) = some k :=
    (show Tendsto _ _ (𝓝 t) by simpa using path.tendsto).eventually h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨k, hk⟩ := hb (y := ε/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]; linarith)
  obtain ⟨j, hj⟩ := h.self_of_nhds
  rw [intValue?_eq] at hk hj
  have heq : c*(a+b*(t+((ε/2 : ℝ) : ℂ)*(Complex.I/(c*b)))) =
      c*(a+b*t)+((ε/2 : ℝ) : ℂ)*Complex.I := by
    have hc : c ≠ 0 := by intro h; simp [h] at hcb
    have hb0 : b ≠ 0 := by intro h; simp [h] at hcb
    field_simp [hc, hb0]
    ring
  rw [heq, hj] at hk
  have hh := congrArg Complex.im hk
  simp at hh
  linarith

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology

/-- The argument already occurring in all three RUBI formulae. -/
def logArg : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

/-- A local statement about the original complex rule at a point of its analytic branch. -/
def OnLogBranch (R : CRule) : Prop :=
  ∀ env : String → ℂ, (∀ g ∈ R.conditions, g.Holds Interp.complex env) → ∀ t : ℂ,
    eval Interp.complex (Function.update env "x" t) logArg ∈ Complex.slitPlane →
    (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) R.body) →
    (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) R.result) ∧
    HasDerivAt (fun v => eval Interp.complex (Function.update env "x" v) R.result)
      (eval Interp.complex (Function.update env "x" t) R.body) t

theorem onBranch (R : CRule)
    (h : ∀ env : String → ℂ, (∀ g ∈ R.conditions, g.Holds Interp.complex env) → ∀ t : ℂ,
      eval Interp.complex (Function.update env "x" t) logArg ∈ Complex.slitPlane →
      (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) R.body) →
      Ok Calc.complex "x" (Function.update env "x" t) R.result ∧
      Defined Interp.complex (Function.update env "x" t) R.result ∧
      eval Interp.complex (Function.update env "x" t) R.body =
        eval Interp.complex (Function.update env "x" t) (d "x" R.result)) : OnLogBranch R := by
  intro env hc t hcut hF
  obtain ⟨ok, defined, value⟩ := h env hc t hcut hF
  refine ⟨eventually_defined Calc.complex "x" env t R.result ok defined, ?_⟩
  rw [value]
  exact (hasStrictDerivAt_eval Calc.complex "x" env t R.result ok).hasDerivAt

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi678r13Nondeg_complex_onBranch : OnLogBranch rubi678r13Nondeg := by
  refine onBranch _ ?_
  intro env hc t hcut hF
  rcases hm : Interp.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi678r13Nondeg, Defined, eval, hm] at h
  have em := (Interp.complex.toInt?_eq _ _).mp hm
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi678r13Nondeg, Defined, eval, hn] at h
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  have intN3 : Interp.complex.toInt? (-3:ℂ) = some (-3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.complex.toInt? (-2:ℂ) = some (-2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.complex.toInt? (-1:ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.complex.toInt? (0:ℂ) = some (0) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.complex.toInt? (1:ℂ) = some (1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.complex.toInt? (2:ℂ) = some (2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.complex.toInt? (3:ℂ) = some (3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.complex.toInt? (4:ℂ) = some (4) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.complex.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.complex.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.complex.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi678r13Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi678r13Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have hd := hF.self_of_nhds
  trigSimp [rubi678r13Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : env "c"*t^n ∈ Complex.slitPlane := by trigSimp [logArg, eval, hn] at hcut; exact hcut
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero logPos)).2
  have hlnOk : Calc.complex.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℂ) : Interp.complex.fnDefined .sinh x := trivial
  have coshDef (x : ℂ) : Interp.complex.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi678r13Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r13Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [rubi678r13Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, d]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply consecutive
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := consecutive_deriv t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight ⊢
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem rubi678r14Nondeg_complex_onBranch : OnLogBranch rubi678r14Nondeg := by
  refine onBranch _ ?_
  intro env hc t hcut hF
  rcases hm : Interp.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi678r14Nondeg, Defined, eval, hm] at h
  have em := (Interp.complex.toInt?_eq _ _).mp hm
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi678r14Nondeg, Defined, eval, hn] at h
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  have intN3 : Interp.complex.toInt? (-3:ℂ) = some (-3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.complex.toInt? (-2:ℂ) = some (-2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.complex.toInt? (-1:ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.complex.toInt? (0:ℂ) = some (0) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.complex.toInt? (1:ℂ) = some (1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.complex.toInt? (2:ℂ) = some (2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.complex.toInt? (3:ℂ) = some (3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.complex.toInt? (4:ℂ) = some (4) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.complex.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.complex.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.complex.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi678r14Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi678r14Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have hd := hF.self_of_nhds
  trigSimp [rubi678r14Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : env "c"*t^n ∈ Complex.slitPlane := by trigSimp [logArg, eval, hn] at hcut; exact hcut
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero logPos)).2
  have hlnOk : Calc.complex.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℂ) : Interp.complex.fnDefined .sinh x := trivial
  have coshDef (x : ℂ) : Interp.complex.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi678r14Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi678r14Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [rubi678r14Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, d]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply consecutive
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := consecutive_deriv t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight ⊢
    field_simp
    grobner

end

end OSR.Toolkit
