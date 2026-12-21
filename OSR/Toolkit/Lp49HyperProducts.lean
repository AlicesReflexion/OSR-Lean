module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted

abbrev lp49HyperProducts_v := Expr.var

abbrev lp49HyperProducts_pow := Expr.pow

abbrev lp49HyperProducts_mul := Expr.app2 .mul

abbrev lp49HyperProducts_add := Expr.app2 .add

abbrev sh := Expr.app1 .sinh

abbrev ch := Expr.app1 .cosh

abbrev equalArg := Cond.eq (lp49HyperProducts_v "w") (lp49HyperProducts_v "v")

abbrev joined (f : Expr → Expr) := lp49HyperProducts_mul (lp49HyperProducts_mul (lp49HyperProducts_v "u") (lp49HyperProducts_pow (f (lp49HyperProducts_v "v")) (lp49HyperProducts_v "p"))) (lp49HyperProducts_pow (f (lp49HyperProducts_v "w")) (lp49HyperProducts_v "q"))

abbrev merged (f : Expr → Expr) := lp49HyperProducts_mul (lp49HyperProducts_v "u") (lp49HyperProducts_pow (f (lp49HyperProducts_v "v")) (lp49HyperProducts_add (lp49HyperProducts_v "p") (lp49HyperProducts_v "q")))

abbrev lp49HyperProducts_coeff := lp49HyperProducts_mul (.int 1) (lp49HyperProducts_pow (lp49HyperProducts_pow (.int 2) (lp49HyperProducts_v "p")) (.int (-1)))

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

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]

/-- At each input point, negative powers require a nonzero base. -/
theorem merge_power (y : K) (p q : ℤ)
    (hp : p < 0 → y ≠ 0) (hq : q < 0 → y ≠ 0) :
    (p+q < 0 → y ≠ 0) ∧ y^p*y^q = y^(p+q) := by
  by_cases zero : y=0
  · have pn : 0≤p := by by_contra! h; exact hp h zero
    have qn : 0≤q := by by_contra! h; exact hq h zero
    refine ⟨by omega,?_⟩
    lift p to ℕ using pn with i
    lift q to ℕ using qn with j
    rw [← Nat.cast_add,zpow_natCast,zpow_natCast,zpow_natCast,_root_.pow_add]
  · exact ⟨fun _ => zero,(zpow_add₀ zero ..).symm⟩

theorem join_step (I : Interp K) (f : Expr → Expr) (fn : K → K) (dom : K → Prop)
    (val : ∀ (e : String → K) (a : Expr), eval I e (f a)=fn (eval I e a))
    (ok : ∀ (e : String → K) (a : Expr), Defined I e (f a) ↔ Defined I e a ∧ dom (eval I e a)) :
    WeightedStep I [equalArg] (joined f) (merged f) (.int 1) := by
  intro env guards z weight src
  have eq := guards equalArg (by simp)
  simp [Cond.Holds,Defined,eval] at eq
  rcases hp : I.toInt? (env "p") with _|p
  · simp [Defined,eval,weightedEnv,hp] at src
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,weightedEnv,hq] at src
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by
    rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 hq];simp)
  simp [Defined,eval,weightedEnv,ok,val,hp,hq,eq,and_assoc] at src
  obtain ⟨neg,law⟩ := merge_power (fn (env "v")) p q src.2.1 src.2.2.2
  simpa [Defined,eval,weightedEnv,ok,val,hp,hq,hs,eq,mul_assoc,law] using
    (show dom (env "v") ∧ (p+q<0 → fn (env "v")≠0) from ⟨src.1,neg⟩)

end

end OSR.Toolkit
