module

public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))

theorem next2HyperProofs_readCast (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl

theorem next2HyperProofs_readMinusOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem next2HyperProofs_readTwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem readSucc (k : ℤ) : intValue? ((k:ℝ)+1) = some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)

theorem next2HyperProofs_readPred (k : ℤ) : intValue? ((k:ℝ)+ -1) = some (k-1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readCast _root_.OSR.Toolkit.next2HyperProofs_readMinusOne _root_.OSR.Toolkit.next2HyperProofs_readTwo _root_.OSR.Toolkit.readSucc _root_.OSR.Toolkit.next2HyperProofs_readPred

theorem next2HyperProofs_readM2 (k : ℤ) : intValue? ((k:ℝ)+(-2)) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readCast _root_.OSR.Toolkit.next2HyperProofs_readMinusOne _root_.OSR.Toolkit.next2HyperProofs_readTwo _root_.OSR.Toolkit.readSucc _root_.OSR.Toolkit.next2HyperProofs_readPred
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readM2

theorem next2HyperProofs_readP2 (k : ℤ) : intValue? ((k:ℝ)+(2)) = some (k+(2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readCast _root_.OSR.Toolkit.next2HyperProofs_readMinusOne _root_.OSR.Toolkit.next2HyperProofs_readTwo _root_.OSR.Toolkit.readSucc _root_.OSR.Toolkit.next2HyperProofs_readPred
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readM2
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readP2

theorem readPredminus (k : ℤ) : intValue? ((k:ℝ)+(-1) + -1) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readCast _root_.OSR.Toolkit.next2HyperProofs_readMinusOne _root_.OSR.Toolkit.next2HyperProofs_readTwo _root_.OSR.Toolkit.readSucc _root_.OSR.Toolkit.next2HyperProofs_readPred
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readM2
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readP2
attribute [local simp] _root_.OSR.Toolkit.readPredminus

theorem readPredplus (k : ℤ) : intValue? ((k:ℝ)+(1) + -1) = some (k+(0)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readCast _root_.OSR.Toolkit.next2HyperProofs_readMinusOne _root_.OSR.Toolkit.next2HyperProofs_readTwo _root_.OSR.Toolkit.readSucc _root_.OSR.Toolkit.next2HyperProofs_readPred
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readM2
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readP2
attribute [local simp] _root_.OSR.Toolkit.readPredminus
attribute [local simp] _root_.OSR.Toolkit.readPredplus

theorem readPredtwo (k : ℤ) : intValue? ((k:ℝ)+(2) + -1) = some (k+(1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readCast _root_.OSR.Toolkit.next2HyperProofs_readMinusOne _root_.OSR.Toolkit.next2HyperProofs_readTwo _root_.OSR.Toolkit.readSucc _root_.OSR.Toolkit.next2HyperProofs_readPred
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readM2
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readP2
attribute [local simp] _root_.OSR.Toolkit.readPredminus
attribute [local simp] _root_.OSR.Toolkit.readPredplus
attribute [local simp] _root_.OSR.Toolkit.readPredtwo

theorem next2HyperProofs_readNegTwo : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem next2HyperProofs_readOne : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem readTwoPred : intValue? (2 + -1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.Next2 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readCast _root_.OSR.Toolkit.next2HyperProofs_readMinusOne _root_.OSR.Toolkit.next2HyperProofs_readTwo _root_.OSR.Toolkit.readSucc _root_.OSR.Toolkit.next2HyperProofs_readPred
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readM2
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readP2
attribute [local simp] _root_.OSR.Toolkit.readPredminus
attribute [local simp] _root_.OSR.Toolkit.readPredplus
attribute [local simp] _root_.OSR.Toolkit.readPredtwo
attribute [local simp] _root_.OSR.Toolkit.next2HyperProofs_readNegTwo _root_.OSR.Toolkit.next2HyperProofs_readOne _root_.OSR.Toolkit.readTwoPred

theorem zp {f : ℝ → ℝ} {t u : ℝ} (hf : HasDerivAt f u t) (j : ℤ)
    (h : j < 0 → f t ≠ 0) :
    HasDerivAt (fun w => (f w)^j) ((j:ℝ)*(f t)^(j-1)*u) t :=
  (hasDerivAt_zpow j _ (or_iff_not_imp_right.mpr fun hn => h (by omega))).comp t hf

theorem quad (d e t : ℝ) : HasDerivAt (fun w => d+e*w^2) (2*e*t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul e).const_add d).congr_deriv
  simp
  ring

theorem lin (d e t : ℝ) : HasDerivAt (fun w => d+e*w) e t := by
  simpa using ((hasDerivAt_id' t).const_mul e).const_add d

theorem smul (f t : ℝ) : HasDerivAt (fun w => f*w) f t := by
  simpa using (hasDerivAt_id' t).const_mul f

end

end OSR.Toolkit
