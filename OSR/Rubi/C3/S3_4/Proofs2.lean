module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp37LogBoundary
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3.Lemmas
public import OSR.Rubi.C3.S3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec2
public import OSR.Toolkit.IntegrationRec300
public import OSR.Toolkit.IntegrationRec7
public import OSR.Toolkit.LocalSimp.Lp37LogSetC
public import OSR.Toolkit.LocalSimp.Lp38CMatch
public import OSR.Toolkit.LocalSimp.Lp38CZeroBin
public import OSR.Toolkit.Lp38CBase
public import OSR.Toolkit.Lp62Cx31
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_4

section
attribute [local simp] _root_.OSR.Toolkit.lp37LogSetC_readP2 _root_.OSR.Toolkit.lp37LogSetC_readP1 _root_.OSR.Toolkit.lp37LogSetC_readP0 _root_.OSR.Toolkit.lp37LogSetC_readM2 _root_.OSR.Toolkit.lp37LogSetC_readM1
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

def s12 (s : String) : ℂ := if s="f" ∨ s="q" ∨ s="d" ∨ s="c" ∨ s="p" ∨ s="n" ∨ s="a" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ log(f x^q)^m (a + b log(c (d + e x^n)^p))/x, when q (m + 1) ≠ 0 and p ≠ 0 -/
def rule37_logPowerLogBinomialOverXNondegenerate : CRule where
  id := "integration.log_power_log_binomial_over_x_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "q"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9302
  description := "∫ log(f x^q)^m (a + b log(c (d + e x^n)^p))/x, when q (m + 1) ≠ 0 and p ≠ 0"
  provenance := S3.Helpers.integrationRec112_migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:27" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#27"

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37LogSetC_readP2 _root_.OSR.Toolkit.lp37LogSetC_readP1 _root_.OSR.Toolkit.lp37LogSetC_readP0 _root_.OSR.Toolkit.lp37LogSetC_readM2 _root_.OSR.Toolkit.lp37LogSetC_readM1
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rule37_logPowerLogBinomialOverXNondegenerate_counterexample_complex : ¬ rule37_logPowerLogBinomialOverXNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rule37_logPowerLogBinomialOverXNondegenerate.conditions, g.Holds Interp.complex s12 := by
    norm_num [rule37_logPowerLogBinomialOverXNondegenerate, s12, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s12 "x" w) rule37_logPowerLogBinomialOverXNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rule37_logPowerLogBinomialOverXNondegenerate, s12, Defined, eval, Interp.complex, hw]
  apply badRec rule37_logPowerLogBinomialOverXNondegenerate rfl s12 _ cs dom
  · intro k hc
    norm_num [rule37_logPowerLogBinomialOverXNondegenerate, s12,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.2
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rule37_logPowerLogBinomialOverXNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.lp38CMatch_readTwo _root_.OSR.Toolkit.lp38CMatch_readM1
open OSR OSR.Calculus Filter Topology

def ratio : Expr := Toolkit.lp38CBase_mul (Toolkit.lp38CBase_mul (Toolkit.lp38CBase_v "c") (.pow (Toolkit.lp38CBase_v "e") (Toolkit.lp38CBase_v "p"))) (.pow (Toolkit.lp38CBase_v "f") (.int (-1)))

/-- Principal-log equality using the existing complex vocabulary. Both arguments lie
on the negative ray precisely when the original ratio is strictly positive real. -/
def positiveReal (r : Expr) : Cond := .eq
  (Toolkit.lp38CBase_add (.app1 .ln (Toolkit.lp38CBase_mul (.int (-1)) r)) (.app1 .ln (Toolkit.lp38CBase_mul (.int (-1)) (.pow r (.int (-1))))))
  (Toolkit.lp38CBase_mul (.int 2) (.app1 .ln (.int (-1))))

def matched : List Cond := [Toolkit.eq0 (Toolkit.lp38CBase_add (Toolkit.lp38CBase_v "a") (Toolkit.lp38CBase_mul (Toolkit.lp38CBase_v "b") (.app1 .ln ratio))),Toolkit.z "d",.eq (Toolkit.lp38CBase_v "m") (.int (-2)),
  .eq (Toolkit.lp38CBase_v "q") (Toolkit.lp38CBase_mul (Toolkit.lp38CBase_v "n") (Toolkit.lp38CBase_v "p")), positiveReal ratio]

end

section
open OSR OSR.Calculus Filter Topology

def logPowLogBinOverXNondegBranch : CRule :=
  Toolkit.restrict rule37_logPowerLogBinomialOverXNondegenerate "_cancelling_log_factors" (Toolkit.either Toolkit.zeroBinomial matched)

end

section
attribute [local simp] _root_.OSR.Toolkit.lp38CMatch_readTwo _root_.OSR.Toolkit.lp38CMatch_readM1
open OSR OSR.Calculus Filter Topology

theorem positiveReal_iff (r : ℂ) : Complex.log (-r) + Complex.log (-(r⁻¹)) = 2*Complex.log (-1) ↔
    ∃ y : ℝ, 0 < y ∧ r=y := by
  constructor
  · intro h
    have hi : (-r).arg + (-(r⁻¹)).arg = Real.pi + Real.pi := by
      simpa only [two_mul,Complex.add_im,Complex.log_im,Complex.arg_neg_one] using congrArg Complex.im h
    have eq : (-r).arg = Real.pi := by linarith [Complex.arg_le_pi (-r),Complex.arg_le_pi (-(r⁻¹))]
    obtain ⟨neg,real⟩ := Complex.arg_eq_pi_iff.mp eq
    refine ⟨r.re,by simpa using neg,?_⟩
    apply Complex.ext <;> simp_all
  · rintro ⟨y,hy,rfl⟩
    have logNeg (x : ℝ) (hx : 0 < x) : Complex.log (-(x:ℂ)) = (Real.log x:ℂ)+Complex.log (-1) := by
      simpa using (Complex.log_ofReal_mul (x := -1) hx (by norm_num))
    rw [← Complex.ofReal_inv,logNeg _ hy,logNeg _ (inv_pos.mpr hy),Real.log_inv,Complex.ofReal_neg]; ring

def logPowLogBinOverXNondegMatched := Toolkit.restrict rule37_logPowerLogBinomialOverXNondegenerate "_matched_log_terms" matched

end

section
attribute [local simp] _root_.OSR.Toolkit.lp38CMatch_readTwo _root_.OSR.Toolkit.lp38CMatch_readM1
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem logPowLogBinOverXNondegMatched_complex : logPowLogBinOverXNondegMatched.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" logPowLogBinOverXNondegMatched.conditions rule37_logPowerLogBinomialOverXNondegenerate.body rule37_logPowerLogBinomialOverXNondegenerate.result rule37_logPowerLogBinomialOverXNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.All env matched := Toolkit.extra gs
  have old : Toolkit.All env rule37_logPowerLogBinomialOverXNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq] at hh
  have cq := (intValue?_eq _ _).1 hq
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp] at hh
  have cp := (intValue?_eq _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [rule37_logPowerLogBinomialOverXNondegenerate])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) rule37_logPowerLogBinomialOverXNondegenerate.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have g1 := old _ (show rule37_logPowerLogBinomialOverXNondegenerate.conditions[1]! ∈ rule37_logPowerLogBinomialOverXNondegenerate.conditions by simp [rule37_logPowerLogBinomialOverXNondegenerate])
  simpl [rule37_logPowerLogBinomialOverXNondegenerate,Cond.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule37_logPowerLogBinomialOverXNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,recEnv,dd,g1] at hv ⊢
    all_goals grind
  · have ga := guard _ (show (matched[0]!) ∈ matched by simp [matched])
    have gd := guard _ (show (matched[1]!) ∈ matched by simp [matched])
    have gm := guard _ (show (matched[2]!) ∈ matched by simp [matched])
    have gq := guard _ (show (matched[3]!) ∈ matched by simp [matched])
    have gf := guard _ (show (matched[4]!) ∈ matched by simp [matched])
    simpl [matched,Cond.Holds,Defined,eval,Interp.complex,hp] at gd gm gq
    let ρ := env "c"*(env "e")^jp*(env "f")⁻¹
    have G : env "a"+env "b"*Complex.log ρ=0 := by
      simpl [matched,ratio,Toolkit.eq0,Toolkit.lp38CBase_add,Toolkit.lp38CBase_mul,Toolkit.lp38CBase_v,Cond.Holds,Defined,eval,Interp.complex,hp,ρ] at ga ⊢
      tauto
    have positive : ∃ r : ℝ, 0 < r ∧ ρ=r := by
      apply (positiveReal_iff ρ).mp
      simpl [matched,positiveReal,ratio,Toolkit.eq0,Toolkit.lp38CBase_add,Toolkit.lp38CBase_mul,Toolkit.lp38CBase_v,Cond.Holds,Defined,eval,Interp.complex,hp,ρ] at gf ⊢
      tauto
    obtain ⟨r,rpos,hr⟩ := positive
    have nf : env "f" ≠ 0 := by intro hf; simp [ρ,hf] at hr; exact (show (r:ℂ) ≠ 0 by exact_mod_cast rpos.ne') hr.symm
    have jm0 : jm = -2 := by exact_mod_cast cm.symm.trans gm
    have jq0 : jq=jn*jp := by exact_mod_cast (show (jq:ℂ) = (jn:ℂ)*(jp:ℂ) by rw [←cq,←cn,←cp,gq])
    have args (w : ℂ) : env "c"*(env "d"+env "e"*w^jn)^jp = (r:ℂ)*(env "f"*w^jq) := by
      rw [← hr,gd,zero_add,mul_zpow,← zpow_mul,jq0]; dsimp [ρ]; field_simp [nf]
    have factors (w : ℂ) (nz : w ≠ 0) : env "a"+env "b"*Complex.log (env "c"*(env "d"+env "e"*w^jn)^jp) = env "b"*Complex.log (env "f"*w^jq) := by
      rw [args,Complex.log_ofReal_mul rpos (mul_ne_zero nf (zpow_ne_zero _ nz))]
      rw [hr,← Complex.ofReal_log rpos.le] at G
      linear_combination G
    let L (w : ℂ) := Complex.log (env "f"*w^jq)
    have nz (w : ℂ) (hw : Defined Interp.complex (Function.update env "x" w) rule37_logPowerLogBinomialOverXNondegenerate.body) : w ≠ 0 ∧ L w ≠ 0 := by
      simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp,jm0,L] at hw ⊢
      tauto
    obtain ⟨nt,nL⟩ := nz t source.self_of_nhds
    have ne : env "e" ≠ 0 := by have dd := denom t source.self_of_nhds; intro ze; simp [ze,gd] at dd
    have q0 : env "q" ≠ 0 := by tauto
    let K := env "b"*env "e"
    have Kp : -1*env "b"*env "e"*env "n"*env "p"*(env "q"*(env "m"+1))⁻¹ = K := by
      dsimp [K]; rw [gm]; norm_num; rw [gq] at q0 ⊢; field_simp [left_ne_zero_of_mul q0,right_ne_zero_of_mul q0]
    have h := slopes _ (show rule37_logPowerLogBinomialOverXNondegenerate.integrals[0]! ∈ rule37_logPowerLogBinomialOverXNondegenerate.integrals by simp [rule37_logPowerLogBinomialOverXNondegenerate])
    have H : HasDerivAt (Φ "I1") (t^(jn-1)*(L t)⁻¹*(env "e"*t^jn)⁻¹) t := by
      simpa [rule37_logPowerLogBinomialOverXNondegenerate,eval,Interp.complex,hq,hn,nextm,nextn,L,jm0,gd] using h
    let C := env "b"*(env "q"*(env "m"+1))⁻¹
    apply ((H.const_mul K).const_add C).congr_deriv _ |>.congr_of_eventuallyEq
    · filter_upwards [source] with w hw
      have n := (nz w hw).2
      change eval Interp.complex (recEnv env (rule37_logPowerLogBinomialOverXNondegenerate.integrals.map Prod.fst) Φ "x" w) rule37_logPowerLogBinomialOverXNondegenerate.result = _
      simpl [rule37_logPowerLogBinomialOverXNondegenerate,eval,Interp.complex,hq,hn,hp,nextm,recEnv,jm0,factors w (nz w hw).1]
      change (L w)⁻¹*(env "b"*L w)*((env "m"+1)⁻¹*(env "q")⁻¹) + _ = _
      rw [show (L w)⁻¹*(env "b"*L w)=env "b" by field_simp]
      dsimp [C]; simp only [mul_inv_rev] at Kp ⊢
      linear_combination Φ "I1" w * Kp
    · simpl [rule37_logPowerLogBinomialOverXNondegenerate,eval,Interp.complex,hm,hq,hn,hp,factors t nt,jm0]
      change K*(t^(jn-1)*(L t)⁻¹*((t^jn)⁻¹*(env "e")⁻¹)) = ((L t)^2)⁻¹*(env "b"*L t)*t⁻¹
      rw [zpow_sub_one₀ nt]
      dsimp [K]; field_simp [nL,nt,ne,zpow_ne_zero _ nt]

end

section
attribute [local simp] _root_.OSR.Toolkit.lp38CZeroBin_readTwo _root_.OSR.Toolkit.lp38CZeroBin_readM1
open OSR OSR.Calculus Filter Topology

def logPowLogBinOverXNondegRestricted := Toolkit.restrict rule37_logPowerLogBinomialOverXNondegenerate "_zero_log_factor" Toolkit.zeroBinomial

end

section
attribute [local simp] _root_.OSR.Toolkit.lp38CZeroBin_readTwo _root_.OSR.Toolkit.lp38CZeroBin_readM1
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem logPowLogBinOverXNondegRestricted_complex : logPowLogBinOverXNondegRestricted.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" logPowLogBinOverXNondegRestricted.conditions rule37_logPowerLogBinomialOverXNondegenerate.body rule37_logPowerLogBinomialOverXNondegenerate.result rule37_logPowerLogBinomialOverXNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.All env Toolkit.zeroBinomial := Toolkit.extra gs
  have old : Toolkit.All env rule37_logPowerLogBinomialOverXNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq] at hh
  have cq := (intValue?_eq _ _).1 hq
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp] at hh
  have cp := (intValue?_eq _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [rule37_logPowerLogBinomialOverXNondegenerate])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) rule37_logPowerLogBinomialOverXNondegenerate.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have g1 := old _ (show rule37_logPowerLogBinomialOverXNondegenerate.conditions[1]! ∈ rule37_logPowerLogBinomialOverXNondegenerate.conditions by simp [rule37_logPowerLogBinomialOverXNondegenerate])
  simpl [rule37_logPowerLogBinomialOverXNondegenerate,Cond.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule37_logPowerLogBinomialOverXNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,recEnv,dd,g1] at hv ⊢
    all_goals grind
  · have choice := Toolkit.either_iff.mp guard
    simp only [Toolkit.All,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at choice
    simpl [Toolkit.lp38CBase_v,Toolkit.lp38CBase_add,Toolkit.lp38CBase_mul,Toolkit.z,Toolkit.eq0,Toolkit.constFactor,Cond.Holds,Defined,eval,hm,hq,hn,hp,nextm,nextn] at choice
    simpl [rule37_logPowerLogBinomialOverXNondegenerate,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,recEnv]
    rcases choice with h | h
    · rcases h with ⟨ha,hb⟩; simp [ha,hb,hasDerivAt_const]
    · obtain ⟨h0,h⟩ := h
      have zero : env "a"+env "b"*Complex.log (env "c"*(env "d"+env "e")^jp)=0 := by
        simpa [Interp.complex,hp] using h.2
      rcases h0 with he|nj
      · simp [he] at zero
        simp [he,zero,hasDerivAt_const]
      · have j0 : jn=0 := by exact_mod_cast (cn.symm.trans nj)
        simp [j0,nj,zero,hasDerivAt_const]

end

section
open OSR OSR.Calculus Filter Topology

/-- `S3_4.rule37_logPowerLogBinomialOverXNondegenerateCancellingLogFactors`, stated through its shared definition. -/
def rule37_logPowerLogBinomialOverXNondegenerateCancellingLogFactors : CRule := logPowLogBinOverXNondegBranch

theorem rule37_logPowerLogBinomialOverXNondegenerateCancellingLogFactors_complex : rule37_logPowerLogBinomialOverXNondegenerateCancellingLogFactors.Holds .complex := by
  show logPowLogBinOverXNondegBranch.Holds .complex
  intro env gs t source
  have h : Toolkit.All env (Toolkit.either Toolkit.zeroBinomial matched) := Toolkit.extra gs
  have old : Toolkit.All env rule37_logPowerLogBinomialOverXNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases Toolkit.either_iff.mp h with h0|hm
  · apply logPowLogBinOverXNondegRestricted_complex env _ t source
    exact fun c hc => (List.mem_append.mp hc).elim (old c) (h0 c)
  · apply logPowLogBinOverXNondegMatched_complex env _ t source
    exact fun c hc => (List.mem_append.mp hc).elim (old c) (hm c)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx31.rubi34r28_counterexample_complex). -/
theorem rule39_counterexample_complex : ¬ rule39.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" rule39.conditions rule39.body rule39.result rule39.integrals rule39.substs
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivSubstHolds_result (fun s => if s = "c" then (1 : ℂ) else if s = "f" then ((-1 : ℂ) / 2) else if s = "q" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" then (1 : ℂ) else if s = "f" then ((-1 : ℂ) / 2) else if s = "q" then (1 : ℂ) else 0) (1 : ℂ) rule39.body (by simp [rule39, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule39, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule39.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" then (1 : ℂ) else if s = "f" then ((-1 : ℂ) / 2) else if s = "q" then (1 : ℂ) else 0) "x"
      (substAt Interp.complex (fun s => if s = "c" then (1 : ℂ) else if s = "f" then ((-1 : ℂ) / 2) else if s = "q" then (1 : ℂ) else 0) rule39.substs "x" h (1 : ℂ))))).getD 0)) ?_ ?_
  · simp [rule39, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule39, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, substEnv, substAt, List.lookup] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule37_logPowerLogBinomialOverXNondegenerate_real : rule37_logPowerLogBinomialOverXNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule37_logPowerLogBinomialOverXNondegenerate.conditions rule37_logPowerLogBinomialOverXNondegenerate.body rule37_logPowerLogBinomialOverXNondegenerate.result rule37_logPowerLogBinomialOverXNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), Interp.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : Interp.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule37_logPowerLogBinomialOverXNondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hp0 : env "p" ≠ 0 := by have h := hc (.ne (.var "p") (.int 0)) (by simp [rule37_logPowerLogBinomialOverXNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_logPowerLogBinomialOverXNondegenerate, Defined, eval, Interp.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_q : intValue? (env "q") with _ | jq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_logPowerLogBinomialOverXNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (jq : ℝ) := (intValue?_eq _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | jn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_logPowerLogBinomialOverXNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_q, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (jn : ℝ) := (intValue?_eq _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | jp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_logPowerLogBinomialOverXNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_q, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (jp : ℝ) := (intValue?_eq _ _).1 hk_p
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have en1 : intValue? (env "n" + -1 * 1) = some (jn - 1) := (intValue?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have en1' : intValue? (env "n" + -1) = some (jn - 1) := (intValue?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hjp0 : jp ≠ 0 := by intro h; apply hp0; rw [h_p, h]; simp
  have hEne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w ^ jn) ^ jp → (env "d" + env "e" * w ^ jn) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow jp hjp0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule37_logPowerLogBinomialOverXNondegenerate.body →
      0 < env "f" * w ^ jq ∧ (k < 0 → Real.log (env "f" * w ^ jq) ≠ 0) ∧ 0 < env "c" * (env "d" + env "e" * w ^ jn) ^ jp ∧ w ≠ 0 := by
    intro w h
    simp [rule37_logPowerLogBinomialOverXNondegenerate, Defined, eval, Interp.real, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero] at h
    first | tauto | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37_logPowerLogBinomialOverXNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [Defined, eval, Interp.real, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero, h1, h4, hEne w h3]
    first | done | exact fun h => h2 (by omega) | exact ⟨fun _ => h4, fun h => h2 (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [rule37_logPowerLogBinomialOverXNondegenerate, Defined, eval, Interp.real, recEnv, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero, h1, h3, h4, hA0]
    first | done | exact fun h => h2 (by omega) | exact ⟨fun h => h2 (by omega), fun _ => h4⟩ | exact ⟨fun h => h2 (by omega), fun _ => hEne w h3⟩ | (trace_state; sorry)
  · simp only [rule37_logPowerLogBinomialOverXNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hL0', hp2', ht0⟩ := hBody t hF.self_of_nhds
    have hE0 := hEne t hp2'
    have hL1 : Real.log (env "f" * t ^ jq) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (hL0' (by omega))
      · exact Or.inr (by omega)
    have hL0 : Real.log (env "f" * t ^ jq) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hL0' h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (jn - 1) * Real.log (env "f" * t ^ jq) ^ (k + 1) * (env "d" + env "e" * t ^ jn)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero]
    have hEF : eval Interp.real (Function.update env "x" t) rule37_logPowerLogBinomialOverXNondegenerate.body = Real.log (env "f" * t ^ jq) ^ k * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t ^ jn) ^ jp)) * t⁻¹ := by
      simp [rule37_logPowerLogBinomialOverXNondegenerate, eval, Interp.real, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval Interp.real (recEnv env (rule37_logPowerLogBinomialOverXNondegenerate.integrals.map (·.1)) Φ "x" w) rule37_logPowerLogBinomialOverXNondegenerate.result) =
        fun w => (((Real.log (env "f" * w ^ jq) ^ (k + 1) * (env "a" + (env "b" * Real.log (env "c" * (env "d" + (env "e" * w ^ jn)) ^ jp)))) * (env "q" * (env "m" + 1))⁻¹) + (((((((-1) * env "b") * env "e") * env "n") * env "p") * (env "q" * (env "m" + 1))⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rule37_logPowerLogBinomialOverXNondegenerate, eval, Interp.real, recEnv, hk_m, hk_q, hk_n, hk_p, em1, en1, en1', hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hL1d := Toolkit.hasDerivAt_log_monomial (env "f") t jq hp1'
    have hEd : HasDerivAt (fun w => (env "d" + env "e" * w ^ jn)) (env "e" * ((jn : ℝ) * t ^ (jn - 1))) t :=
      ((hasDerivAt_zpow jn t (Or.inl ht0)).const_mul _).const_add _
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t ^ jn) jp hp2').comp t hEd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hL1p := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hL1) hL1d
    refine (((hL1p.mul hΛ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [S3.integrationRec112_zpow_succ_of _ _ hL0, zpow_sub_one₀ ht0]
    generalize Real.log (env "f" * t ^ jq) ^ k = Lk
    generalize Real.log (env "f" * t ^ jq) = L1
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t ^ jn) ^ jp)) = Lm
    simp only [div_eq_mul_inv]
    generalize hEe : (env "d" + env "e" * t ^ jn) = E at hE0 ⊢
    simp only [h_m, h_q, h_n, h_p] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus

/-- integration.log_power_log_binomial_over_x_nondegenerate_cancelling_log_factors over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule37_logPowerLogBinomialOverXNondegenerateCancellingLogFactors_real : rule37_logPowerLogBinomialOverXNondegenerateCancellingLogFactors.Holds .real := by
  show logPowLogBinOverXNondegBranch.Holds .real
  show AntiderivRecHolds Interp.real "x" logPowLogBinOverXNondegBranch.conditions logPowLogBinOverXNondegBranch.body logPowLogBinOverXNondegBranch.result logPowLogBinOverXNondegBranch.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" rule37_logPowerLogBinomialOverXNondegenerate.conditions rule37_logPowerLogBinomialOverXNondegenerate.body rule37_logPowerLogBinomialOverXNondegenerate.result rule37_logPowerLogBinomialOverXNondegenerate.integrals from rule37_logPowerLogBinomialOverXNondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_4_r28 with non-degeneracy conditions (numerically checked) -/
def rule39_nondegenerate : CRule where
  id := "integration.rubi_3_4_r28_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")))) (.var "p")))))) (.var "q"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "g") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))]
  substs := [("I1", (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .or (.eq (.var "q") (.int 1)) (.int (.var "n")),
    .ne (.var "g") (.int 0)]
  priority := 19002
  description := "RUBI 3.4 #28"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:28" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#28"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1, f = -1/2, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi34r28_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule39_counterexample_real : ¬ rule39.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule39.conditions rule39.body rule39.result rule39.integrals rule39.substs
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivSubstHolds_result (fun s => if s = "c" then (1 : ℝ) else if s = "f" then ((-1 : ℝ) / 2) else if s = "q" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule39, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule39, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule39.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then (1 : ℝ) else if s = "f" then ((-1 : ℝ) / 2) else if s = "q" then (1 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "c" then (1 : ℝ) else if s = "f" then ((-1 : ℝ) / 2) else if s = "q" then (1 : ℝ) else 0) rule39.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule39, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule39, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Counterexample** to `rule37_logPowerLogBinomialOverX`: at c = f = 1 and the other metavariables 0 the condition m ≠ -1 holds and the integrand is defined near x = 1, but (q (m + 1))^(-1) is not. -/
theorem logPowLogBinOverX_not (I : Interp 𝕜) (h1 : I.lnDefined 1) :
    ¬ AntiderivRecHolds I "x" rule37_logPowerLogBinomialOverX.conditions rule37_logPowerLogBinomialOverX.body rule37_logPowerLogBinomialOverX.result rule37_logPowerLogBinomialOverX.integrals := by
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "f" then 1 else 0) 1 (by simp [rule37_logPowerLogBinomialOverX, Cond.Holds, Defined, eval, Toolkit.integrationRec2_toInt?_zero, Toolkit.integrationRec2_toInt?_one, Toolkit.integrationRec2_toInt?_two, Toolkit.integrationRec2_toInt?_neg_one, h1]) (by filter_upwards [eventually_ne_nhds (one_ne_zero (α := 𝕜))] with w hw; simp [rule37_logPowerLogBinomialOverX, Defined, eval, Toolkit.integrationRec2_toInt?_zero, Toolkit.integrationRec2_toInt?_one, Toolkit.integrationRec2_toInt?_two, Toolkit.integrationRec2_toInt?_neg_one, h1, hw])
    (fun _ w => w * eval I (Function.update (fun s => if s = "c" ∨ s = "f" then 1 else 0) "x" 1) (rule37_logPowerLogBinomialOverX.integrals.head!.2)) ?_ ?_
  · simp only [rule37_logPowerLogBinomialOverX, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact hasDerivAt_mul_const _
  · intro h
    simp only [rule37_logPowerLogBinomialOverX, Defined, eval, Interp.toInt?_cast] at h
    simp [recEnv, Toolkit.integrationRec2_toInt?_zero, Toolkit.integrationRec2_toInt?_one, Toolkit.integrationRec2_toInt?_two, Toolkit.integrationRec2_toInt?_neg_one, h1] at h

/-- counterexample: at c = f = 1 and the other metavariables 0 the condition m ≠ -1 holds and the integrand is defined near x = 1, but (q (m + 1))^(-1) is not (Lean theorems logPowLogBinOverX_counterexample_real and logPowLogBinOverX_counterexample_complex). The rule needs q ≠ 0, which this migration does not add. -/
theorem rule37_logPowerLogBinomialOverX_counterexample_real : ¬ rule37_logPowerLogBinomialOverX.Holds .real :=
  logPowLogBinOverX_not Interp.real (show (0 : ℝ) < 1 from one_pos)

/-- counterexample: at c = f = 1 and the other metavariables 0 the condition m ≠ -1 holds and the integrand is defined near x = 1, but (q (m + 1))^(-1) is not (Lean theorems logPowLogBinOverX_counterexample_real and logPowLogBinOverX_counterexample_complex). The rule needs q ≠ 0, which this migration does not add. -/
theorem rule37_logPowerLogBinomialOverX_counterexample_complex : ¬ rule37_logPowerLogBinomialOverX.Holds .complex :=
  logPowLogBinOverX_not Interp.complex (show (1 : ℂ) ≠ 0 from one_ne_zero)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- RUBI 3.4 #28: `x ↦ f + g x`. -/
theorem rubi34r28Nondeg_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule39_nondegenerate.conditions rule39_nondegenerate.body rule39_nondegenerate.result rule39_nondegenerate.integrals
      rule39_nondegenerate.substs :=
  Toolkit.antiderivSubst_affine (I := I) (rule39_nondegenerate.integrals.head!.2) (c := "f") (d := "g")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Cond.Holds, Defined, eval] using hcs (.ne (.var "g") (.int 0)) (by simp [rule39_nondegenerate]))

theorem rule39_nondegenerate_real : rule39_nondegenerate.Holds .real := rubi34r28Nondeg_holds Interp.real

theorem rule39_nondegenerate_complex : rule39_nondegenerate.Holds .complex := rubi34r28Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.4 #20: rewriting as the same integral. -/
theorem rubi34r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions
      rule28.body rule28.result
      rule28.integrals := by
  intro env _ t hF
  simp [rule28, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule28_fractional_real : rule28.HoldsF .real :=
  rubi34r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  rubi34r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #23: rewriting as another integral. -/
theorem rubi34r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, hi4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * P.pow t n) p)) q = W1 at *
  generalize I.ln (c * P.pow (d + e * P.pow t n) p) = ln1 at *
  generalize P.pow (f + g * P.pow t s) r = W2 at *
  generalize P.pow (d + e * P.pow t n) p = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t s = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz3 : f + g * W5 = z3 at *
  generalize hz5 : d + e * W6 = z5 at *
  generalize hz7 : a + b * ln1 = z7 at *
  field_simp

theorem rule31_fractional_real : rule31.HoldsF .real :=
  rubi34r23_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 3.4 #25: rewriting as the same integral. -/
theorem rubi34r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions
      rule35.body rule35.result
      rule35.integrals := by
  intro env _ t hF
  simp [rule35, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r, env
    "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule35_fractional_real : rule35.HoldsF .real :=
  rubi34r25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
  rubi34r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #29: rewriting as the same integral. -/
theorem rubi34r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions
      rule40.body rule40.result
      rule40.integrals := by
  intro env _ t hF
  simp [rule40, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule40_fractional_real : rule40.HoldsF .real :=
  rubi34r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule40_fractional_complex : rule40.HoldsF .complex :=
  rubi34r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.4 #28: rewriting as another integral. -/
theorem rubi34r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule39_nondegenerate.conditions
      rule39_nondegenerate.body rule39_nondegenerate.result
      rule39_nondegenerate.integrals rule39_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule39_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined x n :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined (d + e * P.pow x n) p :=
    (((K.hasDerivAt_comp' (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (f + g * t), I.lnDefined (c * P.pow (d + e * P.pow x n) p) :=
    ((K.hasDerivAt_comp' (f := fun x => d + e * P.pow x n) hbb.self_of_nhds
      (((K.hasDerivAt_comp' (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) q
    :=
    (((chain (f := fun x => c * P.pow (d + e * P.pow x n) p) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp' (f := fun x => d + e * P.pow x n) hbb.self_of_nhds
      (((K.hasDerivAt_comp' (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => f + g * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * P.pow (f + g * t) n) p)) q = W1 at *
  generalize I.ln (c * P.pow (d + e * P.pow (f + g * t) n) p) = ln1 at *
  generalize P.pow (d + e * P.pow (f + g * t) n) p = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * W3 = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real :=
  rubi34r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

end

end OSR.Rubi.S3_4
