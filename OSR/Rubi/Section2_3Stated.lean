module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section2_1
public import OSR.Rubi.Stated.Section2_2
public import OSR.Rubi.Stated.Section2_3
public import OSR.Rubi.Stated.Section3_1_3
public import OSR.Rubi.Stated.Section3_1_4
public import OSR.Rubi.Stated.Section3_1_5
public import OSR.Rubi.Stated.Section3_2_1
public import OSR.Rubi.Stated.Section3_2_2
public import OSR.Rubi.Stated.Section3_2_3
public import OSR.Rubi.Stated.Section3_3
public import OSR.Rubi.Stated.Section3_4
public import OSR.Rubi.Stated.Section3_5

@[expose] public section

/-! # RUBI chapters 2 and 3: exponentials and logarithms, mechanically stated rules

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. -/

namespace OSR.Rubi.Section2_3Stated

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.1 #8: rewriting as the same integral. -/
private theorem rubi21r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_1.rubi21r8.conditions
      Rubi.Section2_1.rubi21r8.body Rubi.Section2_1.rubi21r8.result
      Rubi.Section2_1.rubi21r8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_1.rubi21r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi21r8_holdsF_real : Rubi.Section2_1.rubi21r8.HoldsF .real :=
  rubi21r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi21r8_holdsF_complex : Rubi.Section2_1.rubi21r8.HoldsF .complex :=
  rubi21r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.1 #12: rewriting as the same integral. -/
private theorem rubi21r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_1.rubi21r12.conditions
      Rubi.Section2_1.rubi21r12.body Rubi.Section2_1.rubi21r12.result
      Rubi.Section2_1.rubi21r12.integrals := by
  intro env _ t hF
  simp [Rubi.Section2_1.rubi21r12, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi21r12_holdsF_real : Rubi.Section2_1.rubi21r12.HoldsF .real :=
  rubi21r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi21r12_holdsF_complex : Rubi.Section2_1.rubi21r12.HoldsF .complex :=
  rubi21r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.2 #3: rewriting as the same integral. -/
private theorem rubi22r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_2.rubi22r3.conditions
      Rubi.Section2_2.rubi22r3.body Rubi.Section2_2.rubi22r3.result
      Rubi.Section2_2.rubi22r3.integrals := by
  intro env _ t hF
  simp [Rubi.Section2_2.rubi22r3, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi22r3_holdsF_real : Rubi.Section2_2.rubi22r3.HoldsF .real :=
  rubi22r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi22r3_holdsF_complex : Rubi.Section2_2.rubi22r3.HoldsF .complex :=
  rubi22r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #27: rewriting as the same integral. -/
private theorem rubi23r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r27.conditions
      Rubi.Section2_3.rubi23r27.body Rubi.Section2_3.rubi23r27.result
      Rubi.Section2_3.rubi23r27.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3.rubi23r27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi23r27_holdsF_real : Rubi.Section2_3.rubi23r27.HoldsF .real :=
  rubi23r27_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r27_holdsF_complex : Rubi.Section2_3.rubi23r27.HoldsF .complex :=
  rubi23r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #46: rewriting as the same integral. -/
private theorem rubi23r46_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r46.conditions
      Rubi.Section2_3.rubi23r46.body Rubi.Section2_3.rubi23r46.result
      Rubi.Section2_3.rubi23r46.integrals := by
  intro env _ t hF
  simp [Rubi.Section2_3.rubi23r46, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi23r46_holdsF_real : Rubi.Section2_3.rubi23r46.HoldsF .real :=
  rubi23r46_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r46_holdsF_complex : Rubi.Section2_3.rubi23r46.HoldsF .complex :=
  rubi23r46_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #50: rewriting as the same integral. -/
private theorem rubi23r50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r50.conditions
      Rubi.Section2_3.rubi23r50.body Rubi.Section2_3.rubi23r50.result
      Rubi.Section2_3.rubi23r50.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3.rubi23r50, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi23r50_holdsF_real : Rubi.Section2_3.rubi23r50.HoldsF .real :=
  rubi23r50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r50_holdsF_complex : Rubi.Section2_3.rubi23r50.HoldsF .complex :=
  rubi23r50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #55: rewriting as the same integral. -/
private theorem rubi23r55_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r55.conditions
      Rubi.Section2_3.rubi23r55.body Rubi.Section2_3.rubi23r55.result
      Rubi.Section2_3.rubi23r55.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3.rubi23r55, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "H" = H, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "p" = p, env
    "r" = r, env "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi23r55_holdsF_real : Rubi.Section2_3.rubi23r55.HoldsF .real :=
  rubi23r55_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r55_holdsF_complex : Rubi.Section2_3.rubi23r55.HoldsF .complex :=
  rubi23r55_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #62: rewriting as the same integral. -/
private theorem rubi23r62_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r62.conditions
      Rubi.Section2_3.rubi23r62.body Rubi.Section2_3.rubi23r62.result
      Rubi.Section2_3.rubi23r62.integrals := by
  intro env _ t hF
  simp [Rubi.Section2_3.rubi23r62, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "g" = g, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi23r62_holdsF_real : Rubi.Section2_3.rubi23r62.HoldsF .real :=
  rubi23r62_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r62_holdsF_complex : Rubi.Section2_3.rubi23r62.HoldsF .complex :=
  rubi23r62_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #63: rewriting as the same integral. -/
private theorem rubi23r63_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r63.conditions
      Rubi.Section2_3.rubi23r63.body Rubi.Section2_3.rubi23r63.result
      Rubi.Section2_3.rubi23r63.integrals := by
  intro env _ t hF
  simp [Rubi.Section2_3.rubi23r63, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi23r63_holdsF_real : Rubi.Section2_3.rubi23r63.HoldsF .real :=
  rubi23r63_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r63_holdsF_complex : Rubi.Section2_3.rubi23r63.HoldsF .complex :=
  rubi23r63_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 2.3 #67: splitting into two integrals. -/
private theorem rubi23r67_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r67.conditions
      Rubi.Section2_3.rubi23r67.body Rubi.Section2_3.rubi23r67.result
      Rubi.Section2_3.rubi23r67.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3.rubi23r67, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.exp x + P.pow x m) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => I.exp v + P.pow v m) hd1.self_of_nhds
    ((chain (f := fun v => v) (fc.exp _) (hasDerivAt_id' t)).fun_add
    (K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)))).mul_const
    _).fun_neg).fun_add h1).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.exp t + P.pow t m) (n + 1) = P.pow (I.exp t + P.pow t m) n *
    (I.exp t + P.pow t m) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.exp t + P.pow t m) (n + 1) = W1 at *
  generalize P.pow (I.exp t + P.pow t m) n = W2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t m = W4 at *
  have hex4 := fc.exp_ne t
  generalize I.exp t = ex1 at *
  generalize hz2 : ex1 + W4 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi23r67_holdsF_real : Rubi.Section2_3.rubi23r67.HoldsF .real :=
  rubi23r67_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi23r67_holdsF_complex : Rubi.Section2_3.rubi23r67.HoldsF .complex :=
  rubi23r67_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #72: rewriting as the same integral. -/
private theorem rubi23r72_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r72.conditions
      Rubi.Section2_3.rubi23r72.body Rubi.Section2_3.rubi23r72.result
      Rubi.Section2_3.rubi23r72.integrals := by
  intro env _ t hF
  simp [Rubi.Section2_3.rubi23r72, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi23r72_holdsF_real : Rubi.Section2_3.rubi23r72.HoldsF .real :=
  rubi23r72_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r72_holdsF_complex : Rubi.Section2_3.rubi23r72.HoldsF .complex :=
  rubi23r72_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #78: rewriting as the same integral. -/
private theorem rubi23r78_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r78.conditions
      Rubi.Section2_3.rubi23r78.body Rubi.Section2_3.rubi23r78.result
      Rubi.Section2_3.rubi23r78.integrals := by
  intro env _ t hF
  simp [Rubi.Section2_3.rubi23r78, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi23r78_holdsF_real : Rubi.Section2_3.rubi23r78.HoldsF .real :=
  rubi23r78_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r78_holdsF_complex : Rubi.Section2_3.rubi23r78.HoldsF .complex :=
  rubi23r78_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #88: rewriting as the same integral. -/
private theorem rubi23r88_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r88.conditions
      Rubi.Section2_3.rubi23r88.body Rubi.Section2_3.rubi23r88.result
      Rubi.Section2_3.rubi23r88.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3.rubi23r88, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi23r88_holdsF_real : Rubi.Section2_3.rubi23r88.HoldsF .real :=
  rubi23r88_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r88_holdsF_complex : Rubi.Section2_3.rubi23r88.HoldsF .complex :=
  rubi23r88_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #89: rewriting as the same integral. -/
private theorem rubi23r89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3.rubi23r89.conditions
      Rubi.Section2_3.rubi23r89.body Rubi.Section2_3.rubi23r89.result
      Rubi.Section2_3.rubi23r89.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3.rubi23r89, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi23r89_holdsF_real : Rubi.Section2_3.rubi23r89.HoldsF .real :=
  rubi23r89_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r89_holdsF_complex : Rubi.Section2_3.rubi23r89.HoldsF .complex :=
  rubi23r89_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 2.3 #6: closed form. -/
private theorem rubi23r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" Rubi.Section2_3.rubi23r6.conditions
      Rubi.Section2_3.rubi23r6.body Rubi.Section2_3.rubi23r6.result := by
  intro env hcs t hF
  simp [Rubi.Section2_3.rubi23r6, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ⟨hlf1, he2⟩, hn1⟩ := hcs
  have hv1 : e = -(-(f * h * (n + 1))) := by linear_combination he1
  subst hv1
  clear he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.ln (d * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.ln (d * v)) hd1.self_of_nhds
    (chain (f := fun v => d * v) (lc.ln _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.ln (d * t)) (n + 1) = P.pow (I.ln (d * t)) n * (I.ln (d * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 hp1
  generalize P.pow (I.ln (d * t)) (n + 1) = W1 at *
  generalize P.pow F (c * (a + b * t)) = W2 at *
  generalize P.pow (I.ln (d * t)) n = W3 at *
  generalize I.ln (d * t) = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi23r6_holdsF_real : Rubi.Section2_3.rubi23r6.HoldsF .real :=
  rubi23r6_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real

/-- 2.3 #7: closed form. -/
private theorem rubi23r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" Rubi.Section2_3.rubi23r7.conditions
      Rubi.Section2_3.rubi23r7.body Rubi.Section2_3.rubi23r7.result := by
  intro env hcs t hF
  simp [Rubi.Section2_3.rubi23r7, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ⟨hlf1, he2⟩, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.ln (d * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.ln (d * v)) hd2.self_of_nhds
    (chain (f := fun v => d * v) (lc.ln _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.ln (d * t)) (n + 1) = P.pow (I.ln (d * t)) n * (I.ln (d * t)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 hp1 hp2
  generalize P.pow (I.ln (d * t)) (n + 1) = W1 at *
  generalize P.pow F (c * (a + b * t)) = W2 at *
  generalize P.pow (I.ln (d * t)) n = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize I.ln (d * t) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi23r7_holdsF_real : Rubi.Section2_3.rubi23r7.HoldsF .real :=
  rubi23r7_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real

omit [CharZero 𝕜] in
/-- 3.1.3 #15: rewriting as the same integral. -/
private theorem rubi313r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_1_3.rubi313r15.conditions
      Rubi.Section3_1_3.rubi313r15.body Rubi.Section3_1_3.rubi313r15.result
      Rubi.Section3_1_3.rubi313r15.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_1_3.rubi313r15, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi313r15_holdsF_real : Rubi.Section3_1_3.rubi313r15.HoldsF .real :=
  rubi313r15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi313r15_holdsF_complex : Rubi.Section3_1_3.rubi313r15.HoldsF .complex :=
  rubi313r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.4 #20: rewriting as the same integral. -/
private theorem rubi314r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_1_4.rubi314r20.conditions
      Rubi.Section3_1_4.rubi314r20.body Rubi.Section3_1_4.rubi314r20.result
      Rubi.Section3_1_4.rubi314r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_1_4.rubi314r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi314r20_holdsF_real : Rubi.Section3_1_4.rubi314r20.HoldsF .real :=
  rubi314r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi314r20_holdsF_complex : Rubi.Section3_1_4.rubi314r20.HoldsF .complex :=
  rubi314r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #23: rewriting as the same integral. -/
private theorem rubi315r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_1_5.rubi315r23.conditions
      Rubi.Section3_1_5.rubi315r23.body Rubi.Section3_1_5.rubi315r23.result
      Rubi.Section3_1_5.rubi315r23.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_1_5.rubi315r23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi315r23_holdsF_real : Rubi.Section3_1_5.rubi315r23.HoldsF .real :=
  rubi315r23_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi315r23_holdsF_complex : Rubi.Section3_1_5.rubi315r23.HoldsF .complex :=
  rubi315r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #25: rewriting as the same integral. -/
private theorem rubi315r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_1_5.rubi315r25.conditions
      Rubi.Section3_1_5.rubi315r25.body Rubi.Section3_1_5.rubi315r25.result
      Rubi.Section3_1_5.rubi315r25.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_1_5.rubi315r25, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi315r25_holdsF_real : Rubi.Section3_1_5.rubi315r25.HoldsF .real :=
  rubi315r25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi315r25_holdsF_complex : Rubi.Section3_1_5.rubi315r25.HoldsF .complex :=
  rubi315r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #29: rewriting as the same integral. -/
private theorem rubi315r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_1_5.rubi315r29.conditions
      Rubi.Section3_1_5.rubi315r29.body Rubi.Section3_1_5.rubi315r29.result
      Rubi.Section3_1_5.rubi315r29.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_1_5.rubi315r29, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi315r29_holdsF_real : Rubi.Section3_1_5.rubi315r29.HoldsF .real :=
  rubi315r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi315r29_holdsF_complex : Rubi.Section3_1_5.rubi315r29.HoldsF .complex :=
  rubi315r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #30: rewriting as the same integral. -/
private theorem rubi315r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_1_5.rubi315r30.conditions
      Rubi.Section3_1_5.rubi315r30.body Rubi.Section3_1_5.rubi315r30.result
      Rubi.Section3_1_5.rubi315r30.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_1_5.rubi315r30, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi315r30_holdsF_real : Rubi.Section3_1_5.rubi315r30.HoldsF .real :=
  rubi315r30_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi315r30_holdsF_complex : Rubi.Section3_1_5.rubi315r30.HoldsF .complex :=
  rubi315r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #34: rewriting as the same integral. -/
private theorem rubi315r34_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_1_5.rubi315r34.conditions
      Rubi.Section3_1_5.rubi315r34.body Rubi.Section3_1_5.rubi315r34.result
      Rubi.Section3_1_5.rubi315r34.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_1_5.rubi315r34, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi315r34_holdsF_real : Rubi.Section3_1_5.rubi315r34.HoldsF .real :=
  rubi315r34_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi315r34_holdsF_complex : Rubi.Section3_1_5.rubi315r34.HoldsF .complex :=
  rubi315r34_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.2.1 #3: rewriting as the same integral. -/
private theorem rubi321r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_2_1.rubi321r3.conditions
      Rubi.Section3_2_1.rubi321r3.body Rubi.Section3_2_1.rubi321r3.result
      Rubi.Section3_2_1.rubi321r3.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_2_1.rubi321r3, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi321r3_holdsF_real : Rubi.Section3_2_1.rubi321r3.HoldsF .real :=
  rubi321r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi321r3_holdsF_complex : Rubi.Section3_2_1.rubi321r3.HoldsF .complex :=
  rubi321r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.2.1 #21: rewriting as the same integral. -/
private theorem rubi321r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_2_1.rubi321r21.conditions
      Rubi.Section3_2_1.rubi321r21.body Rubi.Section3_2_1.rubi321r21.result
      Rubi.Section3_2_1.rubi321r21.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_2_1.rubi321r21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi321r21_holdsF_real : Rubi.Section3_2_1.rubi321r21.HoldsF .real :=
  rubi321r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi321r21_holdsF_complex : Rubi.Section3_2_1.rubi321r21.HoldsF .complex :=
  rubi321r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.2.2 #11: rewriting as the same integral. -/
private theorem rubi322r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_2_2.rubi322r11.conditions
      Rubi.Section3_2_2.rubi322r11.body Rubi.Section3_2_2.rubi322r11.result
      Rubi.Section3_2_2.rubi322r11.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_2_2.rubi322r11, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi322r11_holdsF_real : Rubi.Section3_2_2.rubi322r11.HoldsF .real :=
  rubi322r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi322r11_holdsF_complex : Rubi.Section3_2_2.rubi322r11.HoldsF .complex :=
  rubi322r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.2.3 #10: rewriting as the same integral. -/
private theorem rubi323r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_2_3.rubi323r10.conditions
      Rubi.Section3_2_3.rubi323r10.body Rubi.Section3_2_3.rubi323r10.result
      Rubi.Section3_2_3.rubi323r10.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_2_3.rubi323r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "u" = u at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi323r10_holdsF_real : Rubi.Section3_2_3.rubi323r10.HoldsF .real :=
  rubi323r10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi323r10_holdsF_complex : Rubi.Section3_2_3.rubi323r10.HoldsF .complex :=
  rubi323r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.3 #11: rewriting as the same integral. -/
private theorem rubi33r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r11.conditions
      Rubi.Section3_3.rubi33r11.body Rubi.Section3_3.rubi33r11.result
      Rubi.Section3_3.rubi33r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_3.rubi33r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi33r11_holdsF_real : Rubi.Section3_3.rubi33r11.HoldsF .real :=
  rubi33r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi33r11_holdsF_complex : Rubi.Section3_3.rubi33r11.HoldsF .complex :=
  rubi33r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.3 #13: rewriting as the same integral. -/
private theorem rubi33r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r13.conditions
      Rubi.Section3_3.rubi33r13.body Rubi.Section3_3.rubi33r13.result
      Rubi.Section3_3.rubi33r13.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_3.rubi33r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi33r13_holdsF_real : Rubi.Section3_3.rubi33r13.HoldsF .real :=
  rubi33r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi33r13_holdsF_complex : Rubi.Section3_3.rubi33r13.HoldsF .complex :=
  rubi33r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.3 #18: rewriting as another integral. -/
private theorem rubi33r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r18.conditions
      Rubi.Section3_3.rubi33r18.body Rubi.Section3_3.rubi33r18.result
      Rubi.Section3_3.rubi33r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_3.rubi33r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hi2, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * P.pow t r) q = W2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow t r = W4 at *
  generalize hz2 : f + g * W4 = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp

theorem rubi33r18_holdsF_real : Rubi.Section3_3.rubi33r18.HoldsF .real :=
  rubi33r18_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 3.3 #19: rewriting as another integral. -/
private theorem rubi33r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r19.conditions
      Rubi.Section3_3.rubi33r19.body Rubi.Section3_3.rubi33r19.result
      Rubi.Section3_3.rubi33r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_3.rubi33r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hi1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize I.ln (c * (d + e * t)) = ln1 at *
  generalize P.pow t m = W1 at *
  generalize hz3 : f + g * t = z3 at *
  field_simp

theorem rubi33r19_holdsF_real : Rubi.Section3_3.rubi33r19.HoldsF .real :=
  rubi33r19_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 3.3 #23: rewriting as another integral. -/
private theorem rubi33r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r23.conditions
      Rubi.Section3_3.rubi33r23.body Rubi.Section3_3.rubi33r23.result
      Rubi.Section3_3.rubi33r23.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_3.rubi33r23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, hi2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * P.pow t r) q = W2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow (h * t) m = W4 at *
  generalize P.pow t r = W5 at *
  have hba_h : h ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : f + g * W5 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rubi33r23_holdsF_real : Rubi.Section3_3.rubi33r23.HoldsF .real :=
  rubi33r23_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 3.3 #28: rewriting as the same integral. -/
private theorem rubi33r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r28.conditions
      Rubi.Section3_3.rubi33r28.body Rubi.Section3_3.rubi33r28.result
      Rubi.Section3_3.rubi33r28.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_3.rubi33r28, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi33r28_holdsF_real : Rubi.Section3_3.rubi33r28.HoldsF .real :=
  rubi33r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi33r28_holdsF_complex : Rubi.Section3_3.rubi33r28.HoldsF .complex :=
  rubi33r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.3 #32: rewriting as the same integral. -/
private theorem rubi33r32_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r32.conditions
      Rubi.Section3_3.rubi33r32.body Rubi.Section3_3.rubi33r32.result
      Rubi.Section3_3.rubi33r32.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_3.rubi33r32, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi33r32_holdsF_real : Rubi.Section3_3.rubi33r32.HoldsF .real :=
  rubi33r32_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi33r32_holdsF_complex : Rubi.Section3_3.rubi33r32.HoldsF .complex :=
  rubi33r32_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.3 #36: rewriting as the same integral. -/
private theorem rubi33r36_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r36.conditions
      Rubi.Section3_3.rubi33r36.body Rubi.Section3_3.rubi33r36.result
      Rubi.Section3_3.rubi33r36.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_3.rubi33r36, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi33r36_holdsF_real : Rubi.Section3_3.rubi33r36.HoldsF .real :=
  rubi33r36_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi33r36_holdsF_complex : Rubi.Section3_3.rubi33r36.HoldsF .complex :=
  rubi33r36_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.3 #47: rewriting as the same integral. -/
private theorem rubi33r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_3.rubi33r47.conditions
      Rubi.Section3_3.rubi33r47.body Rubi.Section3_3.rubi33r47.result
      Rubi.Section3_3.rubi33r47.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_3.rubi33r47, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi33r47_holdsF_real : Rubi.Section3_3.rubi33r47.HoldsF .real :=
  rubi33r47_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi33r47_holdsF_complex : Rubi.Section3_3.rubi33r47.HoldsF .complex :=
  rubi33r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #4: rewriting as the same integral. -/
private theorem rubi34r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r4.conditions
      Rubi.Section3_4.rubi34r4.body Rubi.Section3_4.rubi34r4.result
      Rubi.Section3_4.rubi34r4.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_4.rubi34r4, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi34r4_holdsF_real : Rubi.Section3_4.rubi34r4.HoldsF .real :=
  rubi34r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi34r4_holdsF_complex : Rubi.Section3_4.rubi34r4.HoldsF .complex :=
  rubi34r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #11: rewriting as the same integral. -/
private theorem rubi34r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r11.conditions
      Rubi.Section3_4.rubi34r11.body Rubi.Section3_4.rubi34r11.result
      Rubi.Section3_4.rubi34r11.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_4.rubi34r11, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi34r11_holdsF_real : Rubi.Section3_4.rubi34r11.HoldsF .real :=
  rubi34r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi34r11_holdsF_complex : Rubi.Section3_4.rubi34r11.HoldsF .complex :=
  rubi34r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #15: rewriting as the same integral. -/
private theorem rubi34r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r15.conditions
      Rubi.Section3_4.rubi34r15.body Rubi.Section3_4.rubi34r15.result
      Rubi.Section3_4.rubi34r15.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_4.rubi34r15, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi34r15_holdsF_real : Rubi.Section3_4.rubi34r15.HoldsF .real :=
  rubi34r15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi34r15_holdsF_complex : Rubi.Section3_4.rubi34r15.HoldsF .complex :=
  rubi34r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #17: rewriting as another integral. -/
private theorem rubi34r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r17.conditions
      Rubi.Section3_4.rubi34r17.body Rubi.Section3_4.rubi34r17.result
      Rubi.Section3_4.rubi34r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_4.rubi34r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, hi2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * P.pow t n) p)) q = W1 at *
  generalize I.ln (c * P.pow (d + e * P.pow t n) p) = ln1 at *
  generalize P.pow (d + e * P.pow t n) p = W2 at *
  generalize P.pow (f + g * t) r = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : d + e * W5 = z4 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rubi34r17_holdsF_real : Rubi.Section3_4.rubi34r17.HoldsF .real :=
  rubi34r17_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 3.4 #18: rewriting as the same integral. -/
private theorem rubi34r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r18.conditions
      Rubi.Section3_4.rubi34r18.body Rubi.Section3_4.rubi34r18.result
      Rubi.Section3_4.rubi34r18.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_4.rubi34r18, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi34r18_holdsF_real : Rubi.Section3_4.rubi34r18.HoldsF .real :=
  rubi34r18_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi34r18_holdsF_complex : Rubi.Section3_4.rubi34r18.HoldsF .complex :=
  rubi34r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #20: rewriting as the same integral. -/
private theorem rubi34r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r20.conditions
      Rubi.Section3_4.rubi34r20.body Rubi.Section3_4.rubi34r20.result
      Rubi.Section3_4.rubi34r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_4.rubi34r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi34r20_holdsF_real : Rubi.Section3_4.rubi34r20.HoldsF .real :=
  rubi34r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi34r20_holdsF_complex : Rubi.Section3_4.rubi34r20.HoldsF .complex :=
  rubi34r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #23: rewriting as another integral. -/
private theorem rubi34r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r23.conditions
      Rubi.Section3_4.rubi34r23.body Rubi.Section3_4.rubi34r23.result
      Rubi.Section3_4.rubi34r23.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_4.rubi34r23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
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

theorem rubi34r23_holdsF_real : Rubi.Section3_4.rubi34r23.HoldsF .real :=
  rubi34r23_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 3.4 #25: rewriting as the same integral. -/
private theorem rubi34r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r25.conditions
      Rubi.Section3_4.rubi34r25.body Rubi.Section3_4.rubi34r25.result
      Rubi.Section3_4.rubi34r25.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_4.rubi34r25, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r, env
    "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi34r25_holdsF_real : Rubi.Section3_4.rubi34r25.HoldsF .real :=
  rubi34r25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi34r25_holdsF_complex : Rubi.Section3_4.rubi34r25.HoldsF .complex :=
  rubi34r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #29: rewriting as the same integral. -/
private theorem rubi34r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_4.rubi34r29.conditions
      Rubi.Section3_4.rubi34r29.body Rubi.Section3_4.rubi34r29.result
      Rubi.Section3_4.rubi34r29.integrals := by
  intro env _ t hF
  simp [Rubi.Section3_4.rubi34r29, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi34r29_holdsF_real : Rubi.Section3_4.rubi34r29.HoldsF .real :=
  rubi34r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi34r29_holdsF_complex : Rubi.Section3_4.rubi34r29.HoldsF .complex :=
  rubi34r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.5 #15: rewriting as another integral. -/
private theorem rubi35r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section3_5.rubi35r15.conditions
      Rubi.Section3_5.rubi35r15.body Rubi.Section3_5.rubi35r15.result
      Rubi.Section3_5.rubi35r15.integrals := by
  intro env hcs t hF
  simp [Rubi.Section3_5.rubi35r15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, ⟨hbe, hbf⟩, hbg⟩, hbh⟩, hbj⟩ := hF
  obtain ⟨he1, hi1, ho1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_of_closed_neg_one hbj.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hp1 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj h1 hp1
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W1 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz8 : a * W5 + b * W3 = z8 at *
  field_simp

theorem rubi35r15_holdsF_real : Rubi.Section3_5.rubi35r15.HoldsF .real :=
  rubi35r15_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

end OSR.Rubi.Section2_3Stated
