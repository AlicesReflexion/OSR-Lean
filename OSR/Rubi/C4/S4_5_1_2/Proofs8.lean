-- NOT CHECKED BY LEAN YET: the whole file
module

public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S4_5_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 4.5.1.2 #84 over `ℂ` where the sine is not on the branch cut of the power. -/
def rule84_off_cut : CRule := {rule84 with
  id := rule84.id ++ "_off_cut"
  conditions := [.int (.var "m"), .ne (.var "f") (.int 0)]
  offCutComplex := [.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))]}

def rule84_off_cut.heads : List OSR.HeadSem := []

theorem rule84_off_cut_v2fractional_complex :
    CRule.HoldsFX rule84_off_cut.heads rule84_off_cut .complex :=
  holdsFX_offCut_cutAway (by decide) (by simp [Supported, rule84_off_cut.heads])
    (fun E _ => cutThin_of_varies fun env hcs t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      refine ⟨.of_forall fun v => by simp [DefinedF], (varies_sin (env "e")
        (ne_of_condF hcs "f" (by simp [rule84_off_cut])) t).congr fun v => ?_⟩
      simp [rule84_off_cut, rule84, evalF, Interp.withExt, Interp.complex])
    (fun _ _ e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [DefinedF])
    fun E => by
  have L := Laws.offLog E
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hm := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  rw [definedF_cutAway_offLog] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_singleton.2 rfl)).2
  rw [evalF_cutAway]
  simp only [rule84_off_cut, rule84, L.read] at hF hx ⊢
  simp [Dom, val, CondVal, Expr.closed] at hm hF hx ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
      env "n" = n at *
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨⟨hs, h1⟩, -, h2⟩ := hF
  have hs0 := L.fn.csc_ne _ hs
  have h3 : (offLogPower E).powDefined ((offLog E).sin (e + f * x)) n := .inl hx
  have h5 := L.alg.ne_zero _ _ h3
  have h6 := L.pow.ne_zero _ _ h2
  have h7 : a + b * (offLog E).fn .csc (e + f * x) =
      (b + a * (offLog E).sin (e + f * x)) * ((offLog E).sin (e + f * x))⁻¹ := by
    rw [L.fn.csc_eq]; field_simp; ring
  have h8 : b + a * (offLog E).sin (e + f * x) ≠ 0 := left_ne_zero_of_mul (h7 ▸ h6)
  have h9 := L.pow.pow_eq k hs0 (q := k + n) (add_comm _ _)
  have h10 := zpow_ne_zero k hs0
  refine ⟨⟨h3, hs, h1⟩, ⟨L.pow.int_defined _ k h8, L.pow.defined_of_eq k h3 (add_comm _ _),
    by rw [h9]; exact mul_ne_zero h5 h10⟩, ?_, ?_⟩
  · rw [h7, h9, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
    field_simp
  · simp only [L.fn.csc_eq] at h1 ⊢
    exact inverse_weight L ((L.fn.sin _).comp x (hasStrictDerivAt_affine e f x).hasDerivAt) h1 h3

end OSR.Rubi.S4_5_1_2
