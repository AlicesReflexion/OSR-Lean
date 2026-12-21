module

public import OSR.HeadSemantics

@[expose] public section

/-!
# The imaginary unit

`nums1#i`, applied to no arguments: the complex number `i`.  It has no real
meaning, so a rule that uses it is stated over ℂ only (a real-line reading is a
later extension).
-/

namespace OSR.Heads

noncomputable def imaginaryUnit : HeadSem :=
  { sym := ⟨"nums1", "i"⟩,
    complex := some (.point (fun xs => match xs with | [] => Complex.I | _ => 0)
      (fun xs => xs = [])) }

end OSR.Heads
