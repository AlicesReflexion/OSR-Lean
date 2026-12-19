module

public import OSR.IntegrationRec204
public import OSR.IntegrationRec205
public import OSR.IntegrationRec206

@[expose] public section

/-!
# RUBI 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q: integer-exponent order-free variants of #27-#29

The order-free generalizations of RUBI 1.1.3.4 #27, #28 and #29 drop RUBI's
order conditions and keep only a nonvanishing denominator.  Under the v1
integer-exponent semantics every exponent is an integer, so nothing else is
needed.  Read with non-integer exponents they fail: their replacements contain
`e^n`, which has no value for a negative `e` and a non-integer `n` although the
integrand may have one.

Each rule here is an order-free generalization with the single added condition
that `n` is an integer, which is what RUBI's own `IGtQ[n, 0]` already implies.
They are proved under v1 from the same lemmas as the order-free rules, and in
the extension `fractional_powers/1` for arbitrary `m` and `p`
(`OSR.FractionalPower`).
-/

namespace OSR.Rubi.Section1_1_3_4

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationRec204 OSR.IntegrationRec205
  OSR.IntegrationRec206

/-- RUBI 1.1.3.4 #27 without its order conditions, for integer `n`. -/
def rubi1134r27IntOrderFree : CRule :=
  { rubi1134r27Nondeg with
    id := "integration.rubi_1_1_3_4_r27_integer_order_free"
    conditions := [.int (.var "n"), rubi1134r27Denominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #27 for an integer exponent n" }

/-- RUBI 1.1.3.4 #28 without its order conditions, for integer `n`. -/
def rubi1134r28IntOrderFree : CRule :=
  { rubi1134r28Nondeg with
    id := "integration.rubi_1_1_3_4_r28_integer_order_free"
    conditions := [.int (.var "n"), rubi1134r28Denominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #28 for an integer exponent n" }

/-- RUBI 1.1.3.4 #29 without its order conditions, for integer `n`. -/
def rubi1134r29IntOrderFree : CRule :=
  { rubi1134r29Nondeg with
    id := "integration.rubi_1_1_3_4_r29_integer_order_free"
    conditions := [.int (.var "n"), .ne (.var "e") (.int 0), rubi1134r29Denominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #29 for an integer exponent n" }

theorem rubi1134r27IntOrderFree_real : rubi1134r27IntOrderFree.Holds .real :=
  rubi1134r27_holds_of_denominator Interp.real _ (by simp [rubi1134r27IntOrderFree])

theorem rubi1134r27IntOrderFree_complex : rubi1134r27IntOrderFree.Holds .complex :=
  rubi1134r27_holds_of_denominator Interp.complex _ (by simp [rubi1134r27IntOrderFree])

theorem rubi1134r28IntOrderFree_real : rubi1134r28IntOrderFree.Holds .real :=
  rubi1134r28_holds_of_denominator Interp.real _ (by simp [rubi1134r28IntOrderFree])

theorem rubi1134r28IntOrderFree_complex : rubi1134r28IntOrderFree.Holds .complex :=
  rubi1134r28_holds_of_denominator Interp.complex _ (by simp [rubi1134r28IntOrderFree])

theorem rubi1134r29IntOrderFree_real : rubi1134r29IntOrderFree.Holds .real :=
  rubi1134r29_holds_of_conditions Interp.real _ (by simp [rubi1134r29IntOrderFree])
    (by simp [rubi1134r29IntOrderFree])

theorem rubi1134r29IntOrderFree_complex : rubi1134r29IntOrderFree.Holds .complex :=
  rubi1134r29_holds_of_conditions Interp.complex _ (by simp [rubi1134r29IntOrderFree])
    (by simp [rubi1134r29IntOrderFree])

def finding (n : Nat) (cond : String) : String :=
  s!"generalized: this independently proved derived rule replaces the RUBI conditions with n ∈ ℤ and {cond}. It preserves the pattern, replacement, residual integral and matching constraints of integration.rubi_1_1_3_4_r{n}_nondegenerate, which remains in the catalogue. Unlike integration.rubi_1_1_3_4_r{n}_order_free it keeps the integrality of n, so it also holds when m and p are not integers (extension fractional_powers/1)."

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi1134r27IntOrderFree, ruleDecl := ``rubi1134r27IntOrderFree,
    proofs := [(.real, ``rubi1134r27IntOrderFree_real), (.complex, ``rubi1134r27IntOrderFree_complex)],
    findings := [finding 27 "a*e*(m + 1) ≠ 0",
      "independence: m, n are not in the v0.1 FreeQ list; this derived rule retains the matching constraints of the strengthened variant."] },
  { rule := rubi1134r28IntOrderFree, ruleDecl := ``rubi1134r28IntOrderFree,
    proofs := [(.real, ``rubi1134r28IntOrderFree_real), (.complex, ``rubi1134r28IntOrderFree_complex)],
    findings := [finding 28 "a*b^2*e*n*(p + 1) ≠ 0",
      "independence: p is not in the v0.1 FreeQ list; this derived rule retains the matching constraints of the strengthened variant."] },
  { rule := rubi1134r29IntOrderFree, ruleDecl := ``rubi1134r29IntOrderFree,
    proofs := [(.real, ``rubi1134r29IntOrderFree_real), (.complex, ``rubi1134r29IntOrderFree_complex)],
    findings := [finding 29 "e ≠ 0 and b*e^(n + 1)*(m + n*(p + 2) + 1) ≠ 0"] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end OSR.Rubi.Section1_1_3_4
