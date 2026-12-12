/-
Weakness 3.1 of the audit, as a Lean fact. A proof repair that ends with
`variable (bad : False)` and `include bad` turns the next theorem's statement into
`False → statement`. The source text of the statement is unchanged and the axiom
audit is clean, so FormalGen's checks accept it.

The `example`s below are proved by Lean: the planted "theorem" has the hidden
hypothesis. The suggested fix is to restate each generated statement after the
repaired proofs (`example : (1 : Nat) = 2 := @units_9`); that restatement would not
compile, which is how it catches the injection.
-/
namespace RepairInjection

theorem helper : True := by
  trivial
  -- what a malicious or careless repair appends after the helper's proof
  variable (bad : False)
  include bad

/-- Source text reads as a false unit equation. -/
theorem units_9 : (1 : Nat) = 2 := by
  exact bad.elim

omit bad

/-- Its real type carries the injected hypothesis. -/
example : False → (1 : Nat) = 2 := @units_9

/-- And it cannot be used to derive anything without that hypothesis. -/
example : (∀ h : False, (1 : Nat) = 2) := fun h => units_9 h

end RepairInjection

#print axioms RepairInjection.units_9
