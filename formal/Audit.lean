import Tests
import CrossCheck

/-! Axiom audit.  Expected: `main` depends on `sorryAx` (it is the open slot); everything else
depends only on `propext`, `Classical.choice`, `Quot.sound`.  No `Lean.ofReduceBool`. -/

open Modularity11a

#print axioms main
#print axioms upTo_100
#print axioms a_eq_table
#print axioms a_eq_coeff_of_le
#print axioms fails_at_4
#print axioms primality_needed
#print axioms splice
#print axioms statement_iff_all_upTo
#print axioms pointCount_eq_card_point
