import Modularity32.Tests

/-! Axiom audit.  Expected for every line: `propext`, `Classical.choice`, `Quot.sound` only.
No `sorryAx`, no `Lean.ofReduceBool`. -/

open Modularity32

#print axioms main
#print axioms gauss_coeff
#print axioms jacobi_coeff
#print axioms a_eq_A
#print axioms a_eq_zero
#print axioms A_sq_add_sq
#print axioms A_mod_eight
#print axioms eq_of_sq_add_sq
#print axioms pointCount_eq
#print axioms S_sq_add_sq
#print axioms S_mod_eight
#print axioms a_eq_coeff_of_le
#print axioms primality_needed
#print axioms cuspForm
#print axioms fFun_slash_of_mem_Gamma0
#print axioms hFun_slash
#print axioms fFun_slash_isZeroAtImInfty
#print axioms fFun_mdifferentiable
#print axioms qExpansion_cuspForm_coeff
#print axioms modularity
