/-
Axiom audit for the A399155 results.

`#print axioms` lists every axiom a theorem depends on.  The command
`#assert_standard_axioms` (see `OeisProofs/AxiomCheck.lean`) makes the BUILD FAIL if any
listed theorem depends on anything other than Lean's three standard axioms.
-/
import OeisProofs.AxiomCheck
import OeisProofs.A399155.DataCheck

#print axioms A399155.conjecture
#print axioms A399155.walks_exist
#print axioms A399155.g_le_f
#print axioms A399155.a_nonneg
#print axioms A399155.a_eq_zero_iff
#print axioms A399155.le_of_a_eq
#print axioms A399155.finite_level_set
#print axioms A399155.reaches_iff_f
#print axioms A399155.reaches_iff_g
#print axioms A399155.a_two_mul_prime
#print axioms A399155.data_agree
#print axioms A399155.a_eq_four_iff

#assert_standard_axioms A399155.conjecture A399155.walks_exist A399155.g_le_f
  A399155.a_nonneg A399155.a_eq_zero_iff A399155.le_of_a_eq A399155.finite_level_set
  A399155.reaches_iff_f A399155.reaches_iff_g A399155.a_two_mul_prime
  A399155.data_agree A399155.examples_agree A399155.a_eq_one_iff A399155.a_eq_two_iff
  A399155.a_eq_three_iff A399155.a_eq_four_iff
