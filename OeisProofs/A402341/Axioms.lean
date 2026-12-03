/-
Axiom audit for the A402341 results.  The build fails if any theorem listed under
`#assert_standard_axioms` depends on anything other than `propext`, `Classical.choice`,
`Quot.sound`.
-/
import OeisProofs.AxiomCheck
import OeisProofs.A402341.DataCheck

#print axioms A402341.conjecture
#print axioms A402341.conjecture_dvd
#print axioms A402341.general
#print axioms A402341.multiplicity_centralCoeff
#print axioms A402341.dvd_centralCoeff
#print axioms A402341.aComp_eq
#print axioms A402341.data_agree

#assert_standard_axioms A402341.conjecture A402341.conjecture_dvd A402341.general
  A402341.multiplicity_centralCoeff A402341.padicValNat_centralCoeff A402341.dvd_centralCoeff
  A402341.aComp_eq A402341.data_agree A402341.data_agree_comp A402341.examples_agree
