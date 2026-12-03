/-
A command used by the axiom audits of this project.

`#assert_standard_axioms thm₁ thm₂ …` makes the BUILD FAIL if any listed theorem depends on
anything other than Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) -- in particular on `sorryAx`
(an unfinished proof) or on `Lean.ofReduceBool` (`native_decide`).
-/
import Mathlib

open Lean Elab Command in
/-- Fail unless every given constant depends only on the three standard axioms. -/
elab "#assert_standard_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← liftCoreM <| collectAxioms name
    for ax in axs do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{name} depends on the non-standard axiom {ax}"
    logInfo m!"{name}: only standard axioms {axs.toList}"
