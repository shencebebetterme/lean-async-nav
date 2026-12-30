import Lean
import AsyncNAV

#print axioms AsyncNAV.sound
#print axioms AsyncNAV.complete
#print axioms AsyncNAV.Rate.dust
#print axioms AsyncNAV.Order.entitled
#print axioms AsyncNAV.Ledger.accrued
#print axioms AsyncNAV.Valid.valuationChange
#print axioms AsyncNAV.Valid.noDrift

open Lean in
run_cmd do
  let header := (← getEnv).header
  for name in [`AsyncNAV, `AsyncNAV.Model, `AsyncNAV.Ledger, `AsyncNAV.Rate] do
    let some idx := header.moduleNames.idxOf? name | throwError "missing module {name}"
    for info in header.moduleData[idx]!.constants do
      if info.isAxiom then throwError "axiom declaration {info.name}"
      if info.isTheorem then
        for dep in ← collectAxioms info.name do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
            throwError "unexpected axiom {dep} in {info.name}"
