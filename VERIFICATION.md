# Verification

The checks below were made on 30 December 2026 with Lean 4.37.1 and `whitney-lean` 0.2.0,
on the Lean files of version 0.1.0.

* **Build.** All 1776 modules in the folder `WhitneyWork` were compiled from their sources:
  `Build completed successfully (9463 jobs)`. There were no errors and no warnings about
  unfinished proofs.
* **Axioms.** `AuditAll.lean` follows the dependencies of all 135021 declarations of the
  library, 93167 theorems among them. It reaches 185519 constants together with Mathlib and
  only the axioms `propext`, `Classical.choice` and `Quot.sound`. The library declares no
  axioms.
* **Separate queries.** The 28 files run by `audit.sh` make 479 queries `#print axioms`.
  Every answer consists of the same three axioms.
* **Sources.** A text search found no `sorry`, `admit`, `native_decide`, `axiom`,
  `implemented_by` or `unsafe` in the proofs.
* **Kernel replay.** `leanchecker` accepted the declarations of eleven modules:
  `IntervalConclusion`, `IntervalShort103`, `IntervalRounded`, `Refinement`,
  `IntervalClosed`, `IntervalLower`, `IntervalOrder9`, `IntervalOrder16`,
  `IntervalOrder17`, `IntervalOrder103` and `IntervalPlain294`. It checks the declarations of
  the named module and trusts the modules which are imported. The other modules were not replayed.
* **Generated files.** The programs in `tools/maximum/interval` wrote 1438 of the source
  files again from the lists of multipliers. All of them agreed byte for byte.

## What is not covered

No independent type checker, such as nanoda, has been run on this repository.

The bounds of the paper `W_n ≤ 0.639` for `9 ≤ n ≤ 103`, `W_n ≤ 0.64205 + 0.08π²/n²` for
`104 ≤ n ≤ 249`, `W_n ≤ 311/500 + π²H_n/(12n)` for `n ≥ 250` and
`0.642563702250512 < W_3 ≤ 0.643563680620671` are not proved in Lean.
