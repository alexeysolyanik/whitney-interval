import Lean
import WhitneyWork

/-!
# The axioms behind all declarations of the library

Run `lake env lean AuditAll.lean` after `lake build`. The search follows every
constant that occurs in a type or in a proof term, down to the axioms. It does
not use the axiom lists stored in the compiled files.
-/

#check @Whitney.Interval.third
#check @Whitney.Interval.other
#check @Whitney.Interval.comparison
#check @Whitney.Interval.compact
#check @Whitney.Interval.unique
#check @Whitney.Interval.inequality
#check @Whitney.Interval.uniform

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let own : Array Name := env.constants.fold (init := #[]) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some idx => if (`WhitneyWork).isPrefixOf mods[idx.toNat]! then acc.push c else acc
    | none => acc
  let mut theorems : Nat := 0
  let mut declared : Array Name := #[]
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  let mut todo : Array Name := own
  for c in own do
    match env.find? c with
    | some (.thmInfo _) => theorems := theorems + 1
    | some (.axiomInfo _) => declared := declared.push c
    | _ => pure ()
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => throwError "missing constant {c}"
    | some info =>
      if info matches .axiomInfo _ then axs := axs.insert c
      todo := todo ++ info.type.getUsedConstants
      if let some v := info.value? (allowOpaque := true) then
        todo := todo ++ v.getUsedConstants
      if let .inductInfo v := info then todo := todo ++ v.ctors.toArray
  let count := (mods.filter (`WhitneyWork).isPrefixOf).size
  logInfo m!"modules of the library: {count}"
  logInfo m!"declarations: {own.size}, theorems among them: {theorems}"
  logInfo m!"axioms declared in the library: {declared}"
  logInfo m!"constants reached, including Mathlib: {seen.toArray.size}"
  logInfo m!"axioms reached: {axs.toArray}"
