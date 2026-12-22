import Lottes
import Lean

/-! Inspect the two uniqueness arguments in the compiled proofs of Theorem 1.
Traverse project constants, including private auxiliaries. External imports
precede this project and cannot depend on project declarations. -/
open Lean

private def projectClosure (env : Environment) (root : Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut queue := #[root]
  let mut pos := 0
  while pos < queue.size do
    let n := queue[pos]!
    pos := pos + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw (IO.userError s!"missing declaration {n}")
    for used in ci.getUsedConstantsAsSet do
      if let some idx := env.getModuleIdxFor? used then
        let md := env.header.moduleNames[idx.toNat]!
        if md == `Alternation || (`Lottes).isPrefixOf md then
          queue := queue.push used
  return seen

run_cmd do
  let env ← getEnv
  let a ← projectClosure env `Lottes.theorem_one
  let b ← projectClosure env `Lottes.Riesz.theorem_one
  for n in [`Lottes.optimizer_max, `Lottes.optimizer_admissible] do
    unless a.contains n && b.contains n do throwError "expected shared result {n}"
    IO.println s!"Shared: {n}"
  for n in [`Lottes.optimizer_unique, `Lottes.derivative_at_zero_le] do
    unless a.contains n && !b.contains n do throwError "unexpected use of {n}"
    IO.println s!"Interpolation only: {n}"
  for n in [`Lottes.Riesz.from_separation, `Lottes.Riesz.A_rigid] do
    unless b.contains n && !a.contains n do throwError "unexpected use of {n}"
    IO.println s!"Separation only: {n}"
  if b.contains `Lottes.theorem_one || a.contains `Lottes.Riesz.theorem_one then
    throwError "one theorem depends on the other"
  IO.println "Both compiled proof paths passed."
