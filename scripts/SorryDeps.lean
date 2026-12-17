import Solution
import Lean

/-!
# Which unproved declarations does a proof rest on?

`#sorry_deps n₁ n₂ …` prints, for each named declaration, the declarations of the current
project whose own value contains `sorryAx` and on which the named declaration depends
transitively (through types and values). Constants of other packages are not traversed:
`#print axioms` already shows that none of them uses `sorryAx`.

Run from the project root: `lake env lean scripts/SorryDeps.lean` (after `lake build Solution`).
The list of targets is that of `comparator.json`.
-/

open Lean Elab Command

/-- `true` for constants of the main package (not from `Mathlib`, `TauCeti`, `Lean`, …). -/
def isLocalConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let mod := env.header.moduleNames[idx.toNat]!
    !(mod.getRoot == `Mathlib || mod.getRoot == `TauCeti || mod.getRoot == `Lean ||
      mod.getRoot == `Init || mod.getRoot == `Std || mod.getRoot == `Batteries ||
      mod.getRoot == `Aesop || mod.getRoot == `Qq || mod.getRoot == `ProofWidgets ||
      mod.getRoot == `Plausible || mod.getRoot == `LeanSearchClient || mod.getRoot == `ImportGraph)

def sorryDeps (env : Environment) (root : Name) : Array Name := Id.run do
  let mut todo : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut deps := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      let used := v.getUsedConstants
      if used.contains ``sorryAx then out := out.push n
      deps := deps ++ used
    for d in deps do
      if !seen.contains d && isLocalConst env d then todo := todo.push d
  return out.qsort (·.toString < ·.toString)

elab "#sorry_deps " ns:ident* : command => do
  let env ← getEnv
  for n in ns do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let deps := sorryDeps env name
    if deps.isEmpty then
      logInfo m!"{name}: no unproved declaration of this project"
    else
      logInfo m!"{name} rests on: {deps.toList}"

#sorry_deps MuZero.main_theorem MuZero.integrableOn_modSym MuZero.exists_denominator MuZero.modSymRat_cast MuZero.ap_eq_zero_of_dvd MuZero.ap_eq_LFunction MuZero.unitRoot_spec MuZero.ordinaryInterpolant_unique MuZero.signedInterpolant_unique MuZero.exists_ordinaryInterpolant MuZero.exists_signedInterpolant MuZero.delta_reduction_bijective MuZero.generator_generates_quotient MuZero.Xchars_facts MuZero.birch MuZero.gap_of_ordinary MuZero.gap_of_signed MuZero.spacing MuZero.fourier MuZero.height_packing MuZero.tame_rank_le_two MuZero.tail MuZero.line_bound MuZero.lattice_count MuZero.lemma1_amplify MuZero.lemma1_admissible MuZero.afe MuZero.mix MuZero.lemma2_lower MuZero.lemma3_span MuZero.individual MuZero.lemma4_up4
