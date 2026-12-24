# Uniform polynomial-time complexity classes and the Cook–Levin theorem

These modules formalize the standard uniform polynomial-time complexity classes (`InP`, `InNP`, `PolyTimeReducible`, `NPHard`, `NPComplete`), binary-encoded Boolean CNF and exact 3-CNF satisfiability (`SAT`, `ThreeSAT`), and the unconditional Cook–Levin theorem proving that both `SAT` and `ThreeSAT` are `NP`-complete. The Lean namespace is `TruthMines.Core.Complexity.CookLevin`; import [CookLevin](CookLevin.lean) for the umbrella export or import lower modules individually.

Every polynomial-time decision, verifier, and reduction theorem witnesses an explicit Mathlib [`Turing.TM2ComputableInPolyTime`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine/Computable.html) machine and reuses the finite-stack machine infrastructure in [FiniteStackTM2](../FiniteStackTM2/README.md) (`FinStackTM2ComputableInPolyTime`, `Simulation`, `StackTransfer`, `Composition`, and `Certificates`). No axioms beyond Lean's standard `propext`, `Classical.choice`, and `Quot.sound`, and no abstract computability predicates, are introduced.

## Modules

- [CNF](CNF.lean): Concrete Boolean literal, clause, and CNF types (`Lit`, `Clause`, `CNF`) over unbounded `ℕ` variable indices (distinct from the fixed-width `Fin n` partial-assignment formulas in `TruthMines.Core.Complexity.SwitchingLemma.Formula`, since uniform binary encodings require unbounded variable indices); standard semantics (`Lit.eval`, `Clause.eval`, `CNF.eval`, `CNF.Satisfiable`); the exact 3-CNF predicate `CNF.IsExactThreeCNF` (exactly `3` literal occurrences per clause; repeated variables within a clause are allowed); the canonical 3-bit token encoding (`CNFToken`, `bitTok`, `encodeCNFBits`, `decodeCNFBits`) built on Mathlib's binary natural-number encoding (`encodeNat` / `decodeNat`), where individual literals and clauses carry delimiters while complete formulas terminate at end-of-input (not prefix-free); the shared bound `encodeNat_length_le`; the binary languages `SAT` and `ThreeSAT`; and the clause-splitting transformation `toExactThreeCNF` with `toExactThreeCNF_satisfiable_iff`.
- [Classes](Classes.lean): `InP`, `InNP`, `PolyTimeReducible`, `NPHard`, and `NPComplete` defined directly from Mathlib's `Turing.TM2ComputableInPolyTime`, `Computability.Language`, `encodingProd`, `encodingList`, and `encodeBool`; the pair encoding `pairBoolEncoding`; the restriction theorem `finStackOfTM2` showing that every `TM2ComputableInPolyTime` machine with a finite output alphabet induces a `FinStackTM2ComputableInPolyTime` machine with the same time polynomial; and `PolyTimeReducible.refl`, `PolyTimeReducible.trans`, `InP.of_reducible`, `NPHard.of_reducible`, and `NPComplete.of_reducible`.
- [TM2Kit](TM2Kit.lean): Reusable `FinTM2` building blocks over `Bool` and `CNFToken`, including `clearStackStmt` / `clearStack_evals`, LSB binary arithmetic (`bitsToNatLSB`, `natToBitsLSB`, `binIncFixed`, `binIncUnbounded`), `idFinStackTM2`, and polynomial-time token codecs (`decodeTokensFinStackTM2`, `encodeTokensFinStackTM2`).
- [TM2Closure](TM2Closure.lean): Additional `FinStackTM2` combinators (`fstFinStackTM2`, `mapFstFinStackTM2`, `hornerPolyCarryFinStackTM2`, `cmpLenTagFinStackTM2`, `guardOptFinStackTM2`) and closure theorems `InP.to_inNP` and `InNP.of_reducible`.
- [SatVerifier](SatVerifier.lean): Explicit polynomial-time `FinTM2` verifier `satVerFinStackTM2` checking canonical encodings, optional exact-3 width, clause satisfaction, and assignment consistency, yielding `sat_mem_NP : InNP SAT` and `threeSat_mem_NP : InNP ThreeSAT`.
- [SatTo3Sat](SatTo3Sat.lean): Explicit polynomial-time `FinTM2` reduction `sat3FinTM2` streaming clause-splitting with fresh variable indices (mapping empty clauses to the fixed unsatisfiable 3-CNF `unsat3CNF`), proving `sat_reducible_threeSat : PolyTimeReducible SAT ThreeSAT`.
- [Tableau](Tableau.lean): Single-step micro-step compilation (`MicroCfg`, `compileTM_complete`, `compileTM_sound`) for any `FinStackTM2` verifier, plus the CNF computation-tableau specification `TableauSpec` and `tableauCNF` with equisatisfiability `tableauCNF_satisfiable_iff` (under the explicit size/runtime hypothesis `haccept_time`, discharged inside `sat_npHard`).
- [CookLevinTM](CookLevinTM.lean): Uniform polynomial-time `FinTM2` reduction composing `prepCountsTM2` (built from `FiniteStackTM2.tm2Reencode` / `mapListComputableInPolyTime`, `hornerPolyCarryFinStackTM2`, and `prepFromTriTM2`), `emitTableauTM2`, and `encodeTokensFinStackTM2` to emit `encodeCNFBits (spec.tableauCNF B P x)` from any binary `NP` language's verifier, proving `sat_npHard : NPHard SAT`.
- [CookLevin](CookLevin.lean): Umbrella module re-exporting all submodules and concluding `sat_npComplete`, `threeSat_npHard`, and `threeSat_npComplete`.

## Main theorems

- `sat_mem_NP : InNP SAT`
- `threeSat_mem_NP : InNP ThreeSAT`
- `sat_reducible_threeSat : PolyTimeReducible SAT ThreeSAT`
- `sat_npHard : NPHard SAT`
- `sat_npComplete : NPComplete SAT`
- `threeSat_npHard : NPHard ThreeSAT`
- `threeSat_npComplete : NPComplete ThreeSAT`

## Scope relative to Track 7, item 1

This package covers the deterministic and nondeterministic uniform polynomial-time classes (`InP`, `InNP`), polynomial-time many-one reductions (`PolyTimeReducible`), and the Cook–Levin theorem for `SAT` and exact `ThreeSAT` from Track 7, item 1 of [FOUNDATIONS.md](../../FOUNDATIONS.md). Probabilistic/exponential classes (`BPP`, `NEXP`) and Boolean circuit completeness for `NP` remain future Track 7 PRs.
