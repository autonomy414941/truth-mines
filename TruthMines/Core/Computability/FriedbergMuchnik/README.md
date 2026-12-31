# Oracle Computation, the Turing Jump, and the Friedberg–Muchnik Theorem

This package opens the `TruthMines/Core/Computability/` domain with a
self-contained, pure-MIT formalization of relative computability, Turing degree
structure, and the finite-injury priority method directly on Mathlib v4.35.0's
`Nat.RecursiveIn`, `TuringReducible` (`≤ᵀ`), `TuringDegree`, and `REPred`:

1. **Oracle Computation, Kleene Derivation-Tree `T`-Predicate, and the Use Principle**
   (`OracleCode.lean`): an inductive Gödel-numbered code type `OracleCode`
   extending Mathlib's `Nat.Partrec.Code` with a unary oracle query instruction,
   the Oracle Enumeration Theorem (`turingReducible_iff_exists_code`), an
   independent primitive recursive Kleene derivation-tree `T`-predicate
   (`packTrace`, `isValidTrace`, `primrec₂_isValidTrace`) satisfying the Use
   Principle (`isValidTrace_congr_mask`), and bounded bitmask-oracle evaluation
   (`evalnBitmask`, `primrec_evalnBitmask`, `evalnBitmask_use`,
   `evalnBitmask_mono`) bridged to `charPart P` (`evalnBitmask_sound_charPart`,
   `evalOracle_charPart_iff_exists_evalnBitmask`).
2. **Turing Join, Bottom Degree `0`, and the Turing Jump** (`TuringJump.lean`):
   the Turing join `turingJoin` and upper-semilattice supremum `turingDegreeSup`
   on `TuringDegree` (with no global orphan instances on Mathlib types), the
   bottom computable degree `zeroDegree` characterizing `ComputablePred`, the
   Turing jump `turingJump` and `turingDegreeJump` for arbitrary partial
   functions `ℕ →. ℕ` with strict increase (`lt_turingDegreeJump`) and
   monotonicity (`turingDegreeJump_mono`), and the `0'` upper bound for every
   recursively enumerable predicate (`rePred_turingReducible_jump_zero`,
   `rePred_turingDegree_le_jump_zero`, i.e. every r.e. predicate is Turing
   reducible to `0'`). Note that Mathlib's `TuringDegree` is the quotient of
   partial functions `ℕ →. ℕ` (rather than total functions or subsets of `ℕ`), so
   `turingDegreeSup`, `turingDegreeJump`, and `lt_turingDegreeJump` operate on
   that larger partial-function degree structure, while set-level theorems embed
   predicates as total characteristic functions via `charPart`.
3. **The Friedberg–Muchnik Theorem and Solution to Post's Problem**
   (`FriedbergMuchnik.lean`): an explicit primitive recursive finite-injury
   priority construction (`fmStage`, `primrec_fmStage`) producing two
   recursively enumerable sets `fmSetA` and `fmSetB` (`rePred_fmSetA`,
   `rePred_fmSetB`) whose characteristic functions are Turing-incomparable
   (`friedberg_muchnik`), yielding two incomparable intermediate r.e. Turing
   degrees strictly between `0` and `0'` (`exists_incomparable_re_turingDegrees`),
   solving Post's Problem (1944).

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 without duplicating existing
definitions or theorems:

- **Mathlib `Nat.RecursiveIn` and `RecursiveIn`**
  (`Mathlib.Computability.RecursiveIn`): reused directly as the underlying
  definition of oracle computability; `evalOracle` matches
  `Nat.RecursiveIn {g}` identically.
- **Mathlib `TuringReducible` (`≤ᵀ`), `TuringEquivalent` (`≡ᵀ`), and
  `TuringDegree`** (`Mathlib.Computability.TuringDegree`): reused directly for
  all reducibility, join, jump, and Post's Problem statements.
- **Mathlib `REPred` and `ComputablePred`** (`Mathlib.Computability.RE`):
  reused directly for `charPart_turingReducible_zero_iff`,
  `rePred_turingReducible_jump_zero`, `rePred_fmSetA`, `rePred_fmSetB`,
  `friedberg_muchnik`, and `exists_incomparable_re_turingDegrees`.
- **Mathlib `Nat.Partrec.Code`, `Primrec`, `Primrec₂`, `Primcodable`, and
  `Denumerable`** (`Mathlib.Computability.PartrecCode`,
  `Mathlib.Computability.Primrec.Basic`, `Mathlib.Computability.Primrec.List`):
  reused directly, with `OracleCode`, `isValidTrace`, and `evalnBitmask`
  implemented independently in pure MIT via a mod-4 / div-4 Gödel encoding and
  a Kleene derivation-tree `T`-predicate over `Primrec.nat_strong_rec`.

Mathlib v4.35.0 defines `Nat.RecursiveIn`, `TuringReducible`, `TuringDegree`
(as an `Antisymmetrization` equipped with `PartialOrder`), `REPred`, and
`Nat.Partrec.Code` (for non-oracle partial recursive functions), but does not
contain oracle codes, the Use Principle, Kleene oracle derivation traces, the
Turing join / upper-semilattice structure on `TuringDegree`, the Turing jump
operator, Turing reducibility of all r.e. predicates to `0'`, or the
Friedberg–Muchnik theorem.

## Modules

| Module | Contents |
|---|---|
| `OracleCode.lean` | `OracleCode` inductive syntax with `Denumerable`/`Primcodable` encoding and `Primrec` recursion (`primrec_recOn`), `evalOracle`, Oracle Enumeration Theorem (`turingReducible_iff_exists_code`), Kleene derivation-tree `T`-predicate (`packTrace`, `isValidTrace`, `primrec₂_isValidTrace`, `isValidTrace_congr_mask`, `isValidTrace_sound_charPart`, `exists_isValidTrace_of_evalOracle_charPart`), bounded bitmask evaluator (`evalnBitmask`, `primrec_evalnBitmask`, `evalnBitmask_use`, `evalnBitmask_mono`), and `charPart` bridges (`evalnBitmask_sound_charPart`, `evalOracle_charPart_iff_exists_evalnBitmask`). |
| `TuringJump.lean` | Lazy conditional branching for partial oracle functions (`nat_recursiveIn_guard`, `nat_recursiveIn_cond`), Turing join (`turingJoin`, `turingDegreeSup`), bottom computable degree (`zeroDegree`, `charPart_turingReducible_zero_iff`), Turing jump (`jumpSet`, `turingJump`, `turingReducible_turingJump`, `not_turingJump_turingReducible`, `turingJump_mono`, `turingDegreeJump`, `lt_turingDegreeJump`, `turingDegreeJump_mono`), and Turing reducibility of every r.e. predicate to `0'` (`rePred_turingReducible_jump_zero`, `rePred_turingDegree_le_jump_zero`). |
| `FriedbergMuchnik.lean` | Primitive recursive stagewise finite-injury priority machine (`fmStage`, `primrec_fmStage`), r.e. sets `fmSetA`/`fmSetB` (`rePred_fmSetA`, `rePred_fmSetB`), requirement satisfaction (`req_satisfied`), the Friedberg–Muchnik Theorem (`friedberg_muchnik`), and the Solution to Post's Problem on `TuringDegree` (`exists_incomparable_re_turingDegrees`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `OracleCode`, `evalOracle`, `turingReducible_iff_exists_code` | `OracleCode` | Soare Ch. 3; Odifreddi Vol. I Ch. II | Gödel-numbered oracle programs and exact equivalence `f ≤ᵀ g ↔ ∃ c, evalOracle g c = f`. |
| `isValidTrace`, `primrec₂_isValidTrace`, `isValidTrace_congr_mask`, `isValidTrace_sound_charPart`, `exists_isValidTrace_of_evalOracle_charPart` | `OracleCode` | Kleene (1943); Soare Ch. 3 (Use Principle) | Primitive recursive Kleene derivation-tree `T`-predicate depending only on oracle bits `< t`, sound and complete for `charPart P`. |
| `evalnBitmask`, `primrec_evalnBitmask`, `evalnBitmask_use`, `evalnBitmask_mono`, `evalOracle_charPart_iff_exists_evalnBitmask` | `OracleCode` | Soare Ch. 3; Odifreddi Vol. I Ch. II | Primitive recursive trace-bounded evaluation against bitmask-encoded finite oracle prefixes, bridged to `charPart P`. |
| `turingJoin`, `turingDegreeSup`, `le_turingDegreeSup_left`, `le_turingDegreeSup_right`, `turingDegreeSup_le` | `TuringJump` | Kleene–Post (1954); Soare Ch. 3 | Least upper bound on `TuringDegree` (upper semilattice structure). |
| `zeroDegree`, `zeroDegree_le`, `charPart_turingReducible_zero_iff` | `TuringJump` | Soare Ch. 3 | Bottom Turing degree `0` and equivalence `charPart P ≤ᵀ 0 ↔ ComputablePred P`. |
| `jumpSet`, `turingJump`, `turingReducible_turingJump`, `not_turingJump_turingReducible`, `turingJump_mono`, `turingDegreeJump`, `lt_turingDegreeJump`, `turingDegreeJump_mono` | `TuringJump` | Kleene–Post (1954); Soare Ch. 3; Odifreddi Vol. I Ch. II | Turing Jump Theorem: `f ≤ᵀ f'`, `¬ (f' ≤ᵀ f)`, monotonicity, and strict jump operator `d < d'` on `TuringDegree`. |
| `rePred_turingReducible_jump_zero`, `rePred_turingDegree_le_jump_zero` | `TuringJump` | Post (1944); Soare Ch. 3 | Every recursively enumerable predicate is Turing reducible to `0'` (`REPred P → deg P ≤ 0'`). |
| `fmStage`, `primrec_fmStage`, `fmSetA`, `fmSetB`, `rePred_fmSetA`, `rePred_fmSetB` | `FriedbergMuchnik` | Muchnik (1956); Friedberg (1957); Soare Ch. 7 | Primitive recursive finite-injury priority enumeration producing two r.e. sets `A, B`. |
| `req_satisfied`, `not_fmSetA_turingReducible_fmSetB`, `not_fmSetB_turingReducible_fmSetA` | `FriedbergMuchnik` | Soare Ch. 7; Odifreddi Vol. I Ch. V | Finite-injury stabilization and satisfaction of every Turing-reduction diagonalization requirement. |
| `friedberg_muchnik` | `FriedbergMuchnik` | Muchnik (1956); Friedberg (1957); Soare Ch. 7; Odifreddi Vol. I Ch. V | Existence of two Turing-incomparable recursively enumerable predicates `A, B : ℕ → Prop`. |
| `exists_incomparable_re_turingDegrees` | `FriedbergMuchnik` | Post (1944); Muchnik (1956); Friedberg (1957) | Solution to Post's Problem: existence of two r.e. sets with incomparable Turing degrees strictly between `zeroDegree` and `turingDegreeJump zeroDegree`. |

## References

- S. C. Kleene (1943), *Recursive predicates and quantifiers*, Trans. Amer. Math. Soc. 53, 41–73.
- E. L. Post (1944), *Recursively enumerable sets of positive integers and their decision problems*, Bull. Amer. Math. Soc. 50, 284–316.
- S. C. Kleene and E. L. Post (1954), *The upper semi-lattice of degrees of recursive unsolvability*, Ann. of Math. (2) 59, 379–407.
- A. A. Muchnik (1956), *On the unsolvability of the problem of reducibility in the theory of algorithms* (Russian), Dokl. Akad. Nauk SSSR 108, 194–197.
- R. M. Friedberg (1957), *Two recursively enumerable sets of incomparable degrees of unsolvability (Solution of Post's problem, 1944)*, Proc. Natl. Acad. Sci. USA 43, 236–238.
- P. Odifreddi (1989), *Classical Recursion Theory*, Vol. I, North-Holland, Ch. II and Ch. V.
- R. I. Soare (2016), *Turing Computability: Theory and Applications*, Springer, Ch. 3 and Ch. 7.

## License

MIT (`SPDX-License-Identifier: MIT`). All files in this directory import only
`Mathlib` and sibling modules in `TruthMines.Core.Computability.FriedbergMuchnik`.
