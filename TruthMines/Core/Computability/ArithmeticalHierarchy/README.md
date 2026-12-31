# The Arithmetical Hierarchy, Post's Theorem, Shoenfield's Limit Lemma, and Friedberg's Jump Inversion Theorem

This package extends `TruthMines/Core/Computability/` with a pure-MIT
formalization of the Kleene–Mostowski arithmetical hierarchy and its central
structural theorems linking quantifier complexity, iterated Turing jumps,
limit computability, and jump inversion:

1. **The Arithmetical Hierarchy** (`Hierarchy.lean`): inductive definitions of
   `IsSigma0 n P` (`Σ⁰_n`), `IsPi0 n P` (`Π⁰_n`), and `IsDelta0 n P`
   (`Δ⁰_n = Σ⁰_n ∩ Π⁰_n`) for predicates `P : ℕ → Prop` anchored at Mathlib's
   `ComputablePred` at level `0` and alternating existential and universal
   quantifiers via `Nat.pair`; complement duality, computable-preimage and
   many-one closure, level inclusions (`Σ⁰_n, Π⁰_n ⊆ Δ⁰_{n+1}`), quantifier
   contraction, Boolean closure, closure under bounded quantification, and the
   level-1 equivalences `Σ⁰_1 ↔ REPred` and `Δ⁰_1 ↔ ComputablePred`.
2. **Post's Theorem, Universal `Σ⁰_n` / `Π⁰_n` Sets, and the Strict Hierarchy
   Theorem** (`PostTheorem.lean`): relativized computable enumerability
   (`REPredIn`), iterated Turing jumps (`iteratedJump`, `iteratedJumpSet`,
   `emptyJumpSet` representing `∅^{(n)}`), the relativized Post complement
   theorem (`charPart_turingReducible_iff_rePredIn_and_compl`), Post's Theorem
   characterizing `Σ⁰_{n+1}` as `REPredIn ∅^{(n)}`, `Δ⁰_{n+1}` as `≤_T ∅^{(n)}`,
   and `∅^{(n)}` as `Σ⁰_n`-complete under `≤_m` (for `n ≥ 1`), universal `Σ⁰_n`
   and `Π⁰_n` binary relations (`exists_universal_sigma0`,
   `exists_universal_pi0`), and strict separation at every level `n ≥ 1`
   (`arithmetical_hierarchy_strict`: `Δ⁰_n ⊊ Σ⁰_n ⊊ Δ⁰_{n+1}`,
   `Δ⁰_n ⊊ Π⁰_n ⊊ Δ⁰_{n+1}`, and `Σ⁰_n ≠ Π⁰_n`).
3. **Shoenfield's Limit Lemma and Friedberg's Jump Inversion Theorem**
   (`LimitAndJumpInversion.lean`): the equivalence of limit computability
   (`LimitComputable P`), `P ≤_T ∅'`, and `P ∈ Δ⁰_2` (`shoenfield_limit_lemma`,
   `limitComputable_iff_isDelta0_two`,
   `limitComputable_iff_turingDegree_le_zeroJump`); and the relativized,
   classical, and iterated Friedberg Jump Inversion Theorems via finite-extension
   forcing (`relativized_friedberg_jump_inversion`: for `B' ≤_T C`, there exists
   `A` with `B ≤_T A` and `A' ≡_T A ⊕ B' ≡_T C`; `friedberg_jump_inversion`;
   `iterated_jump_inversion`; and their `TuringDegree` formulations).

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 and
`TruthMines.Core.Computability.FriedbergMuchnik` without duplicating existing
definitions or theorems:

- **Mathlib `ComputablePred`, `REPred`, `ManyOneReducible` (`≤₀`),
  `Nat.Partrec.Code`, `Primrec`, `Computable`, `TuringReducible` (`≤ᵀ`),
  `TuringEquivalent` (`≡ᵀ`), and `TuringDegree`** (`Mathlib.Computability.RE`,
  `Mathlib.Computability.Reduce`, `Mathlib.Computability.TuringDegree`): reused
  directly throughout.
- **`TruthMines.Core.Computability.FriedbergMuchnik`** (`OracleCode.lean`,
  `TuringJump.lean`): reuses `OracleCode`, `evalOracle`,
  `turingReducible_iff_exists_code`, `evalnBitmask`, `primrec_evalnBitmask`,
  `evalnBitmask_use`, `evalnBitmask_mono`, `charPart`, `prefixMask`,
  `testBit_prefixMask`, `evalnBitmask_sound_charPart`,
  `evalOracle_charPart_iff_exists_evalnBitmask`, `nat_recursiveIn_guard`,
  `turingJoin`, `turingDegree`, `zeroDegree`, `jumpSet`, `turingJump`,
  `turingReducible_turingJump`, `not_turingJump_turingReducible`,
  `turingJump_mono`, and `turingDegreeJump`.

Neither Mathlib v4.35.0 nor existing `TruthMines/Core/` modules formalize the
arithmetical hierarchy (`Σ⁰_n`, `Π⁰_n`, `Δ⁰_n`), iterated Turing jumps
`∅^{(n)}`, Post's Theorem, universal `Σ⁰_n` sets, the Strict Hierarchy Theorem,
Shoenfield's Limit Lemma, or Friedberg's Jump Inversion Theorem.

## Modules

| Module | Contents |
|---|---|
| `Hierarchy.lean` | `IsSigma0`, `IsPi0`, `IsDelta0`; complement duality (`isSigma0_iff_isPi0_not`, `isSigma0_iff_isPi0_compl`); computable-preimage and `≤₀` closure; monotonicity (`mono`, `to_isDelta0_succ`); quantifier contraction (`exists_nat`, `forall_nat`); Boolean closure (`and`, `or`); bounded quantification (`bounded_forall`, `bounded_exists`); level-1 characterizations (`isSigma0_one_iff_rePred`, `isPi0_one_iff_coREPred`, `isDelta0_one_iff_computablePred`). |
| `PostTheorem.lean` | `REPredIn`, `iteratedJump`, `iteratedJumpSet`, `emptyJumpSet`, `prefixMask_turingReducible`, `univREIn`, `rePredIn_iff_manyOne_jumpSet`, relativized Post complement theorem (`charPart_turingReducible_iff_rePredIn_and_compl`), Post's Theorem (`post_emptyJumpSet_isSigma0`, `post_sigma0_iff_rePredIn`, `post_delta0_iff_turingReducible`, `post_sigma0_iff_manyOne_emptyJumpSet`, `post_emptyJumpSet_complete`, `post_emptyJumpSet_not_isPi0`), universal `Σ⁰_n` / `Π⁰_n` relations (`exists_universal_sigma0`, `exists_universal_pi0`), and Post's Strict Hierarchy Theorem (`arithmetical_hierarchy_strict`). |
| `LimitAndJumpInversion.lean` | `LimitComputable`, stagewise `∅'` approximation (`haltingMask`, `primrec_haltingMask`), Shoenfield's Limit Lemma (`shoenfield_limit_lemma`, `limitComputable_iff_isDelta0_two`, `limitComputable_iff_turingDegree_le_zeroJump`), and Friedberg's Jump Inversion Theorem (`relativized_friedberg_jump_inversion`, `friedberg_jump_inversion`, `friedberg_jump_inversion_turingDegree`, `iterated_jump_inversion`, `iterated_jump_inversion_turingDegree`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `IsSigma0`, `IsPi0`, `IsDelta0` | `Hierarchy` | Kleene (1943); Rogers Ch. 14; Soare Ch. 4 | Inductive arithmetical hierarchy `Σ⁰_n`, `Π⁰_n`, `Δ⁰_n` on `ℕ → Prop`. |
| `isSigma0_one_iff_rePred`, `isDelta0_one_iff_computablePred` | `Hierarchy` | Rogers Ch. 14; Soare Ch. 4 | Exact equivalences `Σ⁰_1 ↔ REPred` and `Δ⁰_1 ↔ ComputablePred`. |
| `IsSigma0.bounded_forall`, `IsPi0.bounded_exists` | `Hierarchy` | Rogers Ch. 14; Soare Ch. 4 | Closure of every level `Σ⁰_n`, `Π⁰_n`, `Δ⁰_n` under bounded quantification. |
| `charPart_turingReducible_iff_rePredIn_and_compl` | `PostTheorem` | Post (1948); Soare Ch. 3 | Relativized Post complement theorem: `P ≤_T B ↔ P ∈ RE^B ∧ ¬ P ∈ RE^B`. |
| `post_sigma0_iff_rePredIn`, `post_delta0_iff_turingReducible`, `post_emptyJumpSet_complete` | `PostTheorem` | Post (1948); Soare Ch. 4, Thm. 4.3.2; Rogers Ch. 14 | Post's Theorem: `Σ⁰_{n+1} = RE^{∅^{(n)}}`, `Δ⁰_{n+1} = (≤_T ∅^{(n)})`, and `Σ⁰_n`-completeness of `∅^{(n)}` under `≤_m`. |
| `exists_universal_sigma0`, `exists_universal_pi0`, `arithmetical_hierarchy_strict` | `PostTheorem` | Kleene (1943); Post (1948); Soare Ch. 4 | Universal `Σ⁰_n` / `Π⁰_n` relations and strict separation `Δ⁰_n ⊊ Σ⁰_n ⊊ Δ⁰_{n+1}`, `Σ⁰_n ≠ Π⁰_n` for all `n ≥ 1`. |
| `LimitComputable`, `shoenfield_limit_lemma`, `limitComputable_iff_isDelta0_two` | `LimitAndJumpInversion` | Shoenfield (1959); Soare Ch. 3 §3.6, Ch. 4 | Shoenfield's Limit Lemma: `LimitComputable P ↔ P ≤_T ∅' ↔ P ∈ Δ⁰_2`. |
| `relativized_friedberg_jump_inversion`, `friedberg_jump_inversion`, `iterated_jump_inversion` | `LimitAndJumpInversion` | Friedberg (1957); Soare Ch. 6, Thm. 6.3.1 | Relativized, classical, and iterated Friedberg Jump Inversion (`A' ≡_T A ⊕ ∅' ≡_T C` for `∅' ≤_T C`; `A^{(n)} ≡_T C` for `∅^{(n)} ≤_T C`). |

## References

- S. C. Kleene (1943), *Recursive predicates and quantifiers*, Trans. Amer. Math. Soc. 53, 41–73.
- E. L. Post (1948), *Degrees of recursive unsolvability*, Bull. Amer. Math. Soc. 54, 641–642.
- R. M. Friedberg (1957), *A criterion for completeness of degrees of unsolvability*, J. Symbolic Logic 22, 159–160.
- J. R. Shoenfield (1959), *On degrees of unsolvability*, Ann. of Math. (2) 69, 644–653.
- H. Rogers, Jr. (1967), *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, Ch. 14.
- P. Odifreddi (1989), *Classical Recursion Theory*, Vol. I, North-Holland, Ch. IV–V.
- R. I. Soare (2016), *Turing Computability: Theory and Applications*, Springer, Ch. 3 (§3.6), Ch. 4 (Theorem 4.3.2), and Ch. 6 (Theorem 6.3.1).

## License

MIT (`SPDX-License-Identifier: MIT`). All files in this directory import only
`Mathlib`, sibling modules in `TruthMines.Core.Computability.ArithmeticalHierarchy`,
and pure-MIT modules in `TruthMines.Core.Computability.FriedbergMuchnik`.
