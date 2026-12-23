# NEXP versus coNEXP: statement and a census obstruction

Work in progress on a backup branch. Nothing here proves or refutes `NEXP ≠ coNEXP`.

## Files

- [Statement.lean](Statement.lean) states the problem on Mathlib's `Turing.FinTM2`. `InNEXP L` says that membership in `L` has certificates of length at most `2 ^ p(|x|)`, for a polynomial `p`, checked by a deterministic machine in time polynomial in the length of the encoded pair. `NEXPNeCoNEXP` is the open conjecture.
- [Witness.lean](Witness.lean) builds a constant checker, so the empty and the full language are in `NEXP ∩ coNEXP`. This only shows that the definitions can be met by an explicit machine.
- [CensusAdvice.lean](CensusAdvice.lean) treats the census argument in the nondeterministic query model. There are finitely many inputs, each with a block of oracle positions, and the task is to accept exactly the inputs with empty block. `census_works` shows that `card X + 1` advice values suffice. `exists_oracle_defeating_advice` shows that `card X` values do not, for any algorithm with a bound on the negative queries of its accepting paths. `exists_state_defeating_advice` is the adversary argument with the oracle model abstracted to one hypothesis.
- [AlgebraicCensus.lean](AlgebraicCensus.lean) applies that adversary argument when the algorithm may query multiquadratic extensions of the oracle over an arbitrary family of fields. The advice bound is the same.

## Why the census argument

The census argument gives `coNEXP ⊆ NEXP/(n+1)`: the advice is the number of members of the `NEXP` language at length `n`. It is the only known unconditional inclusion between the two classes. The lemmas above say that this advice cannot be shortened by an argument that uses the checker only through oracle queries or through low-degree extension queries. They are the finite step of an oracle construction; the construction over all lengths is not formalized.

## References

- H. Buhrman, L. Fortnow, R. Santhanam, *Unconditional lower bounds against advice*, ICALP 2009.
- S. Aaronson, A. Wigderson, *Algebrization: a new barrier in complexity theory*, ACM TOCT 1 (2009).
- N. Thapen, *On the consistency of stronger lower bounds for NEXP*, Logical Methods in Computer Science 21(4), 2025.
