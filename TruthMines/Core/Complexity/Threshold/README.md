# Threshold circuits, `TC⁰` and `NC¹`

Lean namespace `TruthMines.Core.Complexity.Threshold`. Import [FormulaEvaluation](FormulaEvaluation.lean) for everything, or [Circuit](Circuit.lean) alone for the model and the two classes.

Everything here is classical. Nothing in this directory decides whether `TC⁰ = NC¹`; that question is open. The directory states it in Lean and reduces it to one explicit language.

- [Circuit](Circuit.lean) defines the circuit model: a topologically ordered gate DAG on `n` Boolean inputs with `NOT` gates and unbounded fan-in threshold gates `Th_t`, which accept when at least `t` of their input wires are true. `AND`, `OR`, `MAJORITY` and the constants are instances. A wire may enter a gate several times, which acts as a positive integer weight, so `Circuit.wires` counts wires with multiplicity. Depth counts threshold gates on a longest input-to-output path; negations are free.
  - `TC0`: languages `L ⊆ {0,1}*` for which constants `d`, `c` exist such that every length `n` has a circuit of depth at most `d` with at most `n ^ c + c` gates and wires deciding the words of length `n`.
  - `NC1`: the same with fan-in at most two, depth at most `c * ⌊log₂ n⌋ + c` and at most `n ^ c + c` gates. A threshold gate on at most two wires is a constant, the identity, `AND` or `OR`.
- [Formula](Formula.lean) defines Boolean formulas over binary `AND`/`OR`, `NOT` and constants, the composition `Dag.plug` of gate DAGs, and the layout `BForm.toCircuit` of a formula of depth `D` as a fan-in two circuit of depth at most `D` with fewer than `2 ^ (D + 1)` gates.
- [CarrySave](CarrySave.lean) builds `BForm.thrForm t k fs`, a formula accepting when at least `t` of the `k` formulas `fs` accept, of depth at most `16 * Nat.size k + 3` above the deepest of them. It is carry-save addition (Wallace 1964, Ofman 1962): layers of full adders replace three numbers by two, a balanced tree of such layers adds the `k` bits in depth `O(log k)`, and the final comparison is expanded by cases on `2 * Nat.size k` digit formulas.
- [Inclusion](Inclusion.lean) unfolds a threshold circuit into a formula, replacing each gate by `thrForm`, and proves `TC0_subset_NC1`.
- [FormulaEvaluation](FormulaEvaluation.lean) defines `NandTreeLang`, the words on which the complete binary `NAND` tree of height `⌊log₂ |w|⌋` accepts, and proves that it is complete for the question.

## Main theorems

```lean
import TruthMines.Core.Complexity.Threshold.FormulaEvaluation
open TruthMines.Core.Complexity.Threshold

#check @Circuit.exists_fanIn_two
#check TC0_subset_NC1                  -- TC0 ⊆ NC1
#check nandTreeLang_mem_NC1            -- NandTreeLang ∈ NC1
#check NC1_subset_TC0_of_nandTreeLang  -- NandTreeLang ∈ TC0 → NC1 ⊆ TC0
#check TC0_eq_NC1_iff                  -- TC0 = NC1 ↔ NandTreeLang ∈ TC0
```

`Circuit.exists_fanIn_two`: a threshold circuit of depth `d` whose gates have fan-in at most `k` is equivalent to a circuit of fan-in at most two and depth at most `(16 * Nat.size k + 4) * d + 1`.

`TC0_eq_NC1_iff`: `TC⁰ = NC¹` holds exactly when balanced `NAND`-tree evaluation has polynomial-size constant-depth threshold circuits. The forward direction is `nandTreeLang_mem_NC1`. For the converse, a fan-in two circuit of depth `D` unfolds into a formula of depth at most `36 D + 1`, which is a complete `NAND` tree of twice that height with literals and constants at its leaves (`embed`, `eval_embed`); substituting these leaves into a threshold circuit for the tree adds one layer of gates (`Circuit.subst`).

## Scope

The inclusion `TC⁰ ⊆ NC¹` and the completeness of formula evaluation for `NC¹` under projections are textbook facts (see for example Vollmer, *Introduction to Circuit Complexity*, Springer 1999, Chapters 1 and 4). The constants `16` and `36` are those of this construction and are not optimized.

The classes are non-uniform. `TC⁰` is defined with unweighted threshold gates and polynomially many wires, which is the usual class: a weighted threshold gate with arbitrary integer weights is computed by a polynomial-size depth-two circuit of such gates (Goldmann, Håstad and Razborov, *Computational Complexity* 2 (1992), 277–300). That simulation is not formalized here.
