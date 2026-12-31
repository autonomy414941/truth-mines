# Infinite Combinatorics and Partition Calculus

This package opens `TruthMines/Core/SetTheory/` with a universe-polymorphic, pure-MIT
formalization of three classical cornerstones of infinite combinatorics and set-theoretic
partition calculus:

1. **Shanin's Δ-System Lemma** (`DeltaSystem.lean`): both Shanin's finite-set Δ-system lemma for
   every uncountable regular cardinal `κ` (and `ℵ₁`) and its general cardinal Δ-system
   generalization for bounded-cardinality families `< θ` (proved directly via Fodor's pressing-down
   lemma), plus the explicit power-cardinal specialization `κ = (2 ^ λ)⁺`, `θ = λ⁺`.
2. **Infinite Ramsey Theorem and Full Iterated Erdős–Rado Partition Theorem** (`ErdosRado.lean`):
   the ordinary partition relation `κ → (μ)^r_γ`, Ramsey's infinite theorem in cardinal,
   type-level, and unordered-pair (`Sym2`) forms, iterated cardinal exponentiation `exp_r(κ)` and
   its identification with beth numbers `ℶ_r` at `κ = ℵ₀`, and the full iterated Erdős–Rado
   theorem `exp_r(κ)⁺ → (κ⁺)^{r+1}_κ` (with pair and beth-number specializations).
3. **Ulam Matrices, Stationary Splitting, Ideals, and Measures** (`UlamMatrix.lean`): the
   `κ × κ⁺` Ulam matrix on `Set.Iio (Order.succ κ).ord`, Ulam's stationary splitting theorem
   yielding `κ⁺` pairwise disjoint stationary subsets of any stationary subset of `κ⁺`, Ulam's
   theorem that no proper `κ⁺`-complete ideal `I : Order.Ideal (Set α)` on `κ⁺` containing all
   singletons is `κ⁺`-saturated, and Ulam's measure corollaries (no non-trivial atomless
   `{0, 1}`-valued set function with binary disjoint additivity and `< κ⁺` null-union closure, no
   finite real-valued `κ⁺`-additive atomless measure on all subsets of `κ⁺`, and no non-zero finite
   atomless `MeasureTheory.Measure` on `@MeasurableSpace.top α` when `#α = ℵ₁`).

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 without duplicating existing infrastructure or
declaring global orphan instances:

- **Order ideals** (`Mathlib.Order.Ideal`): directly reuses `Order.Ideal (Set α)`,
  `Order.Ideal.IsProper`, `Order.Ideal.isProper_iff_top_notMem`, `Order.Ideal.bot_mem`, and
  `Order.Ideal.sup_mem` for set-theoretic ideals (`IsCardinalComplete` is the ideal-side dual of
  Mathlib's `CardinalInterFilter` in `Mathlib.Order.Filter.CardinalInter`).
- **Club sets, stationary sets, and Fodor's lemma** (`Mathlib.SetTheory.Cardinal.Cofinality.Club`,
  `Mathlib.SetTheory.Cardinal.Cofinality.Enum`): directly reuses `IsClub`, `IsStationary`,
  `IsRegularCardinalOrder`, `Order.enum`, `IsClub.isNormal_enum`, `isStationary_union_iff`,
  `isStationary_iUnion_iff`, and Fodor's pressing-down lemma
  `exists_isStationary_preimage_singleton`.
- **Cardinal and ordinal arithmetic, regularity, and pigeonhole**
  (`Mathlib.SetTheory.Cardinal.{Aleph,Arithmetic,Ordinal,Pigeonhole,Regular}`,
  `Mathlib.SetTheory.Cardinal.Cofinality.Ordinal`): directly reuses `Cardinal.IsRegular`,
  `Cardinal.isRegular_succ`, `Cardinal.isRegular_aleph_one`, `Cardinal.aleph`, `Cardinal.beth`
  (`ℶ_`), `Cardinal.beth_zero`, `Cardinal.beth_add_one`, `Cardinal.lt_power_cof_ord` (König's
  theorem), `Cardinal.infinite_pigeonhole`, `Cardinal.infinite_pigeonhole_card`,
  `Cardinal.infinite_pigeonhole_set`, `Cardinal.card_biUnion_lt_iff_forall_of_isRegular`,
  `Cardinal.sum_lt_of_isRegular`, `Ordinal.ToType.mk`, and `Cardinal.mk_Iio_lt`.
- **Measures and infinite sums** (`Mathlib.MeasureTheory.Measure.{MeasureSpaceDef,Basic}`,
  `Mathlib.Topology.Algebra.InfiniteSum.{Defs,Basic}`): directly reuses `HasSum`,
  `MeasureTheory.Measure`, and `MeasureTheory.measure_iUnion`.

Mathlib v4.35.0 and `TruthMines/Core/` do not contain the Δ-system lemma (finite-set or general
cardinal form), the infinite Ramsey theorem in partition-calculus form, the Erdős–Rado partition
theorem, Ulam matrices, Ulam's stationary splitting theorem, or Ulam's non-saturation / measure
theorems on successor cardinals.

## Modules and Main Declarations

| Module | Main declarations | Standard references |
|---|---|---|
| `DeltaSystem.lean` | `IsDeltaSystem`, `IsFinsetDeltaSystem`, `isFinsetDeltaSystem_iff_isDeltaSystem`, `delta_system_lemma_finset`, `delta_system_lemma_uncountable`, `delta_system_lemma_cardinal`, `delta_system_lemma_pow` | Shanin (1946); Kunen, Ch. II, Thms. 1.5 & 1.6; Jech, Ch. 9, Thms. 9.18–9.19 |
| `ErdosRado.lean` | `PartitionRel`, `PartitionRel.mono`, `PartitionRel.zero`, `PartitionRel.one`, `infinite_ramsey`, `infinite_ramsey_type`, `infinite_ramsey_sym2`, `iterPow`, `iterPow_aleph0`, `erdos_rado`, `erdos_rado_pairs`, `erdos_rado_beth` | Ramsey (1930); Erdős–Rado (1956); Jech, Ch. 9 (beth specialization: Thm. 9.6) |
| `UlamMatrix.lean` | `ulamMatrix`, `ulamMatrix_disjoint_row`, `ulamMatrix_disjoint_col`, `ulamMatrix_compl_iUnion`, `ulamMatrix_compl_card_le`, `ulamMatrix_compl_not_isStationary`, `ulam_stationary_split`, `ContainsSingletons`, `IsCardinalComplete`, `IsCardinalSaturated`, `mem_ideal_of_card_lt`, `iUnion_mem_ideal`, `ulam_ideal_exists_disjoint_positive`, `ulam_ideal_not_saturated`, `ulam_no_two_valued_measure`, `ulam_no_real_measure`, `ulam_no_measure_aleph_one` | Ulam (1930); Kunen, Ch. II, Thm. 6.11 & discussion after Cor. 6.12; Jech, Ch. 8 & Ch. 10 |

## References

- F. P. Ramsey, *On a Problem of Formal Logic*, Proc. London Math. Soc. (2) **30** (1930),
  264–286.
- S. Ulam, *Zur Maßtheorie in der allgemeinen Mengenlehre*, Fundamenta Mathematicae **16**
  (1930), 140–150.
- N. A. Shanin, *A theorem from the general theory of sets*, C. R. (Doklady) Acad. Sci. URSS
  (N.S.) **53** (1946), 399–400.
- P. Erdős and R. Rado, *A partition calculus in set theory*, Bull. Amer. Math. Soc. **62**
  (1956), 427–489.
- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, 1980
  (Chapter II, Sections 1 and 6, including Theorems 1.5, 1.6, 6.11 and the discussion after
  Corollary 6.12).
- T. Jech, *Set Theory*, 3rd Millennium Edition, Springer, 2003 (Chapter 8; Chapter 9, Theorems
  9.6 and 9.18–9.19; Chapter 10).

## License

All Lean files in this directory carry `/- SPDX-License-Identifier: MIT -/` and are pure MIT files
with zero Apache-2.0 `TruthMines/Core/` imports: all external imports are standard Mathlib
modules.
