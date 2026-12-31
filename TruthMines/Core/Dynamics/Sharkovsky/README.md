# Sharkovsky's Theorem, Li–Yorke Period-3 Theorem, and Interval Markov Graphs

This directory formalizes the **Sharkovsky forcing theorem** on the coexistence of periodic orbits
of continuous maps $f : \mathbb{R} \to \mathbb{R}$ (and continuous self-maps of compact
intervals $[a, b] \subseteq \mathbb{R}$), together with the canonical **Sharkovsky linear
order** on $\mathbb{N}_+$, **interval covering / Markov graph** periodic-point
realization machinery, the **Odd Period Theorem** (via Štefan's orbit structure), and
the periodic-point half of the **Li–Yorke Period-3 Theorem**, built directly on top of Mathlib's
`Function.minimalPeriod`, `Function.IsPeriodicPt`, `Set.SurjOn`,
`exists_mem_Icc_isFixedPt_of_surjOn`, `intermediate_value_Icc`,
`Nat.ordCompl`, `Nat.factorization`, and `padicValNat`.
(The realization converse — that every upper set in the Sharkovsky order arises as the
period set of a continuous map, Burns–Hasselblatt Theorems 1.1–1.2 — and the uncountable
scrambled-set half of Li–Yorke 1975 are not included.)

## Gap in Mathlib v4.35.0 and `TruthMines/Core/`

Mathlib v4.35.0 provides the general theory of periodic points (`Function.IsPeriodicPt`,
`Function.minimalPeriod`, `Function.minimalPeriod_iterate_eq_div_gcd`), interval surjectivity
and IVT fixed points (`Set.SurjOn`, `intermediate_value_Icc`,
`exists_mem_Icc_isFixedPt_of_surjOn`), and $p$-adic valuations / prime factorizations
(`Nat.factorization`, `padicValNat`, `Nat.ordCompl`), all reused directly here. Neither
Mathlib v4.35.0 nor `TruthMines/Core/` (whose `Dynamics/` subtree previously contained
only `Ergodic/`) contains the Sharkovsky order, exact interval pullback / Markov-graph
closed-walk periodic-point realization, Li–Yorke's Period-3 Theorem, or Sharkovsky's forcing theorem.

## Modules

| Module | Contents |
|---|---|
| `Order.lean` | Canonical Sharkovsky total order `sharkovskyLE` / `sharkovskyLT` on `ℕ+` (`3 ≼ 5 ≼ 7 ≼ … ≼ 2·3 ≼ 2·5 ≼ … ≼ 2^k·(2m+1) ≼ … ≼ 8 ≼ 4 ≼ 2 ≼ 1`), explicit characterization via `padicValNat 2` and `ordCompl[2]`, and the `SharkovskyOrder` wrapper with `LinearOrder`, `OrderBot` (`⊥ = 3`), and `OrderTop` (`⊤ = 1`). |
| `MarkovGraph.lean` | IVT covering helpers (`surjOn_Icc_of_mem_Icc`, `surjOn_Icc_of_endpoints`) using Mathlib's `Set.SurjOn` and `exists_mem_Icc_isFixedPt_of_surjOn`, exact pullback subinterval and iterated path pullback lemmas, closed-walk periodic-point realization (`exists_periodicPt_of_closed_walk`), and aperiodicity helpers. |
| `OrbitGraph.lean` | Sorted periodic orbit structure `SortedOrbit`, combinatorial Markov graph edges `mEdge` and their covering implication `mEdge_imp_surjOn`, elementary interval separation (`minimalPeriod_eq_or_mem_orbit_of_walk`), low-period forcing (`exists_minimalPeriod_one_of_ge_two`, `exists_minimalPeriod_two_of_four`), self-loop reachability, and the no-shortcut Hamiltonian cycle theorem (`exists_hamiltonian_no_shortcut`) for minimal odd periods. |
| `OddPeriod.lean` | Štefan's complete determination of a minimal odd-period orbit, the Odd Period Theorem (`exists_minimalPeriod_of_odd`), and the Li–Yorke Period-3 Theorem (`period_three_implies_all_periods`, `period_three_implies_all_periods_pnat`). |
| `Theorem.lean` | Iterate period-lifting lemmas via `minimalPeriod_iterate_eq_div_gcd`, powers-of-2 descent (`exists_minimalPeriod_two_pow_of_ge`), the Sharkovsky forcing theorem (`sharkovsky`, `sharkovsky_order`, `sharkovsky_nat`), and compact-interval versions (`sharkovsky_Icc`, `period_three_implies_all_periods_Icc`). |

## Key Declarations

| Declaration | Module | Summary |
|---|---|---|
| `sharkovskyLE`, `sharkovskyLT` | `Order` | Canonical Sharkovsky order on `ℕ+` via `Nat.factorization 2` and `ordCompl[2]`. |
| `sharkovskyLE_iff_padicValNat` | `Order` | Explicit characterization of `sharkovskyLE` in terms of `padicValNat 2` and `ordCompl[2]`. |
| `SharkovskyOrder` | `Order` | Wrapper around `ℕ+` equipped with `LinearOrder`, `OrderBot` (`⊥ = 3`), and `OrderTop` (`⊤ = 1`). |
| `exists_subinterval_image_eq` | `MarkovGraph` | Exact compact pullback subinterval: if `Set.SurjOn f (Icc a b) (Icc c d)` and `f` is continuous on `Icc a b`, then `∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ f '' Icc a' b' = Icc c d`. |
| `exists_periodicPt_of_closed_walk` | `MarkovGraph` | Closed-walk realization (Straffin 1978 / Burns–Hasselblatt 2011): any closed walk of compact intervals under `Set.SurjOn f` is realized by an `n`-periodic point visiting each interval in order. |
| `exists_minimalPeriod_one_of_ge_two`, `exists_minimalPeriod_two_of_four` | `OrbitGraph` | Low-period forcing: minimal period `≥ 2` implies a fixed point; minimal period `4` implies minimal period `2`. |
| `exists_hamiltonian_no_shortcut` | `OrbitGraph` | For a minimal odd period `m ≥ 3`, the Markov graph admits a Hamiltonian cycle through its self-loop with no forward shortcuts and no early return. |
| `exists_minimalPeriod_of_odd` | `OddPeriod` | Odd Period Theorem (Štefan 1977 / Burns–Hasselblatt 2011): odd minimal period `m ≥ 3` implies period `1`, all even periods `≥ 2`, and all odd periods `≥ m`. |
| `period_three_implies_all_periods`, `period_three_implies_all_periods_pnat` | `OddPeriod` | Li–Yorke Period-3 Theorem (1975, periodic-point half): minimal period `3` implies all minimal periods `n ≥ 1`. |
| `sharkovsky`, `sharkovsky_order`, `sharkovsky_nat` | `Theorem` | Sharkovsky forcing theorem (1964) for continuous maps `f : ℝ → ℝ`. |
| `sharkovsky_Icc`, `period_three_implies_all_periods_Icc` | `Theorem` | Sharkovsky's forcing theorem and the periodic-point half of Li–Yorke's Period-3 Theorem for continuous self-maps of a compact interval `Set.Icc a b`. |

## References

- A. N. Sharkovsky, *Coexistence of cycles of a continuous map of the line into itself*, Ukrain. Mat. Zh. 16 (1964), 61–71; English translation in Internat. J. Bifur. Chaos 5 (1995), 1263–1273.
- T.-Y. Li and J. A. Yorke, *Period three implies chaos*, Amer. Math. Monthly 82 (1975), 985–992.
- P. Štefan, *A theorem of Šarkovskii on the existence of periodic orbits of continuous endomorphisms of the real line*, Comm. Math. Phys. 54 (1977), 237–248.
- P. D. Straffin Jr., *Periodic points of continuous functions*, Math. Mag. 51 (1978), 99–105.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press (1995), §15.3, Theorem 15.3.1.
- K. Burns and B. Hasselblatt, *The Sharkovsky theorem: a natural direct proof*, Amer. Math. Monthly 118 (2011), 229–244.
- R. L. Devaney, *An Introduction to Chaotic Dynamical Systems*, 2nd ed., Addison-Wesley (1989), §1.10.

## Related Formalizations

- B. Mehta, *Formalising Sharkovsky's Theorem (Proof Pearl)*, CPP 2023 (Lean 3 formalization of Sharkovsky's forcing theorem).
- `dcposch/sharkovsky-lean` (Lean 4 formalization of the period-three special case).
