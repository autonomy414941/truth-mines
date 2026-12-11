# Erdős–Turán Conjecture on Additive Bases (`TruthMines.ErdosTuranAdditiveBases`)

Pure-kernel Lean 4 formalization of the **Erdős–Turán conjecture on additive bases of order 2**
(Erdős & Turán 1941, *J. London Math. Soc.* 16, 212–215; Erdős Problem #28) and its core
unconditional lower bounds, strict-basis extinction certificates, and method barriers.

## Modules

- `Core.lean`: Defines `repCount A n = #{a ≤ n : a ∈ A ∧ n - a ∈ A}`, `IsAsymptoticBasis2`,
  `IsStrictBasis2`, and `ErdosTuranConjecture`. Proves `erdosTuran_iff_limsup` and the
  non-weakening equivalence `erdosTuran_iff_strictBasis` between asymptotic and strict bases.
- `ParityAndSidonLowerBounds.lean`: Proves parity / Dirac non-constancy obstructions
  (`no_eventually_even_asymptotic_basis`, `no_eventually_constant_asymptotic_basis`),
  Lindström's (1969) explicit Sidon cardinality bound on `[0, k⁴]` (`lindstrom_sidon_bound`),
  and the unconditional lower bound `limsup_repCount_ge_three` (`∀ M, ∃ n ≥ M, 3 ≤ repCount A n`).
- `StrictBasisExtinction.lean`: Formalizes a verified depth-bounded DFS extinction checker
  `dfsExtinct` over `{0, 1}` characteristic prefixes (`dfsExtinct_sound`, `strictBasis_validPrefix`),
  certifying `no_strictBasis_le_four` (`sup repCount A n ≥ 5` for every strict basis of order 2)
  via pure-kernel `rfl` subtrees up to length 57 (4,115 nodes for `K = 4`).
- `BarriersAndModularRuzsa.lean`: Formalizes three structural method barriers:
  1. Two-sided `ℤ`-Sidon finite-window covering (`exists_finite_sidon_covering_int`),
  2. Modular CRT product lifting (`modBasis_prod_lifting` from `modBasisSeven_bounds`), and
  3. Real alternating generating-function sign positivity for `K ≥ 3` (`gf_sign_barrier_positivity`).
- `Questions.lean`: Registers the settled frontier theorems and the open frontier conjectures
  (`ErdosTuranAdditiveBasisConjecture` and `ErdosTuranLimsupAtLeastFour`).

## Transparent Prior-Art Separation

- **Erdős & Turán (1941)**: Formulated the conjecture that `limsup repCount A n = ∞` for every
  asymptotic additive basis `A ⊆ ℕ` of order 2. Still open in full generality.
- **Dirac (1951)**: Proved `repCount A n` cannot be eventually constant for `A ⊆ ℕ`; generalized
  and formalized in `no_eventually_constant_asymptotic_basis`.
- **Lindström (1969)**: Proved the Sidon upper bound `|F| ≤ X^{1/2} + X^{1/4} + 1` on `[0, X]`;
  formalized on `[0, k⁴]` in `lindstrom_sidon_bound` and used to derive `limsup_repCount_ge_three`.
- **Nathanson (2003, *Acta Arith.* 108; 2004, *J. Number Theory* 106)**: Constructed unique
  representation bases on `ℤ` (motivating our finite-window `ℤ`-Sidon obstruction
  `exists_finite_sidon_covering_int`) and finite-prefix König-lemma equivalences.
- **Grekos, Haddad, Helou & Pihko (2003/2004)** and **Borwein, Choi & Chu (2006)**: Proved
  `sup repCount A n ≥ 6` and `sup repCount A n ≥ 8` for strict bases using deeper backtracking
  trees; here we give a fully self-contained pure-kernel Lean 4 extinction certificate for `K ≤ 4`
  (`no_strictBasis_le_four`, `sup ≥ 5`).
- **Sándor (2008)** and **Li & Zhang (2026, *Acta Arith.* 225.2)**: Obtained `liminf ≤ K - 2√K + 1`
  and `limsup > 3` under density `< 1` exceptional sets; unconditional `limsup ≥ 4` remains open
  and is registered as `ErdosTuranLimsupAtLeastFour`.
