# Symmetric `OD(m; 1, 1, m - 2)` Classification, Kiyasu–Yamada–Kumar Quaternary Transfer, and Open Hadamard / Conference Orders

Pure-kernel Lean 4 formalization centered on an **exact classification and universal `m > 4`
nonexistence theorem for symmetric orthogonal designs `OD(m; 1, 1, m - 2)`**, accompanied by a
formalization of the quaternary symmetric Hadamard transfer (Kiyasu 1988; Yamada 1989; Kumar 2026
Theorem B; Đoković–Kotsireas–Kumar–Ó Catháin–Seberry `arXiv:2612.12658` Theorem 13) and `ZMod ℓ`
determinant parity / `(ZMod q)ˣ` arithmetic certificates aligned with the December 2026 census
smallest open orders (`404 = 4 × 101` for skew-Hadamard, `428 = 4 × 107` for symmetric Hadamard,
and `146` for symmetric conference matrices).

## Module Overview

- `SymmetricDesignObstruction.lean` (**Primary Novel Obstruction & Exact Classification**):
  Proves via elementary involution-commutation, anticommutation support analysis, and `3 × 3` trace
  parity that every symmetric orthogonal design `OD(m; 1, 1, m - 2)` over `{0, 1, -1}` satisfies
  `m ≤ 4` (`symmetric_one_one_design_order_le_four`), cannot exist at `m = 1` or `m = 3`
  (`not_isSymmetricOneOneDesign_one`, `not_isSymmetricOneOneDesign_three`), and exists for `m ≥ 1`
  **if and only if** `m = 2` or `m = 4` (`symmetric_one_one_design_exists_iff`, with explicit
  kernel-checked realizations at `m = 2` and `m = 4`). In particular, **no symmetric
  `OD(4n; 1, 1, 4n - 2)` exists for any `n > 1`** (`no_symmetric_one_one_design_of_one_lt`),
  contrasting with skew-type `OD(n; 1, 1, n - 2)` designs (`n = 28, 52, 76, 100, ...` in
  `arXiv:2612.12658`, Table 3 & Theorem 14).
- `Statement.lean` & `Solution.lean`: Core Hadamard/design predicates (`IsPmOne`, `IsHadamard`,
  `IsSymmetricHadamard`, `IsSkewHadamard`, `IsSymmetricOneOneDesign`, `IsYamadaPair`),
  the headline `Claim.*` specifications, and their public proofs.
- `Defs.lean`: Conference and quaternary matrix predicates (`IsConferencePattern`,
  `IsSymmetricConference`, `IsSymmetricQuaternaryHadamard`), skew-core identity `IsSkewHadamard.skewCore_sq`
  (`Sᵀ = -S` and `S² = -(n - 1) I_n`), and Turyn's symmetric quaternary-to-real doubling theorem
  `turynSymmetricDoubling_symmetric_and_orthogonal`.
- `YamadaKiyasuTransfer.lean`: Pure-kernel formalization over `ℤ` of the quaternary symmetric
  transfer `yamadaKiyasu_symmetric_transfer` underlying **Kumar (2026, Theorem B)** and
  **`arXiv:2612.12658` Theorem 13** (from Kiyasu 1988 and Yamada 1989): constructs a real symmetric
  Hadamard matrix of order `4(2n + 1) = 4(q + 2)` from any Yamada symmetric commuting pair `(M, N)`
  of order `n = (q + 1)/2` and any skew-Hadamard matrix of half-order `n + 1 = (q + 3)/2`, with a
  kernel-checked order-`28` realization (`yamadaKiyasu_order_28_exists`, `q = 5`). In
  `arXiv:2612.12658` (Table 1 & Appendix A entry `1711`, code `B`), Russo and Vincent's skew-Hadamard
  matrix of order `856` settles `6844 = 4(1709 + 2)`, leaving `{7516, 8860, 9436, 9532, 9564}` open
  among prime powers `q ≡ 5 (mod 8)` with `4(q + 2) ≤ 10,000`.
- `SymmetrySpectraObstructions.lean`: Scoped arithmetic and finite-group certificates:
  1. `even_cycle_count_of_comm_sq_zmod`: any `c × c` matrix `A` over `ZMod ℓ` (`ℓ` odd prime,
     `(d / ℓ) = -1`) with `A * A = d • 1` has `Even c`.
  2. Kernel-checked `ZMod ℓ` nonresidue tables for `d = 145` (`conferenceWitnesses`, `29` primes),
     `d = -403` (`skew404Witnesses`, `72` primes), and `d = 428` (`symWitnesses`, `72`
     primes), paired with the constrained `f ≤ c` arithmetic split enumeration
     `isAdmissiblePrimeSplit` (note: `f > c` splits such as `(q, c, f) = (19, 20, 48)` at `n = 428`
     lie outside the `f ≤ c` predicate, and bridging matrix automorphisms to `A² = d I_c` is not
     claimed here).
  3. Unconditional `Equiv.Perm (Fin 4)` odd-prime-exponent lemma `odd_prime_perm_fin_four_eq_three`
     (`ℓ` odd prime `⟹ ℓ = 3`) and Lagrange divisibility `normalizer_unit_prime_dvd_pred` in `(ZMod q)ˣ`
     (`ℓ` prime and `k ^ ℓ = 1 ∧ k ≠ 1 ⟹ ℓ ∣ (q - 1)`, forcing `ℓ = 3` at `q = 73`, `ℓ = 5` at `q = 101`, and
     `ℓ = 53` at `q = 107` for any odd prime `ℓ` in `normalizer_unit_forced_prime`).
- `Statement.lean` / `Solution.lean` expose `noSymmetricOneOneDesignTheorem`,
  `symmetric_one_one_design_order_le_four`, `symmetric_one_one_design_exists_iff`,
  `no_symmetric_one_one_design_of_one_lt`, `yamadaKiyasu_symmetric_transfer`, and
  `even_cycle_count_of_comm_sq_zmod`.

## References

- D. Ž. Đoković, I. S. Kotsireas, K. Kumar, P. Ó Catháin, and J. Seberry, *Skew and symmetric
  Hadamard matrices*, `arXiv:2612.12658` (December 8, 2026).
- K. Kumar, *Skew-Hadamard matrices of order 4v are constructed for 106 odd v < 2500, and symmetric
  ones for 85*, Generalised Superintelligence (2026), <https://generalised.si/research/skew-symmetric-hadamard>.
- V. Russo and T. Vincent, *Hunting Hadamards* (2026), <https://hadamards.com>.
- M. Yamada, *Some new series of Hadamard matrices*, J. Austral. Math. Soc. Ser. A **46**(3)
  (1989), 371–383.
- Z. Kiyasu, *Note on Yamada's construction of symmetric Hadamard matrices*, 1988.
- R. J. Turyn, *Complex Hadamard matrices*, in *Combinatorial Structures and their Applications*,
  Gordon and Breach, 1970, pp. 435–437.
