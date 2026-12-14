# Frankl's Union-Closed Sets Conjecture: Boundary-Cover Certificates

Computational certificate suite accompanying [`TruthMines/UnionClosed/`](../../TruthMines/UnionClosed/README.md) for the lattice-theoretic formulation of Frankl's union-closed sets conjecture on finite upper semimodular and join-distributive (antimatroid) lattices.

## Verified Claims

1. **`Z3-109` (`|L| = 109`, `|J(L)| = 15`, 9-element ground set)**:
   A $\mathbb{Z}_3$-symmetric finite antimatroid (join-distributive upper semimodular lattice) in which **every** join-irreducible element fails the classical Abe–Nakano–Reinhold pointwise cover-complement condition ($J(L) \cap D(L) = \emptyset$), yet six rank-4 join-irreducibles satisfy the averaged boundary-cover criterion $|\partial(\uparrow J)| - |\uparrow J| \in \{+5, +8\} > 0$, certifying $2 |\uparrow J| \le |L|$ via `TruthMines.UnionClosed.Antimatroid.two_mul_card_upperFilter_antimatroid_le_of_sum_removable`.
2. **`Blowup-28` and `Locker-251`**:
   Finite antimatroids demonstrating that individual maximal join-irreducibles can exceed $|L| / 2$ ($17 / 28 > 1/2$) and that all maximum-rank join-irreducibles can simultaneously fail $D(L)$ while still satisfying $|\partial(\uparrow J)| > |\uparrow J|$.
3. **Exhaustive $m = 4$ Lattice Census (`2,479` lattices: `693` upper semimodular + `1,786` non-semimodular)**:
   Confirms $\max_{j \in J(L)} (|\partial(\uparrow j)| - |\uparrow j|) \ge 0$ across all 2,479 finite intersection-closed lattices on four generators.

## Verification

```bash
python3 -E -B -O tools/verify_certificates.py certificates/frankl-union-closed --tier all
```
