# Frankl's Union-Closed Sets Conjecture: Boundary-Cover and Beyond-D(L) Certificates

Computational certificate suite accompanying [`TruthMines/UnionClosed/`](../../TruthMines/UnionClosed/README.md) for the lattice-theoretic formulation of Frankl's union-closed sets conjecture on finite upper semimodular and join-distributive (antimatroid) lattices.

## Deterministically Verified Claims (`verify.py`)

1. **`Z3-109` (`|L| = 109`, `|J(L)| = 15`, 9-element ground set — certified beyond `D(L)` and `1'`)**:
   A $\mathbb{Z}_3$-symmetric finite antimatroid in which **both** $J(L) \cap D(L) = \emptyset$ **and** Joshi–Waphare's $\hat{1}' = \bigvee_{q \in J(L)} q_* = \hat{1}$ fail completely, yet:
   - All three minimum-filter join-irreducibles ($|\uparrow J^*| = 19$) have $|\mathrm{deficitUpperFilter}(J^*)| = 1$, directly instantiating the unconditional Lean 4 theorem `TruthMines.UnionClosed.two_mul_card_upperFilter_le_of_min_upperFilter_of_card_deficit_le_one`.
   - Exactly six join-irreducibles—all of rank/size $4$, with sorted boundary surpluses $[5, 5, 5, 8, 8, 8]$—satisfy $|\partial(\uparrow J)| \ge |\uparrow J|$, certifying $2 |\uparrow J| \le |L|$.
2. **`CrossGate-19` (`|L| = 19`), `ChainBlowup-28` (`|L| = 28`, universal sharpness at $|\max(J(L) \setminus A(L))| = 3$), and `Locker-251` (`|L| = 251`)**:
   - `CrossGate-19` contains a $2^3$ Boolean atom sublattice (breadth $\ge 3$, non-planar) with $|J(L) \setminus A(L)| = 4$, $|\max(J(L) \setminus A(L))| = 2$, and $\hat{1}' = \hat{1}$, where **both** maximal non-atoms belong to $D(L)$ with filter sizes $\{2, 4\} \le 9$ (illustrating the universal $D(L)$ strengthening `mem_dl_and_two_mul_card_upperFilter_le_of_card_maxNonAtoms_le_two`).
   - `ChainBlowup-28` has $|\max(J(L) \setminus A(L))| = 3$ in which $\{0, 2\} \in \max(J(L) \setminus A(L))$ simultaneously fails $D(L)$ **and** exceeds $|L| / 2$ ($|\uparrow \{0, 2\}| = 17 > 14$), establishing sharpness of $|\max(J(L) \setminus A(L))| \le 2$ for both universal conclusions on $\max(J(L) \setminus A(L))$ (while other join-irreducibles still satisfy $2 |\uparrow J| \le |L|$).
   - `Locker-251` has all maximum-rank join-irreducibles outside $D(L)$ and unique minimum-filter $J^* = \text{0b1111}$ with $|\mathrm{deficitUpperFilter}(J^*)| = 1$.
3. **Exhaustive Labeled $m = 4$ Intersection-Closed Census (`2,479` distinct labeled families of size $\ge 2$ on $\{0,1,2,3\}$ containing $\{0,1,2,3\}$: `693` upper semimodular + `1,786` non-semimodular) & Reproducible Fixed-Seed (`seed = 20261214`) Antimatroid Suite (`300` general + `200` $\mathbb{Z}_3$-symmetric)**:
   Verifies that every minimum-filter join-irreducible $j^* \in \arg\min_{j \in J(L)} |\uparrow j|$ admits a full **order-lowering boundary-cover matching** ($y \lessdot z = y \sqcup j^* \le x$, implying $|\partial(\uparrow j^*)| \ge |\uparrow j^*|$) across all `693` upper semimodular $m = 4$ families and all `500` seeded antimatroids (`0` failures), whereas `12` of the `1,786` non-semimodular $m = 4$ families violate $|\partial(\uparrow j^*)| \ge |\uparrow j^*|$.

## Verification

```bash
python3 -E -B -O tools/verify_certificates.py certificates/frankl-union-closed --tier all
```
