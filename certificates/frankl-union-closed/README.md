# Frankl's Union-Closed Sets Conjecture: Boundary-Cover and Semimodular Separation Certificates

Computational certificate suite accompanying [`TruthMines/UnionClosed/`](../../TruthMines/UnionClosed/README.md) for the lattice-theoretic formulation of Frankl's union-closed sets conjecture on finite upper semimodular and join-distributive (antimatroid) lattices.

## Verified Claims

1. **`Z3-109` (`|L| = 109`, `|J(L)| = 15`, 9-element ground set)**:
   A $\mathbb{Z}_3$-symmetric finite antimatroid (join-distributive upper semimodular lattice) in which **every** join-irreducible element fails the classical Abe–Nakano–Reinhold pointwise cover-complement condition ($J(L) \cap D(L) = \emptyset$), yet exactly six join-irreducibles—all of rank/size $4$, with sorted boundary surpluses $[5, 5, 5, 8, 8, 8]$—satisfy the averaged boundary-cover criterion $|\partial(\uparrow J)| \ge |\uparrow J|$, certifying $2 |\uparrow J| \le |L|$ via `TruthMines.UnionClosed.two_mul_card_upperFilter_antimatroid_le_of_sum_removable`.
2. **`CrossGate-19` (`|L| = 19`, 5-element ground set) and `Blowup-12` (`|L| = 12`, sharpness at $|\max(J(L) \setminus A(L))| = 3$)**:
   - `CrossGate-19` is a non-planar finite antimatroid containing a $2^3$ Boolean atom sublattice (breadth $\ge 3$), $|J(L) \setminus A(L)| = 4 > 3$, and $|\max(J(L) \setminus A(L))| = 2$ (covered by two chains), in which **Joshi–Waphare's global predecessor join $\hat{1}' = \bigvee_{q \in J(L)} q_*$ equals $\hat{1}$** (so Joshi–Waphare 2019, Lemma 2.2 certifies zero elements), whereas `mem_dl_and_two_mul_card_upperFilter_le_of_card_maxNonAtoms_le_two` proves both maximal non-atoms belong to $D(L)$ with filter sizes $|\uparrow m| \in \{2, 4\} \le 9$.
   - `Blowup-12` has $|\max(J(L) \setminus A(L))| = 3$ with a maximal non-atom failing $D(L)$, demonstrating sharpness of the threshold $|\max(J(L) \setminus A(L))| \le 2$ for universal $\max(J(L) \setminus A(L)) \subseteq D(L)$.
3. **`Blowup-28` and `Locker-251`**:
   Finite antimatroids demonstrating that individual maximal join-irreducibles can exceed $|L| / 2$ ($17 / 28 > 1/2$) and that all maximum-rank join-irreducibles can simultaneously fail $D(L)$ while still satisfying $|\partial(\uparrow J)| > |\uparrow J|$.
4. **Exhaustive Labeled $m = 4$ Intersection-Closed Census (`2,479` distinct labeled families of size $\ge 2$ on $\{0,1,2,3\}$ containing $\{0,1,2,3\}$: `693` upper semimodular + `1,786` non-semimodular)**:
   Confirms $\max_{j \in J(L)} (|\partial(\uparrow j)| - |\uparrow j|) \ge 0$ across all 2,479 labeled families, and verifies that the **Minimum-Filter Boundary-Cover Property** ($\forall j^* \in \arg\min_{j \in J(L)} |\uparrow j|,\; |\partial(\uparrow j^*)| \ge |\uparrow j^*|$) holds across all `693` upper semimodular families (and all witnesses above) with `0` failures while failing on `12` of the `1,786` non-semimodular families.

## Verification

```bash
python3 -E -B -O tools/verify_certificates.py certificates/frankl-union-closed --tier all
```
