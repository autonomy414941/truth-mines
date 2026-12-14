# Frankl's Union-Closed Sets Conjecture: Boundary-Cover and Beyond-D(L) Certificates

Computational certificate suite accompanying [`TruthMines/UnionClosed/`](../../TruthMines/UnionClosed/README.md) for the lattice-theoretic formulation of Frankl's union-closed sets conjecture on finite upper semimodular and join-distributive (antimatroid) lattices.

## Deterministically Verified Claims (`verify.py`)

1. **`Z3-109` (`|L| = 109`, `|J(L)| = 15`), `TwinZ3-1513` (`|L| = 1,513`, `|J(L)| = 30`), and `MeetSepZ3-1841` (`|L| = 1,841`, `|J(L)| = 33`) — Single- and Multi-Deficit Witnesses Beyond Known `D(L)` / `1'` Criteria**:
   - `Z3-109`: $J(L) \cap D(L) = \emptyset$, $\hat{1}' = \hat{1}$, three minimum-filter elements ($|\uparrow J^*| = 19$) each with $|\mathrm{deficit}(J^*)| = 1$ (`two_mul_card_upperFilter_le_of_min_upperFilter_of_card_deficit_le_one`), and six rank-4 certified elements with sorted surpluses $[5, 5, 5, 8, 8, 8]$.
   - `TwinZ3-1513`: $J(L) \cap D(L) = \emptyset$, $\hat{1}' = \hat{1}$, and **all six minimum-filter elements ($|J^*| = 4$, $|\uparrow J^*| = 190$) have $|\mathrm{deficit}(J^*)| = 3 \ge 2$**—unconditionally certified in Lean 4 by **both** the Shared-Surplus Direct-Deficit Layer Theorem (`two_mul_card_upperFilter_le_of_min_upperFilter_of_directDeficits_le_excess`, with $|\mathrm{directDeficits}(J^*, s)| \le 1$ on every surplus $s$) **and** the Antimatroid Complement-Slack Theorem (`two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_of_card_deficit_le_max`, $3 \le \max(2, 4)$).
   - `MeetSepZ3-1841`: $\hat{1}' = \hat{1}$, only three elements in $J(L) \cap D(L)$ (all at filter size $320 > 200$, so $\arg\min_{Q \in J(L)} |\uparrow Q| \cap D(L) = \emptyset$), and **all six minimum-filter elements ($|\uparrow J^*| = 200$) have $|\mathrm{deficit}(J^*)| = 2$ with pairwise meet-separated deficits** (`two_mul_card_upperFilter_le_of_min_upperFilter_of_pairwise_inf_not_ge_surplus`).
2. **`CrossGate-19` (`|L| = 19`), `ChainBlowup-28` (`|L| = 28`), `TwinLock-15` (`|L| = 15`), `Locker-251` (`|L| = 251`), and `Relay-186` (`|L| = 186`)**:
   - `CrossGate-19`: breadth-3 non-planar witness with $|\max(J(L) \setminus A(L))| = 2$ and $\hat{1}' = \hat{1}$ where both maximal non-atoms belong to $D(L)$.
   - `ChainBlowup-28`: sharpness of $|\max(J(L) \setminus A(L))| \le 2$ at $3$ ($\{0, 2\}$ has $|\mathrm{deficit}| = 8$ and fails both $D(L)$ and $2|\uparrow J| \le |L|$ at $17/28$).
   - `TwinLock-15`: maximal $J = \{0, 2\}$ has $|\mathrm{deficit}(J)| = 2$ and $|\partial(\uparrow J)| = 6 < 7 = |\uparrow J|$, establishing sharpness of $|\mathrm{deficit}(j)| \le 1$ for the *boundary-cover inequality* $|\uparrow j| \le |\partial(\uparrow j)|$ on $\max(J(L))$, while `nonBoundaryCompl(J)` ($|\{\emptyset, \{1\}\}| = 2 \ge |J| - 1$) still certifies the *half-size bound* $2 \times 7 = 14 \le 15$ (`two_mul_card_upperFilter_antimatroid_le_of_maximal_of_card_deficit_le_max`).
   - `Locker-251` & `Relay-186`: unique minimum-filter $\{J^*\} = \{\text{0b1111}\}$ on `Locker-251`, and separation of non-argmin maximal $J_{\mathrm{chain}}$ (lower-ideal matching $17/20$ and direct-deficit overflow $4 > 1$, yet global boundary covers $44/20$) from unique global argmin $J^*$ ($20/8$, direct-deficit layer bound satisfied) on `Relay-186`.
3. **Exhaustive Labeled $m = 4$ Census (`2,479` families: `693` USM + `1,786` non-USM) & Reproducible Fixed-Seed (`seed = 20261214`) Antimatroid Suite (`300 + 200` families)**:
   Verifies the Master Exact Half-Size Identity on every join-irreducible, the Direct-Deficit Layer Capacity (`|\mathrm{directDeficits}(J^*, s)| \le \mathrm{deg}(s) - 1`) across **all** `693` USM $m = 4$ families and **all** `500` seeded antimatroids (`0` failures on `argmin`), strict $Q \in \mathcal{Q}_e$ compensation on `3/3` negative-boundary maximal $J$, and `12` multi-deficit `argmin` instances.

## Verification

```bash
python3 -E -B -O tools/verify_certificates.py certificates/frankl-union-closed --tier all
```
