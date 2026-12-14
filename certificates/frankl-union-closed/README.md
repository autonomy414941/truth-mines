# Frankl's Union-Closed Sets Conjecture: Boundary-Cover and Beyond-D(L) Certificates

Computational certificate suite accompanying [`TruthMines/UnionClosed/`](../../TruthMines/UnionClosed/README.md) for the lattice-theoretic formulation of Frankl's union-closed sets conjecture on finite upper semimodular and join-distributive (antimatroid) lattices.

## Deterministically Verified Claims (`verify.py`)

1. **`Z3-109` (`|L| = 109`), `TwinZ3-1513` (`|L| = 1,513`), `MeetSepZ3-1841` (`|L| = 1,841`), and `LockerBlowup-2897` (`|L| = 2,897`) — Multi-Deficit Witnesses & Local-Capacity Counterexample**:
   - `Z3-109`: $J(L) \cap D(L) = \emptyset$, $\hat{1}' = \hat{1}$, three minimum-filter elements ($|\uparrow J^*| = 19$) with $|\mathrm{deficit}(J^*)| = 1$, and six rank-4 surpluses $[5, 5, 5, 8, 8, 8]$.
   - `TwinZ3-1513`: $J(L) \cap D(L) = \emptyset$, $\hat{1}' = \hat{1}$, and six verified rank-4 minimum-filter elements ($|\uparrow J^*| = 190$) each with $|\mathrm{deficit}(J^*)| = 3$ and verified maximum `directDeficits` count $1$ (`two_mul_card_upperFilter_le_of_min_upperFilter_of_directDeficits_le_excess` and `two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_of_card_deficit_le_max`).
   - `MeetSepZ3-1841`: $\hat{1}' = \hat{1}$, $J(L) \cap D(L)$ consisting solely of three filter-size-$320$ elements ($\arg\min |\uparrow Q| \cap D(L) = \emptyset$), and six two-deficit minimum-filter elements ($|\uparrow J^*| = 200$) with pairwise meet-separated deficits (`two_mul_card_upperFilter_le_of_min_upperFilter_of_pairwise_inf_not_ge_surplus`).
   - `LockerBlowup-2897` ($n = 16$: $m = 5, k = 3$): unique minimum-filter $J^* = \{a_1, \dots, a_5\}$ ($|J^*| = 5$, $|\uparrow J^*| = 459$) has $|\mathrm{deficit}(J^*)| = 7 > |J^*|$ and $|\mathrm{directDeficits}(J^*, s_*)| = 7 > 1 = \mathrm{deg}(s_*) - 1$ (refuting local pointwise `directDeficits` capacity on `argmin`), yet achieves a verified `7/7` strictly-descending multi-candidate surplus assignment (`two_mul_card_upperFilter_le_of_strictDescent_partial_assignment`) and unconditional double-avoidance certification $7 \le 1 + 164$ (`two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_of_card_deficit_le_one_add_avoid_two` on $\{a_1, a_5\}$).
2. **`CrossGate-19` (`|L| = 19`), `ChainBlowup-28` (`|L| = 28`), `TwinLock-15` (`|L| = 15`), `Locker-251` (`|L| = 251`), and `Relay-186` (`|L| = 186`)**:
   - `CrossGate-19` & `ChainBlowup-28`: universal $D(L)$ membership at $|\max(J(L) \setminus A(L))| = 2$ and sharpness at $3$ ($17/28$).
   - `TwinLock-15`: boundary-cover sharpness $|\partial(\uparrow J)| = 6 < 7 = |\uparrow J|$ at $|\mathrm{deficit}(J)| = 2$ on $\max(J(L))$, with half-size $14 \le 15$ certified via $|\mathrm{nonBoundaryCompl}(J)| = 2$.
   - `Locker-251` & `Relay-186`: verified unique minimum-filter $\{\text{0b1111}\}$ on `Locker-251`, and explicit verification of `directDeficits` overflow $4 > 1$ at `0b111111` (plus lower-ideal matching $17/20$ vs. global boundary covers $44/20$) on non-argmin $J_{\mathrm{chain}}$ alongside unique argmin $J^*$ ($20/8$) on `Relay-186`.
3. **Exhaustive Labeled $m = 4$ Census (`2,479` families: `693` USM + `1,786` non-USM) & Reproducible Fixed-Seed (`seed = 20261214`) Antimatroid Suite (`300 + 200` families)**:
   Explicitly verifies the Master Exact Half-Size Identity (`|L| + |deficit(j)| = 2|↑j| + surplusExcess(j) + |nonBoundaryCompl(j)|`) on **every** join-irreducible across **all `2,479`** labeled $m = 4$ families and **all `500`** seeded antimatroids, strict-descent surplus assignments and order-lowering matchings on all USM / antimatroid minimum-filter elements (`13` multi-deficit `argmin` instances across the suite), and strict $Q \in \mathcal{Q}_e$ compensation on `3/3` negative-boundary maximal $J$.

## Verification

```bash
python3 -E -B -O tools/verify_certificates.py certificates/frankl-union-closed --tier all
```
