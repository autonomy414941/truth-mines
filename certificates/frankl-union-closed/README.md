# Frankl's Union-Closed Sets Conjecture: Boundary-Cover and Beyond-D(L) Certificates

Computational certificate suite accompanying [`TruthMines/UnionClosed/`](../../TruthMines/UnionClosed/README.md) for the lattice-theoretic formulation of Frankl's union-closed sets conjecture on finite upper semimodular and join-distributive (antimatroid) lattices.

## Deterministically Verified Claims (`verify.py`)

1. **`Z3-109` (`|L| = 109`, `|J(L)| = 15`), `TwinZ3-1513` (`|L| = 1,513`, `|J(L)| = 30`), and `MeetSepZ3-1841` (`|L| = 1,841`, `|J(L)| = 33`) — Single- and Multi-Deficit Witnesses Beyond `D(L)` and `1'`**:
   - `Z3-109` (9-element $\mathbb{Z}_3$-symmetric antimatroid): $J(L) \cap D(L) = \emptyset$, $\hat{1}' = \hat{1}$, three minimum-filter elements ($|\uparrow J^*| = 19$) each with $|\mathrm{deficit}(J^*)| = 1$ (instantiating `two_mul_card_upperFilter_le_of_min_upperFilter_of_card_deficit_le_one`), and six rank-4 certified elements with sorted surpluses $[5, 5, 5, 8, 8, 8]$.
   - `TwinZ3-1513` (12-element $\mathbb{Z}_3$-symmetric twin-orbit lift): $J(L) \cap D(L) = \emptyset$, $\hat{1}' = \hat{1}$, and **all six minimum-filter elements ($|\uparrow J^*| = 190$) have $|\mathrm{deficit}(J^*)| = 3 \ge 2$**, certified via the Exact Weighted Fiber Surplus Identity (`card_boundaryCovers_add_deficit_eq_upperFilter_add_sum_surplusExcess`) and order-lowering matching.
   - `MeetSepZ3-1841` (12-element $\mathbb{Z}_3$-symmetric lift): **all six minimum-filter elements ($|\uparrow J^*| = 200$) have $|\mathrm{deficit}(J^*)| = 2$ with pairwise meet-separated deficits** ($\forall x_1 \neq x_2 \in \mathrm{deficit}(J^*),\; \forall s \in \mathrm{surplus}(J^*),\; \neg(s \le x_1 \sqcap x_2)$), directly instantiating the unconditional Lean 4 multi-deficit theorem `two_mul_card_upperFilter_le_of_min_upperFilter_of_pairwise_inf_not_ge_surplus`.
2. **`CrossGate-19` (`|L| = 19`), `ChainBlowup-28` (`|L| = 28`), `TwinLock-15` (`|L| = 15`, sharpness at $|\mathrm{deficit}(j)| = 2$), `Locker-251` (`|L| = 251`), and `Relay-186` (`|L| = 186`)**:
   - `CrossGate-19`: breadth-3 non-planar witness with $|\max(J(L) \setminus A(L))| = 2$ and $\hat{1}' = \hat{1}$ where both maximal non-atoms belong to $D(L)$.
   - `ChainBlowup-28`: sharpness of $|\max(J(L) \setminus A(L))| \le 2$ at $3$ ($\{0, 2\}$ fails both $D(L)$ and $1/2$ at $17/28$).
   - `TwinLock-15` (6-element antimatroid): maximal $J = \{0, 2\}$ has $|\mathrm{deficit}(J)| = 2$ (chained deficits) and $|\partial(\uparrow J)| = 6 < 7 = |\uparrow J|$, proving **exact sharpness of $|\mathrm{deficit}(j)| \le 1$ on $\max(J(L))$** (`two_mul_card_upperFilter_le_of_maximal_supIrred_of_card_deficit_le_one`) while verifying strict $Q \in \mathcal{Q}_2$ compensation ($|\uparrow Q| = 2 < 7$).
   - `Locker-251`: verified unique minimum-filter $\{J^*\} = \{\text{0b1111}\}$ with $|\mathrm{deficit}(J^*)| = 1$.
   - `Relay-186`: separates lower-ideal shared-surplus collision on maximal $J_{\mathrm{chain}}$ (matching $17/20$ vs. global boundary covers $44/20$) from unique global argmin $J^*$ ($20/8$).
3. **Exhaustive Labeled $m = 4$ Intersection-Closed Census (`2,479` families: `693` USM + `1,786` non-USM) & Reproducible Fixed-Seed (`seed = 20261214`) Antimatroid Suite (`300 + 200` families)**:
   Separately reports (a) exact Weighted Fiber Surplus Identity checks on every join-irreducible, (b) non-tautological strict $Q \in \mathcal{Q}_e$ (`Q \neq J`, $|\uparrow Q| < |\uparrow J|$) compensation on **every** maximal join-irreducible with negative boundary surplus $|\partial(\uparrow J)| < |\uparrow J|$, and (c) multi-deficit minimum-filter count ($|\mathrm{deficit}(J^*)| \ge 2$).

## Verification

```bash
python3 -E -B -O tools/verify_certificates.py certificates/frankl-union-closed --tier all
```
