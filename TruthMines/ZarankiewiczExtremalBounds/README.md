# Zarankiewicz Extremal Bounds and Circulant Obstructions

Pure-kernel Lean 4 formalization of **six consecutive new upper-bound records** on the symmetric
rectangle-free Zarankiewicz numbers $z(n; 2)$ (`OEIS A072567` / `A001197`) for $33 \le n \le 38$,
certified two-sided brackets, an unstratified LP relaxation separation barrier, and prime-order
circulant construction obstructions for $z(n; 2)$ and $z(29; 3)$.

## Summary of Main Certified Bounds

| Order $n$ | Certified Lower Witness | New Certified Upper Bound | Prior Best Published Upper Bound | Improvement $\Delta$ | Unstratified Coupled-LP Barrier |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $33$ | $195$ | **$199$** | $202$ (Roman $203$) | $-3$ | $201$ |
| $34$ | $204$ | **$208$** | $211$ (Roman $212$) | $-3$ | $210$ |
| $35$ | $213$ | **$216$** | $221$ (Roman $221$) | $-5$ | $220$ |
| $36$ | $221$ | **$225$** | $230$ (Roman $230$) | $-5$ | $230$ |
| $37$ | $228$ | **$235$** | $239$ (Roman $240$) | $-4$ | $239$ |
| $38$ | $238$ | **$246$** | $247$ (Roman $249$) | $-1$ | $247$ |

## Module Structure

- **`Defs.lean`**: Boolean `n × n` matrices (`BinaryMatrix`), `RectangleFree` ($K_{2,2}$-freeness),
  `ThreeByThreeFree` ($K_{3,3}$-freeness), row/column degrees, submatrix ordered-pair capacity
  inequalities, division-free Roman tangent bounds, single-row neighborhood degree-load bounds,
  and pair-slack degree exclusion.
- **`StratifiedRomanFarkas.lean`**: Downward weight-monotonicity (`exists_rectangleFree_exact_ones`),
  high/low row-degree block stratification (`R_high`, `R_low` split at threshold $d_0$), restricted
  Roman submatrix tangent capacities on `R_high × Fin n` and `R_low × Fin n`, and the exact integer
  Farkas dual certificate engine (`zarankiewicz_upper_of_stratified_farkas`).
- **`LowerBandUpperRecords.lean`**: Pure-kernel `rfl` verification of stratified Roman–Farkas
  dual certificates proving $z(33; 2) \le 199$, $z(34; 2) \le 208$, and $z(35; 2) \le 216$.
- **`UpperBandUpperRecords.lean`**: Pure-kernel `rfl` verification of stratified Roman–Farkas
  dual certificates proving $z(36; 2) \le 225$, $z(37; 2) \le 235$, and $z(38; 2) \le 246$.
- **`TwoSidedBrackets.lean`**: Pure-Boolean structural witness verifier (`zarankiewicz_lower_of_grid`)
  certifying explicit rectangle-free binary matrices of weights $195, 204, 213, 221, 228, 238$ and
  assembling all six sharpened two-sided brackets.
- **`UnstratifiedHierarchyBarriers.lean`**: Soundness of the unstratified coupled row/column
  degree-distribution, bivariate degree-incidence, and neighborhood-load relaxation
  (`rectangleFree_induces_unstratifiedFlow`), together with exact integer feasible flows of weights
  $201, 210, 220, 230, 239, 247$ proving strict hierarchy separation at every $33 \le n \le 38$.
- **`CirculantObstructions.lean`**:
  1. Exact equivalence between rectangle-freeness of `circulantMatrix n S` and cyclic difference
     packings (`|S|(|S| - 1) ≤ n - 1`), forcing circulant weight $\le 6n$ for all $1 \le n \le 42$
     and proving strict non-circulant gain at $n = 35, 36, 37, 38$.
  2. Unconditional degree-twelve obstruction for $z(29; 3)$ (`|S| ≤ 11`, total weight $\le 319$
     for all $29 \times 29$ $K_{3,3}$-free circulants) via the discrete cubic secant inequality
     $36 d \le d(d - 1)(d - 2) + 120$ summed over all $28$ nonzero shifts (`4752 > 4680`).
  3. Complete reflection-symmetric / Hankel degree-eleven obstruction for $z(29; 3)$ (`|S| ≤ 10`,
     total weight $\le 290 < 318$), normalizing all reflection-invariant $11$-subsets of $\mathbb{Z}/29\mathbb{Z}$
     to $\binom{13}{4} = 715$ cases hit by $26$ explicit $3 \times 3$ all-ones blocks.
- **`Questions.lean`**: `@[open_question]` frontier registry entries for settled records, LP and
  circulant barriers, and open exact-value problems on $z(35; 2)$ and $z(29; 3)$.

## Verification

All eight Lean modules compile with `-DwarningAsError=true -DautoImplicit=false` using only the
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero
`native_decide`, and default `maxHeartbeats` / `maxRecDepth`.
