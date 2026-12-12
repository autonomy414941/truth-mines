# Zarankiewicz extremal bounds and circulant obstructions

Write $z(n;2)$ for the maximum weight of a rectangle-free $n$ by $n$ binary matrix.
Here a rectangle consists of four ones at the intersections of two distinct rows and two distinct columns.

## Four below the projective-plane order

For every prime power $q$, `zarankiewicz_four_below_plane_exact` proves

$$
z(q^2+q-3;2)=q^3+2q^2-6q+2.
$$

This is [Dybizbański, Dzido and Radziszowski, Conjecture 5](https://arxiv.org/pdf/1303.5475#page=7).
Their Theorem 2 gives the lower bound. [PrimePowerEquality.lean](PrimePowerEquality.lean) verifies it
in finite-field coordinates, including the count after deleting four points and four lines.
[BelowPlane.lean](BelowPlane.lean) proves the upper bound for **every integer** $q\ge 2$.
For example, the formula gives $z(53;2)=401$ and $z(69;2)=594$.

### Proof of the upper bound

[HighRows.lean](HighRows.lean) applies to any threshold $k$. There are $h$ high rows
of degree greater than $k$, with total excess $P$ above $k$ among these rows.
The analogous column counts are $j,Q$. For a column of degree $d$, let $x$ count its
ones in high rows. Counting incidences, ordered pairs and neighbours gives

$$
\sum x=kh+P,\qquad \sum x(x-1)\le h(h-1),\qquad
\sum xd\le(n-1)h+kh+P.
$$

Here take $k=q$, $n=k^2+k-3$ and $E=k^2-3k+3$. A counterexample has at least $kn+E$
ones. Thus $P,Q\ge E$ and the total column deficit below $k$ is at most $Q-E$.

For $k\ge12$, Cauchy's inequality gives $(kh+P)^2\le n(h^2+(k-1)h+P)$.
It gives $Q\le n$ on the transpose. Bounding each $x(k-d)$ by $(k-1)(k-d)_+$
then gives $4h\ge E$. Substituting $E$ and $h$ in turn as lower bounds on $P$
in the Cauchy inequality forces $E-6\le h\le E+5$.

Use the discrete tangent $2px\le x(x-1)+p(p+1)$ with $p=k-3$ on high columns
and $p=k-2$ on the others. Applying the three counts above and writing
$S=(k-1)P-(k-2)h$ and $S'=(k-1)Q-(k-2)j$ gives

$$
2(S-S')+2(k-2)(P-E)+4k-6\le (h-E)(h-E+1)\le 30.
$$

Consequently $S<S'$. Transposition gives the reverse strict inequality.
For $2\le k\le11$ finite certificates use the same three counts.

## Above the projective-plane order

For integers $q\ge3$ and $s\ge0$ put $k=q+1$ and $n=q^2+q+1+s$.
[HalfOrderWindow.lean](HalfOrderWindow.lean) proves

$$
2s\le q\quad\Longrightarrow\quad z(n;2)\le kn.
$$

If $2s<q$, equality requires every row and column to have degree $k$.
No plane existence assumption is needed. The earlier [AbovePlane.lean](AbovePlane.lean)
guaranteed this for $q\ge4$ and $144s+153\le55q$.
For comparison, the [Roman and Chen–Horsley–Mammoliti bounds](https://arxiv.org/pdf/2202.05507#page=2)
for $0\le s<q$ with parameter $k$ give $kn+ns/(2k)$ and $kn+ns(k-1)/(2(k^2-1-s))$ before rounding.

The [signed incidence argument](SignedIncidence.md) balances capped degree deficits
against high columns. It keeps track of pairs having no common neighbour until
they cancel against the transposed estimate. An integer shift gives a family of
upper bounds beyond the window. Combining two shifts,
[BeyondHalf.lean](BeyondHalf.lean) gives $z(n;2)\le kn+2r$ when
$q\ge66$ and $2s=q+r$ for $0\le r\le4$.

| $q$ | $s$ | $n$ | Earlier quadratic upper bound | Signed incidence upper bound |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 3 | 46 | 326 | 322 |
| 7 | 3 | 60 | 482 | 480 |
| 16 | 8 | 281 | 4789 | 4777 |
| 16 | 10 | 283 | 4842 | 4824 |

The first three rows take shift zero and the last takes shift one.
The earlier column uses `zarankiewicz_above_plane_quadratic`.

### Earlier quadratic estimate

For $q\ge4$ and $s<q$ put $g=\max(0,144s+153-55q)$. If a matrix reaches
$kn+E$ ones for a positive integer $E$, then `above_plane_gain` gives

$$
80E<kg,\qquad 12800k^2E<(kg-80E)^2.
$$

In particular, $E(12800k+80g)<kg^2$. The proof sums
$(5(kx-h)-8k(\delta-\eta))^2$ with $\delta=(k-d)_+$ and $\eta=\mathbf{1}_{d>k}$.
The pair count controls the square in $x$ and the neighbourhood bound controls
the mixed moment. Adding the transposed estimate produces a quadratic inequality
in $h+j$. Completing the square eliminates this count.

## Finite bounds

**The order-33 interval is now $195\le z(33;2)\le197$.**
The table below gives the previous incidence bounds. At $q=5,s=2$,
`regular_half_window` forces each rectangle-free matrix reaching 198 ones to be a
symmetric configuration $33_6$. [Kaski and Östergård](https://ajc.maths.uq.edu.au/pdf/38/ajc_v38_p273.pdf#page=2)
excluded this case. The [leave-cycle verifier](../../experiments/zarankiewicz-leave-cycles/)
independently checks the finite premise of the Lean implication
`zarankiewicz_thirtyThree_of_no_configuration`.

| Order | Lower | Upper from [the earlier certificates](https://github.com/tomato414941/truth-mines/pull/157) | Upper from [IncidenceBounds.lean](IncidenceBounds.lean) | Leaps in Bounds upper |
| ---: | ---: | ---: | ---: | ---: |
| 33 | 195 | 199 | **198** | [202](https://leapsinbounds.org/constants/zarankiewicz-33-2/) |
| 34 | 204 | 208 | **206** | [211](https://leapsinbounds.org/constants/zarankiewicz-34-2/) |
| 35 | 213 | 216 | **214** | [221](https://leapsinbounds.org/constants/zarankiewicz-35-2/) |
| 36 | 221 | 225 | **224** | [230](https://leapsinbounds.org/constants/zarankiewicz-36-2/) |
| 37 | 228 | 235 | **233** | [239](https://leapsinbounds.org/constants/zarankiewicz-37-2/) |
| 38 | 238 | 246 | **243** | [247](https://leapsinbounds.org/constants/zarankiewicz-38-2/) |
| 39 | 247 | — | **254** | [256](https://leapsinbounds.org/constants/zarankiewicz-39-2/) |

The lower bounds through order 38 are checked in [TwoSidedBrackets.lean](TwoSidedBrackets.lean).
The lower bound at 39 is from [Leaps in Bounds](https://leapsinbounds.org/constants/zarankiewicz-39-2/).
The external entries were checked on 2026-12-12. In particular, the remaining question at
order 35 is whether a rectangle-free matrix of weight 214 exists.

### Reading a certificate

[IncidenceCuts.lean](IncidenceCuts.lean) interprets $(A,B,C,F,L,U,R,w)$ as a pointwise test

$$
(A+Bk)x+U\mathbf{1}_{d>k}+Rx\mathbf{1}_{d<k}
\le Cx(x-1)+F+L(k-d)_++Bxd.
$$

For $n<k^2$ each high row meets a column of degree below $k$, so the term with
$R$ contributes at least $Rh$ after summing. This is used at order 35.
For proposed weight at least $kn+E$, each cut uses a budget $LQ\le w+Uj$
proved from previous cuts only. Summing and applying the three counts gives

$$
(A+B(k-1))(kh+P)+LE+Rh\mathbf{1}_{n<k^2}
\le Ch(h-1)+Fn+w+B(n-1)h.
$$

The checker tests the first possible excess violating the next budget for each
$1\le h\le n$. Every larger excess fails the same earlier inequality. The final
test must rule out even $P=\max(h,E)$ for each count. Lean checks the lists by
reduction with `rfl`.

To search for cuts, fix $A,B,C,R$ and maximize
$(A+B(k-d)+R\mathbf{1}_{d<k})x-Cx(x-1)$ over the tested $x$ at each $d$.
Use the maximum at $k$ for $F$, its drop at $k+1$ for $U$, and a nonnegative
slope $L$ covering all smaller $d$. Clear denominators and maximize $LP-Uh$
over surviving pairs for the budget. The search can choose cuts greedily.
The proof checks each proposed list independently of how it was found.

## Earlier modules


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

Run the following commands at the repository root to build and audit the incidence arguments.

```bash
lake build TruthMines.ZarankiewiczExtremalBounds.BeyondHalf TruthMines.ZarankiewiczExtremalBounds.PrimePowerEquality
python3 -B tools/verify_lean.py --compiled TruthMines/ZarankiewiczExtremalBounds/{HighRows,AbovePlane,SignedIncidence,BalancedWeights,HalfOrderWindow,BeyondHalf,IncidenceCuts,IncidenceBounds,BelowPlane,PrimePowerEquality}.lean
python3 -E -B -O experiments/zarankiewicz-leave-cycles/verify_configuration.py
```
