# A strict density bound for thirteen-block triple coverings

For $3\le k\le v$, covering the triples of $v$ points with at most thirteen
$k$-sets requires **$11v<21k$**. With the affine plane construction,
this gives **$C(2k-c,k,3)=14$ for $c\ge2$ and $k\ge11c$**.

In particular **$C(63,33,3)=C(65,34,3)=C(67,35,3)=C(69,36,3)=14$**.
[SupportLinks.lean](SupportLinks.lean) reduces the fractional problem to
positive weights on at most thirteen supports with total mass 21 and
capacity 11. It proves the inequalities behind the
[finite exclusion](../../experiments/thirteen-block-triple-coverings/support-links.md)
and the resulting covering numbers conditional on that exclusion.
The finite part uses exhaustive enumeration and checked integer prices
outside the Lean kernel.

## Earlier density bounds

For $3\le k\le v$, every covering of all triples of $v$ points by at most
thirteen blocks of size $k$ satisfies **$12v\le23k$**. With the affine
plane construction this gives

$$
C(2k-c,k,3)=14 \qquad (c\ge2,\ k>12c).
$$

[SupportPrices.lean](SupportPrices.lean) reduces a violation to five
degree profiles and proves the inequalities for the certificates.
The [finite verifier](../../experiments/thirteen-block-triple-coverings/verify_support_prices.py)
excludes them by exact dual bounds and an exhaustive intersection search.
See the [proof and replay instructions](../../experiments/thirteen-block-triple-coverings/support-prices.md).
The new offset-three cases are **$C(71,37,3)=C(73,38,3)=C(75,39,3)=14$**.

## The Lean-only bound of $25/13$

[DensityBound.lean](DensityBound.lean) gives $13v\le25k$ and hence
$C(2k-c,k,3)=14$ for $c\ge2$, $k>13c$.

[Gardiner's Theorem 1](https://github.com/renidrag/covering/blob/26628d5f9a21b4262aa6b540163e37c87041d97f/coverings/2k-minus-c-k-3/proof.md)
gives $k\ge25c$ in general and $k\ge59$ at offset three. The
[previous proof here](../../experiments/thirteen-block-triple-coverings/README.md)
gives $2k\ge27c$. For every $c\ge3$ the $25/13$ range includes at least one
further block size, $k=13c+1$. In particular **$C(77,40,3)=14$**.
[Separate results at offsets one and two](../../experiments/thirteen-block-triple-coverings/sources.md)
already give stronger thresholds there.

### Theorems in DensityBound

[DensityBound.lean](DensityBound.lean) proves the following statements.

- `fractional_density_le` bounds the total nonnegative weight of a three-wise
  intersecting family on thirteen labels by $25K/13$ when each label carries
  weight at most $K>0$.
- `thirteen_block_density_le` gives $13v\le25k$ for ordinary triple coverings
  with at most thirteen blocks.
- `coveringNumber3_eq_fourteen_of_density` gives $C(v,k,3)=14$ for
  $3\le k\le v\le 2k-2$ with $25k<13v$.
- `coveringNumber3_eq_fourteen_of_offset` and
  `coveringNumber3_seventy_seven_forty` give the offset family and the
  example above.

The known fractional density $17/9$ is attained by
`fractional_seventeen_ninths_attained` in [AffineAttainment.lean](AffineAttainment.lean).
Whether it is optimal remains open here. The $23/12$ certificate allows equality.

### Proof by counting intersections

Encode a point by the set of blocks containing it, called its support.
Every three supports have a common label. Scale a putative counterexample
to capacity $13$ and total weight $M>25$. The incidence map has thirteen
coordinates, so support compression gives at most thirteen positive weights
with the same total and the same capacity bound.

Call weights at most one light and the rest heavy. Every support has
degree at least six and every heavy support has degree at least seven.
If $h$ heavy supports have total weight $W$, then
$M-13+h\le W\le169-6M<19$, so $h\le6$.
The weight bounds in [WeightProfile.lean](WeightProfile.lean) exclude
$h\le5$ and force six degree-seven heavies and seven degree-six lights.
The strict inequality $7M>169+6$ matters here. In particular the total
light deficit $D=\sum_{s\text{ light}}(1-w_s)$ is less than one.
Any five heavies weigh at most $169/10$, so each heavy weighs at least
$M-7+D-169/10>1+D$.

Let $a_i,b_i$ count light and heavy supports containing label $i$.
Both counts sum to $42$. Set $P=\sum_i a_i^2$ and $Q=\sum_i a_i b_i$.
[ColumnMoments.lean](ColumnMoments.lean) counts these two quantities in two ways.

**Count by pairs of supports.** Distinct supports have combined weight
above one, so they share at least three labels. Indeed, if they shared
only two, these labels would cover every support and count both weights
twice, exceeding their combined capacity. Thus $P\ge168$ and $Q\ge126$.
For each light support $s$, summing the six label loads gives

$$
\sum_{t\ne s} (|s\cap t|-3)w_t \le 78-3M-3w_s \le 3(1-w_s).
$$

Sum over light $s$. Each unordered pair of lights contributes its
excess intersection times the sum of its weights. Each heavy weight
is at least $1+D$. Hence
$P-168+2(1+D)(Q-126)\le6D$.
Since $D<1$, this forces $Q<128$, so the integer $Q$ is at most $127$.
Substitution gives $P+8Q\le1182+4D<1186$.

**Count by labels.** Every label carries more than $12$ weight because the
total load is at least $7M-7>168$ and the other twelve labels carry at
most $156$. Each label also omits more than $12$ weight.
One heavy weighs at most four and two weigh at most seven. Therefore
$b_i\le2$ requires $a_i\ge6$. Applying the same bounds to the omitted
supports gives $b_i\le4$, with $a_i\le1$ when $b_i=4$.

Consequently $(3-b_i)(a_i-1)$ is nonnegative, and at least five
if $b_i\le2$. Its sum is $129-Q\le3$, so every $b_i$ is three or four.
For $b_i=3$, the integer $a_i$ satisfies $(a_i-4)(a_i-5)\ge0$.
For $b_i=4$, one has $a_i\in\{0,1\}$. In both cases

$$
(a_i-4)(a_i-5)+8(b_i-3)a_i\ge20(b_i-3).
$$

Summing gives $P+8Q\ge1186$, a contradiction. This argument uses no
enumeration of support families.

## Module Structure

- `PositiveWeighting.lean` — rescaling and compression at arbitrary positive capacity and mass.
- `SupportLinks.lean` — the capacity-eleven reduction, prefix masses, light caps and signed intersection bound.
- `Defs.lean` — `IsTripleCovering`, `coveringNumber3`, `IsThreeWiseIntersecting`, `labelLoad`,
  `IsFeasibleWeighting`, and `tripleCovering_induces_feasibleWeighting`.
- `SupportCompression.lean` — rescaling and rank-$13$ support compression for the density bounds.
- `WeightProfile.lean` — degree bounds, weight estimates, the forced light and heavy counts,
  and the additional constraints at density $52/27$ used by the earlier DAG proof.
- `SupportPrices.lean` — the five profiles at capacity twelve, the light intersection budget and dual bounds.
- `ColumnMoments.lean` and `DensityBound.lean` — the $25/13$ bound and exact covering numbers.
- `DagChecker.lean` — Structural-recursion decidable DAG verifier (`checkDag`, `checkDagSlice`,
  `checkDag_of_slices`) with explicit bidirectional column-permutation witnesses.
- `UniformOverlapDag.lean` — Kernel-verified $17$-node refutation DAG (`uniformOverlapDag_valid`
  via `by decide +kernel`) for uniform three-overlap light profiles.
- `FourOverlapDagData.lean`, `FourOverlapDagUpper.lean`, `FourOverlapDagLower.lean` —
  Kernel-verified $41$-node refutation DAG (`fourOverlapDag_valid` via `by decide +kernel`) for
  single four-overlap light profiles.
- `DagSoundness.lean` — Soundness of `checkDag` against `ValidSevenSixProfile L C`, proving
  `no_valid_seven_light_six_heavy_profile`.
- `AffineAttainment.lean` — Fiber-lifted $14$-block affine plane coverings of $\mathbb{F}_2^3$ for
  all four residues $k \bmod 4$ and the $17$-point, $13$-block size-$9$ witness.
- `Main.lean` — the earlier $52/27$ obstruction and its consequences, including $C(79,41,3)=14$.
- `Questions.lean` — `@[open_question, search_keys ...]` frontier declarations and settlement
  theorems.

## Verification

The [finite price checks and replay guide](../../experiments/thirteen-block-triple-coverings/support-links.md#exhaustiveness-and-replay)
cover the strict bound of $21/11$. Run the following from the repository root
to include this module in the compiled audit.

```sh
lake build TruthMines.ThirteenBlockTripleCoverings.SupportLinks
```

For the earlier bounds and the full module audit use the following commands.

```sh
lake build TruthMines.ThirteenBlockTripleCoverings.Questions TruthMines.ThirteenBlockTripleCoverings.SupportPrices
python3 tools/verify_lean.py --compiled --json TruthMines/ThirteenBlockTripleCoverings/*.lean
python3 -E -B -O experiments/thirteen-block-triple-coverings/verify_support_prices.py
```
