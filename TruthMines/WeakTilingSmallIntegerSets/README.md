# Weak tiles of at most seven elements in cyclic groups

A subset $A\subset\mathbb Z_N$ *weakly tiles* $\mathbb Z_N$ if some function
$y:\mathbb Z_N\to[0,\infty)$ with $y(0)=1$ satisfies $\mathbf 1_A*y=1$ on
$\mathbb Z_N$. It *tiles* $\mathbb Z_N$ if $A\oplus C=\mathbb Z_N$ for some
$C\subset\mathbb Z_N$. Every nonempty weak tile of $\mathbb Z_N$ of size at
most seven tiles $\mathbb Z_N$ properly. In any cyclic group $\mathbb Z_N$, a
weak tile whose nontrivial cyclotomic divisors are all anchored at a
prime-power divisor satisfies the Coven–Meyerowitz condition `(T1)`, and tiles
$\mathbb Z_N$ whenever $|A|$ is a prime power. In particular, every weak tile
of $\mathbb Z_{p^m}$ tiles $\mathbb Z_{p^m}$ without assuming positive
definiteness. See [`experiments/weak-tiling-small-integer-sets`](../../experiments/weak-tiling-small-integer-sets/README.md).

The formalization works over `ZMod N` and integer/rational cyclotomic
polynomials, avoiding complex Fourier transforms and bypassing Mann's theorem
via an elementary cyclotomic tower reduction to $\mu_7$ and $\mu_{30}$.

- `delsarte_linear_programming_bound` (`DelsarteBound.lean`) proves the cyclic
  Delsarte inequality $|A|\,g(0)\le\sum_n g(n)$ via polynomial convolution
  modulo $X^N-1$.
- `fibre_cover_card_le`, `tiles_of_satisfies_coven_meyerowitz`,
  `satisfiesT1_of_anchored_divisors`,
  `tiles_of_anchored_divisors_and_isPrimePow_card`, and
  `tiles_of_weaklyTiles_prime_pow_modulus` (`FibreCovers.lean`) formalize fibre
  autocorrelation bounds, Coven–Meyerowitz sufficiency in cyclic groups,
  anchored cyclotomic divisors, and all prime-power moduli $\mathbb Z_{p^m}$.
- `cyclotomic_prime_pow_dvd_iff_equidistributed` and `weaklyTiles_descent_lcm`
  (`PrimePowerEquidistribution.lean`) establish prime-power residue
  equidistribution and descent to $N'=\operatorname{lcm}S_N(A)$.
- `primitive_block_seven_or_dvd_thirty` (`CyclotomicTower.lean`) and
  `classify_minVanishing_le_seven` (`VanishingBlocks.lean`) classify all
  minimal vanishing blocks of weight at most seven into $R_2$, $R_3$, $R_5$,
  $R_7$, $R_{5:3}$, $Z_1$, and $Z_2$.
- `hexagon_certificate_contradiction` and `tiles_of_weaklyTiles_card_six`
  (`HexagonCertificate.lean`) settle $|A|\le6$, using the hexagon certificate
  weights $(4,3,1,0,1,3)$ to establish `(T2)` at $|A|=6$.
- `tiles_of_weaklyTiles_card_seven` and `tiles_of_weaklyTiles_card_le_seven`
  (`SevenPointTiles.lean`) settle $|A|=7$ and combine all cases $1\le|A|\le7$.
- `#frontier` (`Questions.lean`) lists `CyclicWeakTilesAtMostSeven`,
  `AnchoredWeakTilesCovenMeyerowitz`, and `PrimePowerModulusWeakTiles` as
  settled.

Run both checks from the repository root.

```sh
lake build TruthMines.WeakTilingSmallIntegerSets
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json \
  TruthMines/WeakTilingSmallIntegerSets/*.lean
```
