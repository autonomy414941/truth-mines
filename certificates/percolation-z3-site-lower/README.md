# Site percolation lower bound on the simple cubic lattice

**Theorem.** The critical probability for Bernoulli site percolation on the
simple cubic lattice satisfies
$$p_c^{\mathrm{site}}(\mathbb{Z}^3) > 0.277874.$$

## Proof outline

The bound strengthens the finite walk-transfer lower bound of
[Ashton's 2026 submission](https://doi.org/10.5281/zenodo.23489793), which certifies
$p_c^{\mathrm{site}}(\mathbb{Z}^3) \ge 0.275908$ via exhaustive enumeration of
neighbour-avoiding walks of length $N = 16$. Here, at length $L = 17$,
intersecting length-2 and length-3 shortcuts are combined into disjoint groups of
at most 6 sites whose exact forbidding probabilities $Q_G(p)$ are evaluated over
all $2^{|G|}$ site configurations.

For each of the 30 two-step nonbacktracking incoming types $t$, deleting the
predecessor sites and their neighbours (except the origin) defines a restricted
percolation probability $\theta_t$, invariant under coordinate reflections on
the 9 axis-pair orbits of sizes $(2, 4, 4, 4, 2, 4, 4, 4, 2)$. Enumerating all
induced length-$L$ tree prefixes in a reflection-covariant parent-priority tree
(`rank_mode = 3`) and applying Harris's inequality yields an entrywise upper
transfer matrix $M(p)$ such that $\theta \le M(p)\theta$. Every elementary
probability and product in `verify.cpp` is rounded **upward** on the exact
integer grid $2^{-60}\mathbb{Z}$, and the final 9×9 row inequalities
$M(p_0)v < v$ are checked with GMP exact integers.

Since all closed-site factors and shortcut-forbidding factors $Q_G(p)$ are
nonincreasing in $p$, any $p \ge p_0 = 0.277850$ satisfies
$M(p) \le (p / p_0)^{17} M(p_0)$ entrywise. At $p_0 = 0.277850$, the maximum
row ratio is
$$\frac{955037103199241065228453249}{956480507111199988221214720} \approx 0.998490921769,$$
and multiplying by $(277874 / 277850)^{17}$ preserves strict contraction
($< 1$) on all 9 rows, proving $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 0.277874$
(since weights are polynomials in $p$, strict contraction holds on a
neighbourhood of $0.277874$).

## Files

- `verify.cpp` — standalone C++20 + GMP verifier enumerating all reflection
  representatives and computing the exact upward-rounded 9×9 transfer matrix
  and GMP contraction verdict.
- `certificate.txt` — recorded output of `./verify 17 3 277850 16 3 6`
  (`6,454,283,451` orbit representatives, `861,083,848,998` full extensions).
- `check_certificate.py` — exact Python integer checker verifying the 9×9
  scaled row inequalities, upward monotonicity scaling, and `--match-certificate`
  binding against `certificate.txt`.
- `replay_and_check.py` — wrapper running the C++20 enumerator, saving its output,
  and passing it to `check_certificate.py --match-certificate certificate.txt`.
- `manifest.toml` — machine-readable verification manifest defining both a `standard` claim (stored certificate and `replay_and_check.py` wrapper controls) and a `heavy` claim (C++20 length-17 enumeration).

## Independent verification

Requires a C++20 compiler with GMP C++ headers (`libgmp-dev`) and Python 3.

```sh
# 1. Exact integer check of the stored length-17 certificate and monotonicity scaling
python3 -E -B -O check_certificate.py certificate.txt \
  --target-ppm 277874 \
  --expected-orbits 6454283451 \
  --expected-extensions 861083848998

# Negative check: 0.277875 fails strict contraction (exits 1)
python3 -E -B -O check_certificate.py certificate.txt --target-ppm 277875

# 2. Build and run the full C++20 enumerator and bind output to certificate.txt (multi-hour heavy computation)
g++ -std=c++20 -O3 -pthread -Wall -Wextra verify.cpp -lgmpxx -lgmp -o /tmp/z3_verify
python3 -E -B -O replay_and_check.py \
  --output /tmp/z3_regenerated.txt \
  --match-certificate certificate.txt \
  --target-ppm 277874 \
  --expected-orbits 6454283451 \
  --expected-extensions 861083848998 \
  -- /tmp/z3_verify 17 3 277850 8 3 6

# Negative check: length 14 at p = 0.277000 does not contract (exits 1)
/tmp/z3_verify 14 3 277000 8 3 6
```

`replay_and_check.py` defaults to `--timeout 42900` (11 h 55 m) unless `--timeout` is passed explicitly. The `workers` argument (`8` above, or `16` on a 16-core host) partitions the
walk enumeration across threads and sums unsigned 128-bit integers, so the
computed matrix and witness vector are independent of thread count.
