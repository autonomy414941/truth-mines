# Independent contact generator

The replay and observed results are in the [audit record](../../audits.md).

## Algorithm

Write c₀ = bit 0 of y (the neighbour of the x block) and c₁ = bit 13 of x (the neighbour of
the y block). Collecting val by the four kinds of jump gives

    val = A'_{c₀}[x]·V[y] + U[x]·B_{c₁}[y] + 159·U[x₁]·V[y₁] + 100·U[x_D]·V[y_D] + ρ(x, c₀, g, t)

where:

- A'_c[x] = Σ_{i≤14} r_i(x,c)(U[x⊕e_i] − U[x]) − 259·U[x] covers the flips inside x, plus
  the −N(s) terms of the tip birth and the tip death.
- B_c[y] = Σ_{j≤18} r_j(y,c)(V[y⊕e_j] − V[y]) covers the flips inside y. Their f terms
  cancel.
- (x₁, y₁) is the right shift. y₁ depends on y and c₁.
- (x_D, y_D) is the retreat by g. For x ≠ 0, g = ctz(x)+1 ≤ 14, and
  x_D = (x >> g) | (t << (14−g)) with t = y mod 2^g, and
  y_D = (y >> g) | (2^18 − 2^{18−g}).
- ρ = a'_{c₀}[x] + 100 f[x_D] − 100 g D holds the f and D terms.

So for each group (g, c₁, t), the rows x with ctz(x) = g−1 and top bit c₁ against the
columns y ≡ t (mod 2^g) form one matrix product with inner dimension 4·56 = 224. It is
followed by adding the row scalar ρ. The groups partition all x ≠ 0, and there are about
2^(g+1) of them for each g. The 2^18 states with x = 0 (g ≥ 15 or the empty window) are
evaluated directly in `__int128` from the bit rules.

## Exactness

Every row and column table is split into balanced base-2^β (rows) and base-2^γ (columns)
digits |d| ≤ 2^{β−1}, stored as binary64. For each digit pair (p, q), `verify.py` checks
exactly with Python integers that

    S_pq = Σ_{k<224} max_rows |P_p[k]| · max_cols |Q_q[k]| < 2^52.

It uses maxima over the whole tables, so the bound holds for every tile. Every product and
every partial sum of the kernel is then an integer below 2^53. The kernel result is exact
regardless of summation order or FMA contraction (`micro_kernel` in `engine.cpp`, plain
vector FMA loops, no BLAS).

Each C_pq is converted to int64 and combined as Σ C_pq·2^{βp+γq} + ρ in `__int128`, after
checking Σ S_pq·2^{βp+γq} + max|ρ| < 2^125. A digit split is accepted only if it
reconstructs its table exactly. With int32-sized U and V the choice is β = γ = 23 with 2×2
digit pairs.

## Coverage and cross-checks

- The engine counts the states it covers in each retreat class g. The counts must equal
  2^(14−g)·2^18, plus 2^18 for x = 0.
- A 2^32-bit bitmap (atomic OR) must end with every bit set and no bit visited twice.
- About 2,100 fixed-seed states are recomputed three ways and must agree exactly: from the
  tiled run, by the direct `__int128` evaluator, and by `reference.py` with Python
  integers. They cover every (g, c₁) group and every x = 0 retreat depth.
- The reported maximiser is re-evaluated by the reference.
