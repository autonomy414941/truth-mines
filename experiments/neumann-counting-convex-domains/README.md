# Neumann eigenvalues of convex domains: explicit growth of the counting function, and a constant above Kröger's

Let `Ω ⊂ R^d` be a nonempty bounded convex open set, `d ≥ 2`, and let `0 = μ_1 < μ_2 ≤ μ_3 ≤ …` be the
eigenvalues of the Neumann Laplacian on `Ω`, with multiplicity. Write
`N(λ) = #{j : μ_j ≤ λ}`, `N⁻(λ) = #{j : μ_j < λ}`, `ω_d` for the volume of the unit ball,
`C_W = ω_d / (2π)^d` for the Weyl constant, and `j_d` for the first positive zero of the Bessel
function `J_{d/2−1}`. So `j_2 = 2.4048…`, `j_3 = π`, and `j_d = d/2 + O(d^{1/3})`.

For all `d ≥ 2`, `j_d ≥ π√d / 2`: the unit ball lies in the cube `(−1, 1)^d`, whose first Dirichlet
eigenvalue is `d π² / 4`, and the first Dirichlet eigenvalue of the unit ball is `j_d²`. Hence
`(4 j_d / π)² ≥ 4d > 1`, `(π / (16 j_d))² ≤ 1/(64 d) < 1/4`, `u_d = (π / (12 j_d))² ≤ 1/(36 d) < 1`, and
`ε_d = u_d / (2 − u_d) < 1`.

## Results

**Theorem 1 (distribution of the eigenvalues).** For every nonempty bounded convex open `Ω ⊂ R^d` and all
`k ≥ l ≥ 2`,

    (π / (8 j_d))² ((k/(l−1))^{1/d} − 1)² μ_l  ≤  μ_k  ≤  (4 j_d / π)² (2⌈k/l⌉ − 1)² μ_l,

and `μ_{l+1} ≤ (8 j_d / π)² μ_l`. In particular, for all `k ≥ l ≥ 2`,

    (π / (16 j_d))² (k/l)^{2/d} μ_l  ≤  μ_k  ≤  (12 j_d / π)² (k/l)² μ_l,

and `μ_{2l} ≤ (12 j_d / π)² μ_l`. In the numbering that starts at the first positive eigenvalue, the
simplified two-sided bound holds with `μ_k, μ_l` replaced by `μ_{k+1}, μ_{l+1}` for `k ≥ l ≥ 1`, and
`μ_{2l+1} ≤ (12 j_d / π)² μ_{l+1}` for `l ≥ 1`.

**Theorem 2 (counting bound).** With `u_d` and `ε_d` as above, for every
nonempty bounded convex open `Ω ⊂ R^d` and every `λ > 0`,

    N⁻(λ) ≥ (1 + ε_d) · (2/(d+2)) · C_W |Ω| λ^{d/2}.

Equivalently, `μ_{k+1} ≤ ((d+2) / (2(1+ε_d)))^{2/d} · 4π² (k / (ω_d |Ω|))^{2/d}` for all `k ≥ 1`. (For the
converse put `k = N⁻(λ)`, so that `μ_{k+1} ≥ λ`.)

| `d` | `j_d` | `(8 j_d/π)²` | `(12 j_d/π)²` | `ε_d` | Kröger `2/(d+2)` | Theorem 2 `(1+ε_d) 2/(d+2)` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2.404826 | 37.50 | 84.38 | 0.005961 | 0.500000 | 0.502981 |
| 3 | π | 64 | 144 | 1/287 | 0.400000 | 0.401394 |
| 4 | 3.831706 | 95.21 | 214.21 | 0.002340 | 0.333333 | 0.334113 |
| 5 | 4.493409 | 130.93 | 294.59 | 0.001700 | 0.285714 | 0.286200 |
| 6 | 5.135622 | 171.03 | 384.81 | 0.001301 | 0.250000 | 0.250325 |

### What is new and what is not

Theorem 1. Funano numbers the eigenvalues from the first positive one (arXiv:2305.04398: `λ_k` is the
`k`-th positive eigenvalue; arXiv:2603.16135 and arXiv:2511.18043: `0 = μ_0 < μ_1 ≤ …`), so his index
`k` is the index `k + 1` here. In his numbering:

* `λ_{k+1} ≲ d⁴ λ_k` (arXiv:2305.04398, Theorem 1.2), proved on `Ω` itself with a Voronoi partition and
  the Payne–Weinberger inequality. He conjectured `λ_{k+1} ≲ λ_k` with no dependence on the dimension.
* `(c d¹⁰)^{-1} (k/l)^{2/d} μ_l ≤ μ_k ≤ c d¹⁰ (k/l)² μ_l` for `k ≥ l` (arXiv:2603.16135, Theorem 1.1),
  proved by a reduction to an orthotope (a John-type result and domain monotonicity) and a convex
  partition of the orthotope that is built by induction on the dimension.
* For planar convex domains, `μ_k ≲ (k/l)² μ_l` and `μ_k ≳ (k/l) μ_l` (arXiv:2511.18043).
* For `l = 1`, bounds with no dependence on the dimension: `λ_k ≤ 641 k² λ_1` (Liu, arXiv:1405.2213)
  and `λ_k ≳ k^{2/d} λ_1` (Funano, arXiv:2310.02938, from results of Milman and of Cheng and Li). Both
  are stated for closed manifolds of nonnegative Ricci curvature, Liu's also for compact Alexandrov
  spaces of nonnegative curvature. Funano applies the lower bound to convex domains.

Apart from Liu's 641, the constants in these results are universal and are not given numerically.
Theorem 1 has the form of the two-sided bound of arXiv:2603.16135 for all `k ≥ l ≥ 1` in Funano's
numbering, with explicit constants that grow like `d²`: `(8 j_d/π)² ≈ 1.6 d²` and
`(16 j_d/π)² ≈ 6.5 d²` for large `d`. For `l = 1` and large `d` it is weaker than the bounds with no
dependence on the dimension, where those apply. The proof works on `Ω` itself, as in
arXiv:2305.04398: a Voronoi partition with the Payne–Weinberger inequality from above, and Filonov's
Theorem 3.2 from below. The step that differs is the choice of the scale from the lower eigenvalue,
followed by Step 2 below, which adds points instead of bounding their number. Tang and Zhang
(arXiv:2607.05388) have the sharp bounds 4 and 9 for the ratios of the second and third positive
eigenvalues to the first; Theorem 1 does not reach those. Bucur, Gentile and Henrot
(arXiv:2604.13246) refine Kröger's 1999 bounds in terms of the diameter; those are not the 1992 bound
in terms of the volume that Theorem 2 concerns.

Theorem 2. Pólya's conjecture is the bound with the constant 1 in place of `(1+ε_d) 2/(d+2)`. Kröger
(1992) proved the constant `2/(d+2)` for every bounded domain with discrete Neumann spectrum. The gain
of Theorem 2 is small. Read it as an explicit constant, not as a step towards the constant 1.

* In the plane Theorem 2 is weaker than Filonov's bound `N(λ) ≥ |Ω| λ / (2√3 j_2²)` for convex
  domains, which is `1.2545` times Kröger's bound. Filonov notes that his method does not improve
  Kröger's bound for `d ≥ 3`.
* Frank and Larson (arXiv:2410.04769, Theorem 1.2) prove, for every `d`, that there is `γ < 1` with
  `Σ_j (λ − μ_j)_+^γ ≥ L^sc_{γ,d} |Ω| λ^{γ+d/2}` for all bounded convex `Ω` and all `λ ≥ 0`. Since
  `N(λ) λ^γ ≥ Σ_j (λ − μ_j)_+^γ`, this gives `N(λ) ≥ L^sc_{γ,d} |Ω| λ^{d/2}`, and
  `L^sc_{γ,d} / C_W > 2/(d+2)` for `γ < 1`. So a constant above Kröger's for convex domains already
  follows from their theorem. Their paper gives no numerical value of `γ` (Remark 1.3(b) says that
  the constants can in principle be tracked). Theorem 2 gives a number, by a short argument.
* The prior-art search of 2026-12-03 found no published explicit constant above `2/(d+2)` for
  convex domains in dimension `d ≥ 3`.

The proofs below are not formalized in Lean. See "Review" for their status.

## Ingredients

Four known results are used. `Ω ⊂ R^d` is nonempty, bounded, convex and open.

**(K) Kröger's inequality for the Riesz mean** (Kröger 1992; in this form Laptev 1997). For all
`λ ≥ 0`, `Σ_j (λ − μ_j)_+ ≥ (2/(d+2)) C_W |Ω| λ^{1+d/2}`.

Proof sketch. Let `φ_1, …, φ_N` be real orthonormal eigenfunctions for the eigenvalues `μ_j ≤ λ`. For
`ξ ∈ R^d` put `a_j(ξ) = ∫_Ω e^{iξ·x} φ_j(x) dx` and `h_ξ = e^{iξ·x} − Σ_{j≤N} a_j(ξ) φ_j`. The function
`h_ξ` is orthogonal to `φ_1, …, φ_N`, so `∫_Ω |∇h_ξ|² ≥ λ ∫_Ω |h_ξ|²`. Both sides are computed with the
weak form of the eigenvalue equation, and the inequality becomes
`(λ − |ξ|²) |Ω| ≤ Σ_{j≤N} (λ − μ_j) |a_j(ξ)|²`. Integrate over `|ξ|² ≤ λ`. The left side gives
`(2/(d+2)) ω_d |Ω| λ^{1+d/2}`. On the right, `λ − μ_j ≥ 0` and
`∫_{R^d} |a_j(ξ)|² dξ = (2π)^d` by Plancherel.

**(PW) Payne–Weinberger inequality** (Payne and Weinberger 1960; Bebendorf 2003 for the proof in
every dimension). If `D ⊂ R^d` is a bounded convex open set of diameter `δ` and `v ∈ H¹(D)` has mean
zero on `D`, then `∫_D |∇v|² ≥ (π²/δ²) ∫_D v²`.

**(F) Filonov's lemma** (Filonov, arXiv:2309.01432, Theorem 3.2, stated and proved there for every
`d ≥ 2`; it refines Lemma 3.1 of Funano, arXiv:2202.03598, which has `c_0 d²` in place of `j_d²`).
If the points `x_1, …, x_n ∈ Ω` have mutual distances at least `2r`, then
`μ_n ≤ (j_d / r)²`, that is, `N((j_d / r)²) ≥ n`.

Proof. Let `f` be the radial profile of the first Dirichlet eigenfunction of the ball of radius `r`:
`f > 0` on `[0, r)`, `f(r) = 0`, `f' ≤ 0`, and `w_i(y) = f(|y − x_i|)` satisfies
`−Δ w_i = (j_d / r)² w_i` in `B_i = B(x_i, r)`. Extend `w_i` by zero. It is Lipschitz, so its
restriction to `Ω` lies in `H¹(Ω)`. The set `Ω ∩ B_i` is bounded, convex and open, hence a Lipschitz
domain, and `w_i` is smooth on its closure. Green's formula on `Ω ∩ B_i` gives

    ∫_{Ω∩B_i} |∇w_i|² = (j_d / r)² ∫_{Ω∩B_i} w_i² + ∫_{∂Ω∩B_i} w_i ∂_ν w_i,

because `w_i = 0` on `∂B_i`. At almost every boundary point `y ∈ ∂Ω` there is an outer normal `ν`, and
`∂_ν w_i = f'(|y − x_i|) (y − x_i)·ν / |y − x_i| ≤ 0`, since `(y − x_i)·ν ≥ 0` for a convex set that
contains `x_i`. Hence `∫_Ω |∇w_i|² ≤ (j_d / r)² ∫_Ω w_i²`. The open balls `B_i` are pairwise disjoint,
so the `w_i` span an `n`-dimensional subspace of `H¹(Ω)` on which the Rayleigh quotient is at most
`(j_d / r)²`. The min-max principle gives `μ_n ≤ (j_d / r)²`.

**(SW) Szegő–Weinberger inequality** (Szegő 1954 for `d = 2`, Weinberger 1956). `μ_2(Ω) ≤ μ_2(B)`
for the ball `B` with `|B| = |Ω|`. The coordinate function `x_1` is a trial function on the ball of
radius `R` with Rayleigh quotient `(d+2)/R²`, so `μ_2(Ω) ≤ (d+2) (ω_d / |Ω|)^{2/d}`.

## Proofs

A set of points is `ρ`-separated if its mutual distances are at least `ρ`. A `ρ`-separated subset of
`Ω` is maximal if no point of `Ω` can be added. It is finite because `Ω` is bounded.

**Step 1 (partition bound).** If `P = {p_1, …, p_M}` is a maximal `ρ`-separated subset of `Ω`, then
`N⁻(π² / (4ρ²)) ≤ M`.

By maximality every `y ∈ Ω` has `|y − p_k| < ρ` for some `k`. Let `Ω_i` be the set of `y ∈ Ω` that
are strictly closer to `p_i` than to every other point of `P`. Each `Ω_i` is open, convex and not
empty, the `Ω_i` are pairwise disjoint, and they cover `Ω` up to a set of measure zero. A point
`y ∈ Ω_i` has `|y − p_i| ≤ |y − p_k| < ρ`, so `Ω_i` has diameter at most `2ρ`. Put `t = π² / (4ρ²)` and
suppose `N⁻(t) > M`. The span `E` of the eigenfunctions with `μ_j < t` has dimension more than `M`, so
some `v ∈ E`, `v ≠ 0`, has mean zero on every `Ω_i`. Since `v|_{Ω_i} ∈ H¹(Ω_i)`, (PW) gives
`∫_Ω |∇v|² = Σ_i ∫_{Ω_i} |∇v|² ≥ (π² / (4ρ²)) Σ_i ∫_{Ω_i} v² = t ∫_Ω v²`. But `v ∈ E` means
`∫_Ω |∇v|² < t ∫_Ω v²`. This is a contradiction.

**Step 2 (adding points).** Let `P ⊂ Ω` be `ρ`-separated with `M ≥ 2` points, and `s > 0`.

* If `(2L+1) s ≤ ρ` for an integer `L ≥ 0`, then `Ω` contains `(L+1) M` points that are `s`-separated.
* If `2s ≤ ρ`, then `Ω` contains `M + 1` points that are `s`-separated.

For each `i` choose `k(i) ≠ i` and let `e_i` be the unit vector from `p_i` towards `p_{k(i)}`. The
points `p_i + a s e_i`, `a = 0, …, L`, lie on the segment `[p_i, p_{k(i)}]`, because `L s < ρ`, so they
lie in `Ω`. Two of them with the same `i` are at distance at least `s`. For `i ≠ k` the triangle
inequality gives `|(p_i + a s e_i) − (p_k + b s e_k)| ≥ ρ − 2Ls ≥ s`. For the second claim add the
single point `p_1 + s e_1` to `P`: its distance to `p_1` is `s` and to every other `p_k` at least
`ρ − s ≥ s`.

**Step 3 (three growth inequalities).** For all `λ, t > 0` and every integer `L ≥ 1`:

    (G1)  N⁻(π² λ / (16 j_d² (2L+1)²)) ≤ max(1, N(λ) / (L+1)),
    (G2)  N(λ) ≥ N⁻(π² λ / (64 j_d²)) + 1   whenever   N⁻(π² λ / (64 j_d²)) ≥ 2,
    (G3)  N⁻(λ) ≤ (1 + (8 j_d / π) √(λ/t))^d N(t).

For (G1) put `s = 2 j_d / √λ` and `ρ = (2L+1) s`, and let `P` be a maximal `ρ`-separated subset with
`M` points. Step 1 gives `N⁻(π² / (4ρ²)) ≤ M`, and `π² / (4ρ²) = π² λ / (16 j_d² (2L+1)²)`. If `M = 1`
this is the claim. If `M ≥ 2`, Step 2 gives `(L+1) M` points that are `2r`-separated with
`r = j_d / √λ`, and (F) gives `N(λ) ≥ (L+1) M`. (G2) is the same with `ρ = 2s` and the second claim of
Step 2. For (G3) let `P'` be a maximal `ρ'`-separated subset with `ρ' = π / (2√λ)` and `Q` a maximal
`σ`-separated subset with `σ = 2 j_d / √t`. Step 1 gives `N⁻(λ) ≤ |P'|`, and (F) gives `|Q| ≤ N(t)`.
Every point of `P'` is at distance less than `σ` from a point of `Q`. The points of `P'` at distance
less than `σ` from a fixed `q ∈ Q` are centres of disjoint balls of radius `ρ'/2` inside the ball
`B(q, σ + ρ'/2)`, so there are at most `(1 + 2σ/ρ')^d` of them. Hence `|P'| ≤ (1 + 2σ/ρ')^d |Q|`, and
`2σ/ρ' = (8 j_d / π) √(λ/t)`.

**Proof of Theorem 1.** Let `k ≥ l ≥ 2`. Upper bound: put `L = ⌈k/l⌉ − 1`. If `L = 0` then `k = l`, and
the bound holds because `(4 j_d / π)² ≥ 1`.
Otherwise take `t > μ_l`, so `N⁻(t) ≥ l ≥ 2`, and apply (G1) with `λ = 16 j_d² (2L+1)² t / π²`. It gives
`N(λ) ≥ (L+1) l ≥ k`, that is `μ_k ≤ λ`. Let `t` decrease to `μ_l`. The bound `μ_{l+1} ≤ (8 j_d/π)² μ_l`
follows from (G2) in the same way. Lower bound: for `λ > μ_k` and `0 < t < μ_l`, (G3) gives
`k ≤ N⁻(λ) ≤ (1 + (8 j_d/π) √(λ/t))^d (l − 1)`. Let `λ` decrease to `μ_k` and `t` increase to `μ_l`.

The simpler forms follow from `2⌈k/l⌉ − 1 ≤ 2k/l + 1 ≤ 3k/l` and from two cases. If
`(k/(l−1))^{1/d} ≥ 2`, then `(k/(l−1))^{1/d} − 1 ≥ (k/l)^{1/d} / 2`. Otherwise `(k/l)^{2/d} < 4` and
`μ_k ≥ μ_l ≥ (k/l)^{2/d} μ_l / 4`, and `(π/(16 j_d))² < 1/4`. For the indexing that starts at the first
positive eigenvalue use `⌈(k+1)/(l+1)⌉ ≤ ⌈k/l⌉` and `(k+1)/l ≥ k/l`. The bound
`μ_{2l+1} ≤ (12 j_d/π)² μ_{l+1}` is the upper bound for the pair `(2l+1, l+1)`, for which
`⌈(2l+1)/(l+1)⌉ = 2`.

**Proof of Theorem 2 when `N(λ) ≥ 2`.** Let `N = N(λ)` and `m = N⁻(u_d λ)`. (G1) with `L = 1` gives
`m ≤ N/2`. The `m` eigenvalues below `u_d λ` each contribute at most `λ` to the Riesz mean, and the
other `N − m` eigenvalues up to `λ` each contribute at most `(1 − u_d) λ`. With (K),

    (2/(d+2)) C_W |Ω| λ^{1+d/2} ≤ Σ_{j≤N} (λ − μ_j) ≤ mλ + (N − m)(1 − u_d)λ ≤ N λ (1 − u_d/2).

Hence `N(λ) ≥ (1 − u_d/2)^{-1} (2/(d+2)) C_W |Ω| λ^{d/2}`, and `(1 − u_d/2)^{-1} = 1 + ε_d`.

**Proof of Theorem 2 when `N(λ) = 1`.** Then `λ < μ_2`, and (SW) gives `|Ω| λ^{d/2} < (d+2)^{d/2} ω_d`.
So

    (1 + ε_d)(2/(d+2)) C_W |Ω| λ^{d/2} < (1 + ε_d) / A_d,   A_d = (2π)^d (d+2)^{1−d/2} / (2 ω_d²).

Now `A_d = 2^{d−1} Γ(d/2+1)² (d+2)^{1−d/2}`, `A_2 = 2`, `A_3 = 9π/(4√5) = 3.16…`, and
`A_{d+2} / A_d = (d+2) ((d+2)/(d+4))^{d/2} ≥ (d+2)(1 − d/(d+4)) = 4(d+2)/(d+4) > 1` by Bernoulli's
inequality. So `A_d ≥ 2 > 1 + ε_d` for all `d ≥ 2`, and the right side is less than `1 = N(λ)`.

The two cases give the bound for `N(λ)` and every `λ > 0`. The right side is continuous in `λ` and
`N⁻(λ)` is the limit of `N(t)` as `t` increases to `λ`, so the bound holds for `N⁻(λ)`. For the
eigenvalue form take `λ = μ_{k+1}`, where `N⁻(λ) ≤ k`.

### Why Theorem 2 needs an extra input

Kröger's inequality (K) alone cannot give a constant above `2/(d+2)` for the counting function. Put
`p = d/2`, `c = (2/(d+2)) C_W |Ω|` and `a = c^{-1/p}`, and let `n(s) = 1` for `0 ≤ s < a` and
`n(s) = 1 + ⌊(p+1) c s^p⌋` for `s ≥ a`. This step function has `∫_0^λ n(s) ds ≥ c λ^{p+1}` for all
`λ ≥ 0`, which is (K) for a list of numbers with counting function `n`: for `λ ≤ a` because
`c λ^p ≤ 1`, and for `λ ≥ a` because `n(s) ≥ (p+1) c s^p` and `a = c a^{p+1}`. But its count below `a`
is `1 = c a^p`, so no constant above `c` holds for it. (G1) with `L = 1` is the extra input for convex
domains: it bounds the number of eigenvalues below `u_d λ` by half of those up to `λ`. It fails for
disconnected sets: for five disjoint cubes, `N⁻` equals 5 on an interval where (G1) would require at
most `5/2`.

## What the script checks

`verify_counting_bound.py` uses the standard library only. It tests the statements on examples. It
is not a proof.

1. Constants. It computes `j_d` from the power series in floating point for `d ≤ 40`, and confirms each
   value by an exact sign change of the series within `10⁻⁹` in rational arithmetic. Beyond `d = 40`
   the floating-point sum loses the zero to cancellation, so the function refuses those dimensions;
   the proofs use `j_d ≥ π√d/2` there. It checks `j_3 = π`, `j_2 = 2.4048255577`, `j_d ≥ π√d/2` for
   `d ≤ 40`, and that the series is positive at `π√d/2` in exact arithmetic for `2 ≤ d ≤ 200`, which
   the bound requires and does not prove. It prints the constants, and checks `A_d ≥ 2` and
   `A_{d+2}/A_d ≥ 4(d+2)/(d+4)` for `2 ≤ d < 200`.
2. Convex domains with a closed-form Neumann spectrum: boxes in dimensions 2, 3 and 4 (cubes, flat
   boxes and thin boxes), the right isosceles triangle, a prism over it, and the unit ball of `R^3`.
   For each it checks (K) at every eigenvalue, (G1) with `L = 1` at every eigenvalue, all three bounds
   of Theorem 1 for every pair `k ≥ l ≥ 2`, and Theorem 2. For boxes it also checks that the grid of
   points allowed by (F) never has more points than there are eigenvalues, and that a partition into
   equal boxes allowed by (PW) never has fewer pieces than there are eigenvalues. Box spectra are
   exact rational numbers in units of `π²`, and in dimension 3 the ratio `u_3 = 1/144` is exact.
3. Controls. The doubling inequality with the constant 4 fails on a thin box. (G1) and the upper
   bound of Theorem 1 fail on five disjoint cubes. The lower bound of Theorem 1 fails on a made-up
   list of 3000 equal eigenvalues. Two points at distance `2.5 s` give new points closer than `s` in
   Step 2.
4. Step 2 on random convex polytopes in `R^2` and `R^3`: the new points stay in the polytope and the
   doubled set is `ρ/3`-separated.
5. (F) for slabs in `R^3`: the Rayleigh quotient of the ball eigenfunction restricted to a slab is at
   most `π²/r²` when the centre lies in the closed slab (seven cases). Control: it exceeds `π²/r²` for
   three half-spaces that miss the centre. For a slab that misses the centre the quotient can be
   smaller than `π²/r²`; the reviewer's example `1/6 ≤ z ≤ 1/3` has `0.756 π²/r²`.

On these domains the least value of `N / (C_W |Ω| λ^{d/2})` is `1.04` (a rectangle), in line with
Pólya's conjecture, and the largest ratio `μ_{2m}/μ_m` is 9 (thin boxes). So the examples do not show
how far the constants are from the truth.

## Reproduce

```bash
python3 -O -B experiments/neumann-counting-convex-domains/verify_counting_bound.py
python3 -O -B -m unittest discover -s experiments/neumann-counting-convex-domains -v
```

The script runs in about 20 seconds.

## Open

* Funano's conjecture `μ_{k+1} ≲ μ_k` with no dependence on the dimension stays open. The factor
  `j_d²` in Theorem 1 comes from (F): a ball of radius `r` centred in `Ω` has first Dirichlet
  eigenvalue `j_d²/r²`.
* The best constant `C` in `μ_{2m} ≤ C μ_m`, `m ≥ 2`, for convex domains is at least 9 (`μ_4 / μ_2` of
  a thin needle). Theorem 1 gives `144` in dimension 3.
* Theorem 2 loses in two places. Its proof cuts the Riesz mean at the single level `u_d λ`; cutting at
  the levels given by (G1) for `L = 1, 2, …` improves `ε_d` a little when `N(λ) ≥ 3`. And (G1) only
  uses one-dimensional growth of the packing numbers. A growth inequality that uses the volume of `Ω`
  would give more.
* Frank and Larson's `γ < 1` has no published value. Tracking it would give a second explicit
  constant to compare with Theorem 2.

## Prior work

`prior-work.md` is the report of `tools/check_prior_art.py`. Every venue answered and the tool kept no
hit for its five queries, which says little, because the tool matches whole queries. The check that
carries weight is the reading below: a search agent read these sources on 2026-12-03 (arXiv HTML
versions) and reported these statements.

* N. Filonov, arXiv:2309.01432 (Comm. Pure Appl. Math. 78 (2025) 537–544). Theorem 1.1 is the planar
  bound. Theorem 3.2, for every `d`: "Under the assumptions of Theorem 3.1 we have
  μ_l ⩽ j²_{d/2−1} r^{−2}", where Theorem 3.1 is Funano's lemma for `l` points of a convex domain at
  mutual distances at least `2r`, and the paper says "We refine this inequality." After formula (3.5):
  "So, the bound (3.5) does not improve the Kröger bound (1.2) for d ⩾ 3."
* R. L. Frank, S. Larson, arXiv:2410.04769 (Comm. Pure Appl. Math. 79 (2026) 762–822). Theorem 1.2 and
  Remark 1.3 as described above. The paper does not state the consequence for the counting function.
* R. L. Frank, S. Larson, P. Pfeiffer, arXiv:2502.02388. Improved Berezin–Li–Yau and Kröger
  inequalities for Riesz means of order `γ ≥ 1`, with a factor that tends to 1 as `λ → ∞`.
* X. He, R. Jiang, F. Lin, Z. Wang, arXiv:2610.19455. The "Enhanced Neumann Pólya inequality" adds a
  boundary term to Pólya's bound and is proved for classes of domains for which Pólya's conjecture
  holds (strip-tiling domains, balls, thin products, some tiling domains). No statement about
  Kröger's constant for convex domains.
* Z. Gan, R. Jiang, F. Lin, arXiv:2507.20330. An improved Kröger inequality for the Riesz mean with a
  correction that decays as `λ → ∞`.
* K. Funano, arXiv:2305.04398 (v2). "We denote by λ_k(Ω) the k-th positive Neumann eigenvalues of the
  Laplacian on Ω." Theorem 1.2: "λ_{k+1}(Ω) ≲ n⁴ λ_k(Ω)" for bounded convex domains with piecewise
  smooth boundary, and the conjecture `λ_{k+1}(Ω) ≲ λ_k(Ω)`.
* K. Funano, arXiv:2603.16135. Numbering "0 = μ₀(Ω) < μ₁(Ω) ≤ μ₂(Ω) ≤ ⋯". Theorem 1.1: "for any k ≥ l we
  have (1/(c n¹⁰))(k/l)^{2/n} μ_l(Ω) ≤ μ_k(Ω) ≤ c n¹⁰ (k/l)² μ_l(Ω)", with a universal constant `c`.
  Method: "We first reduce the problem to the case of an orthotope utilizing domain monotonicity and
  standard convex geometry. Secondly we find a 'nice' convex partition of the orthotope … we
  inductively construct a partition to generalize for higher dimension".
* K. Funano, arXiv:2511.18043. Planar convex domains, numbering from `μ₀ = 0`: Theorem 1.1
  "μ_k(Ω) ≲ (k/l)² μ_l(Ω)" and Theorem 1.2 "μ_k(Ω) ≳ (k/l) μ_l(Ω)" for `k ≥ l`, constants not given.
* K. Funano, arXiv:2310.02938. Theorem 1.1, for closed manifolds of nonnegative Ricci curvature:
  "λ_k(M) ≳ k^{2/n} λ₁(M)", from results of Milman and of Cheng and Li. It quotes Liu's bound
  "λ_k(M) ≲ k² λ₁(M)".
* S. Liu, arXiv:1405.2213, "An optimal dimension-free upper bound for eigenvalue ratios". Abstract
  only: on "a closed weighted Riemannian manifold with nonnegative Bakry-Émery Ricci curvature" the
  ratio of the `k`-th to the first eigenvalue "is dominated by 641k²", and the result extends to compact
  Alexandrov spaces of nonnegative curvature. Whether the paper states it for Neumann eigenvalues of
  convex domains was not read.
* K. Funano, arXiv:2202.03598 (v5), Lemma 3.1: an `r`-separated set of `l + 1` points in a convex
  domain has `r ≤ 45n/√λ_l`. Theorem 1.1 there is domain monotonicity with the factor `92² n²`.
* K. Funano, arXiv:1609.05549: `λ_k ≲ (n log k)² λ_{k−1}` for convex domains.
* Q. Tang, H. Zhang, arXiv:2607.05388, "Sharp ratios for low-index Neumann eigenvalues on convex
  domains". Abstract only: for bounded open convex sets, with `0 = μ₀ < μ₁ ≤ μ₂ ≤ ⋯`, the sharp bounds
  `μ₂ ≤ 4 μ₁` and `μ₃ ≤ 9 μ₁`, and "The constants are optimal in every dimension."
* Bucur, Gentile and Henrot, arXiv:2604.13246, "Quantitative Kröger inequalities for Neumann
  eigenvalues of convex domains": a refinement of Kröger's 1999 bounds for `D² μ_k`, `D` the diameter.

Not read: Kröger's and Laptev's original papers, zbMATH, Google Scholar, earlier versions of Funano's
papers, and the full text of the papers that cite Filonov, Funano and Frank–Larson (titles only).

## Review

* Written by Claude Fable 5.2 (effort xhigh) on 2026-12-03, in one session.
* Proofs reviewed on 2026-12-03 by Codex CLI (model `gpt-6.2-sol`, reasoning effort `high` from the CLI
  configuration; the reviewer could not confirm the effort itself), read-only, with the brief to find
  errors. Verdict: pass with fixes. It re-derived (F), Steps 1 to 3 with every constant, both theorems
  with their limits and index ranges, the case `N(λ) = 1`, the constant of (K) and the table, and it
  looked for counterexamples on a thin box, the unit cube and the unit ball. It found no error in the
  theorems or their proofs. Its findings, all applied: a claim that a slab missing the centre always
  has a larger Rayleigh quotient was false (now a statement about half-spaces); the argument that (K)
  alone is not enough needed a list that satisfies (K) for all `λ`; three wording points in (F), (K)
  and "Open". It did not check the literature quotes.
* Audited on 2026-12-03 by the coordinating agent of the project, which runs in another vendor's
  harness and did not state its model or effort. Verdict: accept with minor fixes. Its four fixes are applied:
  the attribution of (F) to Filonov's Theorem 3.2 for every `d`; the comparison with Funano's papers
  and the further sources in "What is new"; the word "nonempty", the indexing sentence and the bound
  `j_d ≥ π√d/2`; and the floating-point first zero, which was wrong for large `d` and is now refused
  beyond `d = 40` and confirmed in exact arithmetic up to there.
* Prior work read by a Claude Sonnet agent (default effort), in four rounds; the last round checked the
  literature points of the audit before they were applied. One point differs from the audit:
  arXiv:2310.02938 proves the lower bound `λ_k ≳ k^{2/n} λ_1` and only quotes Liu's upper bound. A
  second Sonnet agent read the abstracts of arXiv:1405.2213 and arXiv:2607.05388. The author did not
  re-read the quotes.
* Not done: a Lean formalization, and a review by a mathematician.

## References

* P. Kröger, Upper bounds for the Neumann eigenvalues on a bounded domain in Euclidean space,
  J. Funct. Anal. 106 (1992) 353–357.
* A. Laptev, Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces,
  J. Funct. Anal. 151 (1997) 531–545.
* L. E. Payne, H. F. Weinberger, An optimal Poincaré inequality for convex domains,
  Arch. Rational Mech. Anal. 5 (1960) 286–292.
* M. Bebendorf, A note on the Poincaré inequality for convex domains, Z. Anal. Anwend. 22 (2003)
  751–756.
* G. Szegő, Inequalities for certain eigenvalues of a membrane of given area, J. Rational Mech.
  Anal. 3 (1954) 343–356.
* H. F. Weinberger, An isoperimetric inequality for the N-dimensional free membrane problem,
  J. Rational Mech. Anal. 5 (1956) 633–636.
* N. Filonov, On the Pólya conjecture for the Neumann problem in planar convex domains,
  arXiv:2309.01432.
* R. L. Frank, S. Larson, Semiclassical inequalities for Dirichlet and Neumann Laplacians on convex
  domains, arXiv:2410.04769.
* K. Funano, A universal inequality for Neumann eigenvalues of the Laplacian on a convex domain in
  Euclidean space, arXiv:2305.04398.
* K. Funano, A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean convex
  domain, arXiv:2603.16135.
