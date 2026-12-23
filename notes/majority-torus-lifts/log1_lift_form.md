# w-8, 2026-12-23: torus route — lift form, a lift-dependent lower bound, OR settled, routes ruled out

Target status: unresolved. No PR, no Lean this turn. Everything below concerns the torus-polynomial route
(BHLR, arXiv:1804.08176): show that MAJORITY has no polylog-degree torus approximation.

Labels: `argument` = proof written out here, not machine-checked; `computation` = exact arithmetic or a
mixed-integer optimum with zero gap; `literature` = read in the cited source.

Notation: `tdeg_e(f)` = least degree of a real multilinear `P` with `dist(P(x) - f(x)/2, Z) <= e` on the
whole cube. `h` = majority threshold.

## 1. Reformulations (`argument`)

**Lift form.** `tdeg_e(f) <= d` iff there are an integer-valued `z` on the cube with `z = f (mod 2)` and a
real polynomial `Q` of degree `<= d` with `|Q - z| <= 2e` everywhere (`Q = 2P`, `z` = nearest point of
`f + 2Z`). So the question is the sup-norm approximate degree of the best integer lift of `f`.

**Two-adic form.** Coefficients matter only mod 1 and can be rounded to multiples of `2^-k`,
`k = log2(n^d / e) + O(1)`, at cost `e`. Hence, up to doubling `e`, a degree-`d` torus approximant is an
integer polynomial `W` of degree `<= d` with `W(x)/2^k` within `e` of `f(x)/2` mod 1. No odd prime is ever
necessary. A monomial `x_S / 2^k` has non-classical degree `|S| + k - 1` over `F_2`, so torus degree and
"uniform approximation of `f/2` by a non-classical polynomial over `F_2`" agree up to a factor
`O(log(n/e))`. Depth matters: bit `k-1` of `W + 2^(k-2)` is an `F_2`-polynomial of degree `<= d 2^(k-1)`,
so approximating MAJORITY needs denominators `2^k >= n/d` (Razborov–Smolensky degree bound).

**EXACT and MAJORITY are equivalent up to a factor `n` in the error.** The discrete derivative in one
coordinate of a degree-`d` approximant of MAJ is a degree-`(d-1)` approximant of `[|y| = h-1]/2` on the
other `n-1` bits with error `2e`; conversely MAJ/2 is a sum of at most `n` functions `[|x| = w]/2`.

**Closure.** If `G` is an integer polynomial with `|G| <= R` and `P` approximates `f/2` within `e`, then
`G P` approximates `(G mod 2) f / 2` within `R e`. So AND with a parity condition is additive in degree:
e.g. `[|x| = 0 mod 6]` has torus degree `O(log(n/e))`. For two odd primes every construction examined
still costs about `p1 p2 log n` (the outer scale has to be amplified to precision `n^(-p1)`).

## 2. Why single integer witnesses stop at the trivial bound (`argument`)

Every nonzero integer vector on the cube orthogonal to all monomials of degree `<= d` has
`l1`-norm `>= 2^(d+1)` (divide out powers of 2 and reduce mod 2: a nonzero word of the dual
Reed–Muller code). The parity test "`<mu, z>` odd, so `|<mu, z - Q>| >= 1`" therefore never gives more than
`e >= 2^-(d+2)`, i.e. `d >= log2(1/e) - 2`. This is exactly the bound of Krishan–Vishwanathan
(arXiv:2607.12346, Theorem 1.3) and it is the ceiling of every argument with one integer witness. The
symmetric lower bounds of BHLR work only because univariate polynomials have much shorter integer
annihilators. The same factor `2^s` is lost by any statistic supported on an `s`-dimensional subcube or
coset (iterated derivatives, Gowers-type counts).

## 3. A lift-dependent bound that beats it by a constant factor (`argument`, consistent with `computation`)

Let `C` be a `k`-dimensional subcube on which `f` has an odd number of ones (for MAJ: the up-set above a
point of weight `h-1`, where `f` is OR; for `k` a power of two every subcube straddling the threshold
qualifies). For every lift `z`, each Fourier coefficient on `C` satisfies
`2^k zhat(S) = sum_x z(x) (-1)^(S.x) = 1 (mod 2)`, so `|zhat(S)| >= 2^-k` for all `S`. `Q` has no Fourier
mass above level `d`, hence

    4 e^2 >= ||z - Q||_2^2 >= 4^-k * #{S subset of [k] : |S| > d},
    e >= 2^(-k-1) * sqrt( sum_{j>d} C(k,j) )        for every admissible k.

`k = d+1` is the trivial bound; the optimum is near `k = 4d/3` and gives `e >= 3^(-d/2) / poly(d)`, i.e.
`tdeg_e >= 2 log3(1/e) - O(log log(1/e)) ~ 1.26 log2(1/e)` for OR, AND and MAJ. The witness is the
high-degree part of the lift itself, i.e. it depends on the lift (Krishan–Vishwanathan ask for exactly
this: "using multiple nullspace vectors"). Ratio to the trivial bound for `d = 2..8`:
1.12, 1.22, 1.35, 1.52, 1.70, 1.90, 2.16. For OR this L2 argument is exhausted: the lift `z = OR` has all
`|2^k zhat(S)| = 1`. For a 4-bit threshold-2 function at `d = 2` a lift with all high coefficients `+-1`
also exists (hand computation), so at this size L2 does not separate thresholds from OR.

## 4. OR is settled up to constants; the OR restriction is dead for the target (`argument` + `computation`)

Let `S_1..S_t`, `t = 2^k`, be subsets of `[u]` such that every nonzero `x` has `|N(x)/t - 1/2| <= delta`,
`N(x) = #{i : |x cap S_i| odd}` (random sets work once `t >= (u+1) ln 2 / (2 delta^2)`). Let
`A_k(m) = m^k sum_{j<k} C(k+j-1, j) (1-m)^j`: an integer polynomial of degree `2k-1` with
`A_k(m) = m mod 2 (mod 2^k)`. Then `P(x) = 2^-k sum_i A_k(|x cap S_i|)` has degree `2k-1` and
`P(x) = N(x)/2^k (mod 1)`, so it approximates OR/2 within `delta`:

    tdeg_delta(OR_u) <= 2 log2(u+1) + 4 log2(1/delta) + O(1).

With the lower bound `log2(1/delta) - 2` this is `Theta(log(1/delta))` for `delta <= u^-Omega(1)`. It
improves the `O(log^2(n/e))` quoted by Krishan–Vishwanathan (their Open Problem 4); for constant `delta`
a gap between a constant and `O(log u)` remains. Checked: the congruence for `A_k` for `k <= 8`; the
identity `P = N/2^k (mod 1)` exactly on all points for `(u,k) = (8,5), (10,6), (12,6), (14,7)`.

Consequence: MAJ restricted above a point of weight `h-1` is OR, but no lower bound obtained through an
OR/AND restriction can exceed `O(log(n/e))`.

**General principle (spectral norm).** If `F = sum_i a_i (-1)^(g_i(x))` with `F_2`-polynomials `g_i` of
degree `<= D` and `sum |a_i| <= C`, then sampling `O(n C^2 / delta^2)` terms and amplifying as above gives a
torus polynomial of degree `D (2 log2(n C^2 / delta^3) + O(1))` within `2 delta` of `F` mod 1. So any `f` one of
whose lifts `z/2` is uniformly close to a function of Fourier `l1`-norm `C` has torus degree
`O(log(nC/e))`. Instances: threshold `j` on `u` bits has `tdeg_e = O(j log u + log(1/e))`; an XOR of `m`
indicators of affine subspaces of `F_2^n` has `tdeg_e = O(log(nm/e))`.

Limit of this family for MAJ: an exact representation `MAJ = XOR_{i<=m} 1_{V_i}` is a depth-3 sum of
products of linear forms over `F_2` computing MAJ as a function; replacing subspaces of codimension `> r`
by `0` and applying Razborov–Smolensky forces `m >= 2^Omega(sqrt n)` (the Grigoriev–Razborov argument).
The real-weight approximate version is open and is again the full problem.

## 5. Other routes examined this turn and why they fail (`argument`)

- XOR-type mod-6 decomposition `MAJ = a + b (mod 2)` with `deg_2 a <= d`, `deg_3 b <= D`: on every subcube
  anchored at 0 with fewer than `n/2` free coordinates `a = b`, so `a` has small degree over both fields
  and is a junta of size `K(d,D)` (Gopalan–Lovett–Shpilka); hence `K(d,D) >= n/2` or `D >= n/4`. This
  reduces to the open "degree over `F_2` versus degree mod 6" question at degree about `(1/2) log2 n`.
- Ramsey/pigeonhole symmetrization of a general approximant: only `log*`-type bounds.
- Averaging over odd-order permutation groups preserves the parity of lifts but multiplies the error by
  the group order.
- Rank and communication measures are blind: under any partition the matrix of MAJ has at most `n/2 + 1`
  distinct rows.
- Symmetric sums of periodic functions `sum_p phi_p(|x| mod p)`: covered by the BHLR symmetric bound; the
  only real-valued dual witnesses are unimodal bumps of astronomical `l1`-norm, useless mod 1.
- CRT with many small primes for `[|x| = w]`: nested cost multiplies to at least `n`.
- Near-trivial regime: if `e < 2^-(d+1)` then on the OR restriction the lift is forced to be
  (integer polynomial of degree `<= d`) `+ alpha * C(|T|-1, d)`, which reduces to a real approximation
  problem and needs `d >~ sqrt(u)`. So `e*(OR_u, d) >= 2^-(d+1)` for `u >= u0(d)`; superseded by Section 3.

## 6. Small optimal values (`computation`)

Optimal torus error `e*(n,d)` over all lifts (mixed-integer program, gap 0; lifts restricted to
`|y| <= Y`, so entries where the box was active are upper bounds only, marked `*`). Majority with ties
accepted (`2|x| >= n`); trivial lower bound is `2^-(d+2)`.

| n | d=1 | d=2 | d=3 | d=4 |
|---|---|---|---|---|
| 4 | 1/6 | 1/12 | 1/32 | |
| 5 | 1/6 | 1/12 | 1/32 | |
| 6 | 3/16 | 1/8 | 3/32 | 1/20* |
| 7 | 3/16 | 1/8 | 1/32* | 1/32* |

OR on `u` bits: `d=1`: 1/8, 1/6, 3/16, 1/5, 5/24, 3/14, 7/32 for `u = 2..8`; `d=2`: 1/16, 1/12, 1/9, 1/8,
9/64, 3/20 for `u = 3..8`. In every computed case this equals one half of the best real approximation
error of the delta function by a degree-`d` polynomial on `{0..u}` (linear program), i.e. the lift
`z = OR` is optimal at this size; the cheap construction of Section 4 only wins for large `u`.

## 7. Literature read this turn (`literature`)

- BHLR arXiv:1804.08176: ACC0 implies polylog torus degree for `e >= 1/quasipoly` (via
  Green–Köbler–Torán); the delta function has torus degree `polylog(n/e)/e`; Problem 1.4 asks for the
  torus degree of MAJORITY.
- Krishan–Vishwanathan arXiv:2607.12346: Theorem 1.3 (`Omega(log(1/e))` for AND, same for MAJ, via an
  integer nullspace vector of norm `2^(d+1)`); Lemma 4.6 (`log^2(n/e)` upper bound for AND); symmetric
  lower bounds; Open Problem 4 (close the AND gap). Sections 5 and later were available only in summary.
- CHLLTV arXiv:2609.28839: exponential correlation bounds for XORs of "versatile" functions against
  low-degree polynomials over a field; nothing on composite moduli in the parts read.

## 8. What would unblock

1. A lower bound for the torus degree of threshold-`j` functions that grows like `j^Omega(1)`. Upper bound
   is `O(j log u + log(1/e))` (Section 4) and `O(n^(1/3))` at `j = n/2` (#1197); lower bound is only
   `1.26 log2(1/e)`. Anything super-polylogarithmic in `j` resolves the target.
2. Decide the spectral question: is there an integer `z = MAJ (mod 2)` with `z/2` uniformly close to a
   function of quasi-polynomial Fourier `l1`-norm (more generally a quasi-polynomial-weight combination of
   signs of polylog-degree `F_2`-polynomials)? Yes kills the torus route (polylog torus degree for MAJ);
   a `2^(n^Omega(1))` lower bound would be the first lower bound against a non-symmetric family.
3. A lift-dependent witness family stronger than L2 on one subcube (Section 3): the lattice of integer
   annihilators of degree-`d` polynomials on a `k`-cube and the closest-vector problem for `f/2` in its
   dual; the open point is whether thresholds in the middle are farther than OR.
