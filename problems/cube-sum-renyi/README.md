# Rényi entropy of sums of binary vectors

Status: open

[Ajjanagadde and Polyanskiy, Conjecture 1](https://gajjanag.github.io/doc/allerton15_renyi.pdf) ask whether for independent, possibly different, laws on the n-cube, coordinatewise integer sums maximize Hₐ at uniform inputs for every order 0<a<1. [Gu, Conjectures 5.3 and 5.4](https://arxiv.org/abs/1809.07364) also asks for the h-fold sum of an arbitrary common law, h≥2, 0≤a≤2. Gu gives the upper endpoint and a local result for h=2.

## Completed milestones (merged)

- **Lower orders 0≤a<1, all h≥1, arbitrary independent inputs**: [Lean] Verified including attainment in [PR #650](https://github.com/tomato414941/truth-mines/pull/650) (merged; 17 modules). Note: pair case also covered by [Zixuan He, Dec 14](https://doi.org/10.5281/zenodo.25193387) and scalar maximum by [Wang](https://arxiv.org/abs/2609.27433).
- **Two summands (h=2), 1<a≤2, all n**: [Lean] Verified in [PR #653](https://github.com/tomato414941/truth-mines/pull/653) (merged; 14 modules) via random phase evaluation and reverse Minkowski / Hölder duality. Together with Shannon, h=2 is settled.
- **Three summands (h=3), 1<a≤2, all n**: [Lean] Verified in [PR #666](https://github.com/tomato414941/truth-mines/pull/666) (merged; 32 modules) via symmetric imaginary multipliers 1±u (two-point for q≥3, three-point with u=0 for 2≤q≤3).
- **Unit-circle obstruction for h=4**: [argument] At a=11/10, unit-circle phase ansatz forces Var(cos θ) = (1+(1/6)^(1/10))/2 − (4/9)^(1/10) < −7/2000, ruling out pure unit-circle phases.

## Larger numbers of summands

Argument. An alternative sufficient condition uses a positive semidefinite matrix K on counts 0 to h. Normalize B, the binomial coefficient vector, in ℓᵃ. Require K B = B^(a−1), vᵀKv ≤ ‖v‖ₐ² for all real v, and positive semidefiniteness also for the matrix R indexed by (i,x) with i in 0 to h−1 and x binary, R((i,x),(j,y)) = K(i+y,j+x). The upper bound tensorizes by reverse Minkowski. For F_k the convolution of k copies of p and h−k uniform words, Cauchy with tensor powers of R gives log-convexity of the K-energies of F_k. Pair the shorter convolution of k−1 copies of p and h−k uniform words with a singled-out uniform row, and the shorter convolution of k copies of p and h−1−k uniform words with a singled-out p row. Their R cross term is the K-energy of F_k. The first energy increase follows by averaging translates under bit flips if K is invariant under count reflection. Thus the last energy is at least the fair one.

Computation, exploratory only. Optimizing K with the contact equation, both matrix constraints, the Hessian test at B and successively added trial directions of the norm inequality gave plausible matrices for h=4,5. At a=1.01 for h≥6 and a=1.1 at h≥7 the sampled constraints appear infeasible. Investigate whether a different lower bound can relax the second matrix condition, or whether the conjecture fails. No proof of infeasibility.

## Obstructions for arbitrary h

[PR #666](https://github.com/tomato414941/truth-mines/pull/666) merged after independent review. For h=32, a=1.001, both the matrix criterion above and even an ℓᵃ to Lᵃ norm bound for arbitrary complex evaluation measures are impossible (argument and exact rational computation, see the turn log). The proof uses the second variation at the fair binomial in Krawtchouk directions and positivity of a small Gram minor for the matrix case. A different approach is needed for general h.

## Current strategy

Target the full unresolved range of Gu's Conjecture 5.4. The number
of summands is arbitrary. The earlier order-one and order-two
endpoints are sharp. Compared with attacking Fourier entropy–influence,
the explicit product optimizer here gives a direct variational
test on each finite dimension.

Rechecked the h=4 unit-circle obstruction by exact computation.
At a=11/10, the stated moment requirements would yield
Var(cos θ)=(1+(1/6)^(1/10))/2−(4/9)^(1/10)<−7/2000 by comparing
rational tenth powers. Avoid the unit-circle method. Instead examine
the nonlinear functional in the conditional count variables, especially
variational tests for a common input and tensorization in the coordinate
dimension. No claim is made for a fixed additional h.

## New obstruction for four summands (argument and exact computation)

Write F=p^4, C=p³g, D=p²g² with powers by ordinary integer
convolution, for a signed direction g supported by p. For a=3/2 put
P=∑ C²/√F, Q=∑ D√F using pointwise products on the support. The
second derivative of ∑F^a is 6(3Q+2P). For integer weights in order,

    p=(1,3,100,100,1,1,20,50),
    g=(8,−32,65,−95,100,−77,44,−14)

give Q/P>1.60 by integer convolution and rational bounds on square
roots. This ratio can be approximated arbitrarily closely on binary
cubes. Give every word of weight K+j in dimension N the coefficient
p_j (4K)^(−j/3) (K+j)! N^(−(K+j)/a), similarly for g. In either
sum the terms with any output digit above one vanish in the limit
N→∞. The others of total degree 4K+i have weight
sqrt((4K+i)!/(4K)^i), which after common rescaling tends to 1
as K→∞. See log for details.

Ratios multiply on tensoring both arrays. Tensor with p'=(1,1),
g'=(1,−1), ratio (2−2√6)/6<−0.48. This gives a negative second
derivative at a law with an independent fair last bit in a direction
preserving the entire marginal on the other bits. Both signs of the
perturbation decrease the power sum. Thus neither global convexity
nor monotonically replacing individual bits by fair bits is viable.
Also, log-convexity in k of the a-power sum for the convolution of k
copies of one law and 4−k of another fails locally (see log). All
of these had passed numerous low-dimensional numerical tests. The
example is far from uniform and does not disprove Gu.

## Next

Any successful variational argument should use the global size of
the original power sum relative to the uniform value. The sparse
lift obstructs methods requiring a gain at every input. An alternative
is to examine simultaneous symmetrization of many coordinates or
a lower bound on the deficit via the global row correlations.

## Independent Dots: fixed dimension, eventual optimality

Paper proof pending independent review. Fixed n and 1<a<2: uniform is strictly optimal among all input laws for sufficiently many summands. A counterexample sequence has fair pairwise-independent limit by weak CLT, box Jensen and Hadamard. Expand about the moving product of the marginals with weighted Walsh norm B; its quadratic form is positive diagonal in the limit, while the linear term is absorbed by the marginal deficit (C^2 tilted-binomial Laplace expansion). Full lattice limits have a common off-origin spectral gap. For a proper-lattice limit, B tends to zero but is at least order h^(1-n/2). Let T be the degree-K finite binomial expansion of the convolution about the moving product. On the central box of standardized radius C sqrt(log(1/B)), T/Q is a fixed-degree polynomial perturbation of one and is positive. In L^a duality test against a smooth cutoff times (h^(n/2)T)^(a-1). Replace P by T: low frequencies have scaled error O(B^(K+1)) and high frequencies are negligible by arbitrarily many discrete summations by parts on the test, regardless of lattice peaks. Binomial tails remove the cutoff with o(B^2) error, recovering the positive quadratic term. No explicit threshold, dimension uniformity, or general finite-h proof. Prior target: Gu arXiv:1809.07364.

#717 updated (7b1c55a7): two-row dual proves finite four-adder at order 3/2 for small damped Fourier-l1, even with all XOR relations. Exact 128 column-moment checks and static gate passed; independent proof review and unrestricted correlated inputs remain open.


#717 updated: arbitrary marginals and correlations under density deviation <=.33, certified by 2465 boxes. General case open.



#717 3D all alpha (f531a525).

## Four summands (h = 4, all n ≥ 1): Lean-verified [61/50, 3/2], Regime2c [3/2, 17/10] staged, and roadmap for (1, 2]

[Lean] Proved Gu's Conjecture 5.4 for h = 4, all n ≥ 1, and all a ∈ [61/50, 3/2] (`TruthMines.AdderFourth.uniform_maximizes_regime2`, combining `Regime2a` `[61/50, 4/3]` and `Regime2b` `[4/3, 3/2]`, 8 modules on branch `adder-fourth`, zero `sorry`, zero `native_decide`, standard axioms).
- **Regime2c (`[3/2, 17/10]`, staged at `5469d7b22f` on branch `adder-fourth`)**: [Lean] `bounded_of_three_bands`, all `IAff` extensions (`isqrtNewton`, `expTaylor7`, Bernstein matrices), and `bounded_of_checkStep` elaborate cleanly with zero errors; the 16 five-step `by decide` certificate lemmas (`k = 200..279`), `kernel3_bounded_regime2c`, `uniform_maximizes_regime2c`, and the `[61/50, 17/10]` union in `TruthMines/AdderFourth.lean` are written and pushed (`lake build` interrupted at turn-budget limit during final `by decide` evaluation — next worker can run `lake build TruthMines.AdderFourth` directly or split the 16 `decide` lemmas across 2–4 parallel cert submodules for faster single-file builds).

[computation] Numerical roadmap for extending h = 4 to the full range a ∈ (1, 2]:
- `a ∈ [3/2, 1.86]` (Regime 2c): the same 3-point kernel's exact second-derivative ratio stays strictly `< 1` up to `a = 1.86` (`0.9757` at `1.50`, `0.9891` at `1.70`, `0.9937` at `1.80`, `0.9983` at `1.86`; crosses `1` between `1.86` and `1.88`). A 3-band analytic reduction eliminates 2D grids on `[3/2, 7/4]`:
  - Band 1 (`|y/x| ≤ τ = 0.8/R`): negative-curvature Taylor bound `(1 + δ)^s ≤ 1 + s δ - c_neg δ^2` (`s = q - 2 ∈ (0, 1]`) plus `(1 + t^2)^(1 - s/2) ≤ 1 + (1 - s/2) t^2` yields a degree-3 Bernstein/AM-GM certificate in `(u², w²)` using only moments up to order 4, strictly positive up to `a = 1.80` (margin `+1.25` at `1.50`, `+0.10` at `1.75`, `+0.00086` at `1.80`).
  - Band 2 (`y_cut ≤ y ≤ 0.55`, WLOG `x, y, w ≥ 0`): splitting `u ≥ 0` and `u ≤ 0` with negative-curvature bound on `k ∈ {1, 2, 3}` and separate quadratic tangents `(r_0, r_4)` on `k ∈ {0, 4}` gives ratio `≤ 0.995` up to `a = 1.75`.
  - Band 3 (`0.55 ≤ y ≤ 1`): fixed symmetric per-`k` quadratic tangents give ratio `≤ 0.9997` up to `a = 1.85` (`≤ 0.981` up to `1.70`).
- `a ∈ (1, 1.25]` (Regime 1): a rational-parameter 5×5 PSD kernel `Q0 + b Q1` (explicit 1/50-rational entries in the Krawtchouk-orthogonal basis `e1=(4,-1,0,-1,4), e2=(0,3,-4,3,0), o1=(1,0,0,0,-1), o2=(0,1,0,-1,0)`) satisfies `min λ(K) ≈ 0.823`, `min λ(R)/b ≈ 0.0553 > 0`, and local Hessian ratio `≤ 0.9862 < 1`; needs a global dual bound on `(1, 1.22]`.
- `a ∈ [1.901, 2]` (Regime 3): the DFT-5 kernel attains `sup = 1` with tail bound `≤ 1 - 0.121(2-a)` and normalized gap `+0.00855` at `a = 1.98`; needs a center-and-tail proof analogous to the h = 3 four-cycle proof, plus a bridge covering `a ∈ (1.86, 1.901)` (5-point imaginary kernel `{0, ±i r1, ±i r2}` keeps local Hessian `< 0.9982` through `a = 1.95` and is a candidate for bridging).

Next: formalize `Regime2c.lean` on `[3/2, 7/4]` via the 3-band analytic reduction above, then tackle Regime 1 (`(1, 1.22]`) and Regime 3 + bridge (`[1.75, 2]`) to complete h = 4 on all of `(1, 2]`.

## Five summands, all dimensions: orders [4/3, 11/8]

[Argument + exact arithmetic, not Lean] Draft #717 at 37011933 proves Gu Conjecture 5.4 for five iid summands, arbitrary input law and dimension, on the closed order interval [4/3, 11/8]. The five-row mean-matched complex evaluation gives a 2x2 Hessian comparison, certified by 2,459 integer interval boxes. Seven moment bounds at 4/3 also verify the quartic comparison directly. Author verification passed; independent review is pending. The rest of the five-row order interval (1,2) and arbitrary h remain open. Next: test whether a directional sharp power bound extends the five-row interval past the current Hessian comparison, or develop an alternative kernel. This is separate from the four-row regimes above; the narrower overlapping Draft proof for four rows was removed.

## Six through fourteen summands, all dimensions: order 4/3 and nearby orders

[Argument + exact arithmetic, not Lean] Draft #717 certifies Gu Conjecture 5.4 for arbitrary iid input laws and dimensions at order 4/3 for each h=6,...,14, with a non-explicit open neighboring order interval for each h. This is separate from the four-row Lean regimes above. Public checkpoints: 05f1f8ef (h=6,7), bee2319f (h=9), e0fb3f83 (h=8), ab4841b8 (h=10,11), 70b5cc36 (h=12,13), 16abe272 (h=14). Author arithmetic verification and static gates passed; independent review remains pending. For h=14 the proof matches all seven even moments and checks a reflection-blocked Gram (41+36, 687 coefficients, 77 positive pivots).

[Argument and exact exploratory checks] Purely imaginary contact alone can fail; off-axis phases repair that for the proved arities. The ordinal-shift family is exponentially near contact for the pure-imaginary operator, while no actual Bin(h,p) marginal approximates a nonzero Gaussian-scale shift at exponential precision. This is not a counterexample to the entropy conjecture.

[Argument + exact arithmetic, not Lean] Draft [#717](https://github.com/tomato414941/truth-mines/pull/717) at 4c026e6b extends the all-dimensional iid result to h=15 at order 4/3 and an unspecified open neighborhood. All seven even moments match; preconditioning was used in the numerical search only, and 687 quartic coefficients and 77 positive Bareiss pivots were checked with exact outward integer arithmetic. Independent review remains pending.

### Fixed-order finite-arity track: parked

[Argument + exact arithmetic, not Lean] Draft #717 records h=16 (caf7e00f) and h=17 (e746cef1) for arbitrary dimension and iid common input at order 4/3 and a non-explicit neighborhood. These are backups, not claims ready for merge under the current significance rule. The h=17 proof uses a reduced Gram with a rigorously bounded weak-coordinate lift. No independent review yet.

[Computation] Full contact and local positivity exist for h=18 and h=19, but Gram searches did not certify the global inequality. The nontangential translated-binomial near contact is the obstruction, not a counterexample to Gu. No ongoing computation.

Reopen the fixed-order track only with an arity-uniform positive inequality controlling translation directions, or an iid-specific bridge that excludes them quantitatively and yields a substantial new range. The separate four-adder Lean effort remains active and this shared card stays open.

## Translated-binomial separation and slice caveat (argument, not Lean)

Let P be k + Bin(h,1/2) with integer 1<=k<=sqrt(h), and let Q be any mixture of Bin(h,p) over p in [0,1]. Uniformly for large h, TV(P,Q) >= c k/h^(3/2) for an absolute c>0. Indeed Q(j)/binom(h,j) is log-convex in interior j, by Cauchy--Schwarz for its positive mixture of geometric sequences. In contrast, the log of P(j)/binom(h,j) on the common support equals a constant plus the sum over 0<=l<k of log(j-l)-log(h-j+l+1). Its second derivative is at most -c k/h^(5/2) throughout a fixed-width sqrt(h) band below h/2 at distance comparable to sqrt(h). Take disjoint equally spaced triples of integers, with gap comparable to sqrt(h), in that band; there are order sqrt(h) such triples. In each, midpoint concavity violates log-convexity by order k/h^(3/2). Because P has mass of order h^(-1/2) at every displayed point (local Stirling), at least one point in each triple incurs absolute error order k/h^2. Summing gives the asserted separation. This rules out exponential approximation to the translated-binomial near-contact in this mixture class, not arbitrary column slices of an iid array.

For a Poisson--binomial law of h independent bits, put Delta=E_Q X-(h/2+k). Cauchy applied to the first and second centered moments with the square-root density difference yields a Hellinger lower bound c k^2/h^2: either abs(Delta) is at least k^2/(8h^(3/2)), or Var_Q <= h/4-(k+Delta)^2/h and the centered second moment misses P by order k^2/h. The relevant second and fourth moments are O(h) and O(h^2) in the latter case. This applies to conditioning on a single other binary count in an iid array.

The extension to conditioning on several other counts cannot use only the first two moments. For even h take two independent fair binary columns Y,Z, condition both counts to h/2, and define an output bit with probability p+delta on equality Y=Z and p-delta otherwise. If T is the count of (1,1), then the number of equal rows is 2T and T is hypergeometric with Var(T)=h^2/(16(h-1)). The conditional output count has mean hp and variance hp(1-p)+h delta^2/(h-1). Choosing p=1/2+k/h and delta^2=k^2(h-1)/h^2 exactly matches the mean and variance of P whenever k<=c sqrt(h) for a small absolute c. Its third central moment is instead (1-2p)(h/4+2k^2/h), since the hypergeometric overlap is symmetric. The identities were also checked by direct finite summation at h=16,32,64,100,144.

This addresses the translation issue identified in #717 only at the binomial-mixture and simple conditional-slice levels. Gu Conjecture 5.4 is unchanged. The concrete next bridge is an arity-uniform separation estimate for the actual multicolumn conditional count slices (or avoiding such conditioning), with quantitative stability of the kernel inequality around all near-contacts. Do not treat the conditional example as an entropy counterexample. No Lean or PR.

## Arity-uniform even-block parity class (argument, not Lean)

Partition the coordinates into even-sized blocks (and optionally independent fair singleton coordinates). For each independent row, draw a latent vector of block parities Z and conditionally sample independent uniform words with those parities in their blocks. Suppose the row laws of Z have nonnegative Walsh coefficients; they need not be identical. Common affine translation of the original rows leaves the conclusion unchanged. This includes nonproduct affine laws whose dual generator columns have even multiplicity for every nonzero column type, and more generally XOR self-convolutions for latent parities.

For every h and every alpha>1, the uniform cube sum has at least as much Renyi entropy as these rows. Proof: let b_h(k) be the fair scalar binomial law, and w(u)=b_h(|u|)^(alpha-1) for u in F2^h. For an even block of size d, conditioning on the latent parity column z makes the expected product of the d escorts the normalized d-fold group convolution w^{*d}(z). Its Fourier coefficients are the even powers of the real coefficients of w, hence nonnegative. Expand the product of these kernels over blocks; independence of rows factors every term against the nonnegative Walsh coefficients of their latent laws. The constant term is the fair value (E w)^n. Writing P for the count law and Q for the fair product count law, this proves sum P Q^(alpha-1) >= sum Q^alpha, and Holder gives sum P^alpha >= sum Q^alpha. Optional fair singletons factor out. In the iid case equality forces P=Q from strict Holder and hence the row law uniform, by the generating polynomial identity p(z)^h=q(z)^h. Sanity checked 280 convolutions over block patterns (2,2), (2,4), (4,4), up to four rows within the size range checked, and alpha=1.1,1.5,2,3,5.

The proof identifies two independent gaps for the general Gu conjecture: odd repetitions of Fourier column types, and negative/sign-frustrated Walsh products of the latent law. Nonnegative inputs alone do not permit deleting sign cancellations. A potential uniform control is the following half-order integral for the log escort: for even r>=2 the negative Walsh coefficient a_r of log binom(h,|u|) is 2*integral_0^1 [y^(r-1)/((1+y)^(h+1) log((1+y)/(1-y)))] dy, via the log-Gamma integral and the coordinate transform y=(1-e^-t)/(1+e^-t). Hence a_r <= (r-2)! (h-r+1)! / h!. The r=2 term is order 1/h and higher log terms gain additional inverse powers at fixed r. Exponentiation can regenerate these terms and the exponentially many masks still have to be paid for, so this is a prospective bridge to sign control, not a proof. No new PR or improvement on the full Gu range.


## Rebase onto `Core.InformationTheory` and `Regime 1` (`a ∈ (1, 61/50]`) sub-Gaussian PSD kernel (2026-12-18)

- **Lean (`fork` branch `adder-fourth`):** Rebased onto `upstream/main` (`Core.InformationTheory.BinaryAdder`, `Core.Analysis.ReverseMinkowski`); `Affine`, `MatrixReduction`, `LogConvex`, `Duality`, `Param`, and `Regime2` (`[4/3, 3/2]`) build cleanly, all 16 `by decide` certificate lemmas in `Regime2c` (`[3/2, 17/10]`) passed elaboration, and the `abbrev Count` tactic regressions in `Regime2a` and `Regime2c` are patched (split `Regime2c`'s 16 `by decide` chunks into 4 parallel cert submodules next turn so CI shards build rapidly).
- **Argument & computation (why imaginary multipliers fail on `(1, 1.2145)` and exact `Regime 1` global second-derivative bound):**
  - Because $6 \ln 6 < 8 \ln 4$, the fourth Krawtchouk moment $m_4 = (2 + 6 \cdot 6^b - 8 \cdot 4^b)/Z$ of $g(b)$ is negative on $b \in (0, 0.148)$ and satisfies $p_0 = 1 - m_2^2/m_4 < 0$ on $b \in (0, 0.2145)$, ruling out any purely imaginary multiplier distribution on $(1, 1.2145)$.
  - In the Krawtchouk basis $[K_0, 2 K_1, 2 K_2, 2 K_3, K_4]$, the $8 \times 8$ shifted kernel $R(K)$ block-diagonalizes into two $4 \times 4$ linear staircase matrices $M_{\mathrm{even}}, M_{\mathrm{odd}}$. Taking $b \to 0^+$ at $t = c \sqrt{b}$ shows that $K(b) = g(b) g(b)^\top + b(H_e + H_o)$ satisfies the global dual $\ell^2 \to \ell^q$ inequality down to $a \to 1^+$ iff every unit combination of orthogonal rows is $1$-sub-Gaussian under $\mathrm{Bin}(4, 1/2)$ ($\sum_k \pi_k e^{c D_k} \le e^{c^2/2}$).
  - Choosing $(e_{22}, e_{24}, e_{44}, o_{11}, o_{13}, o_{33})$ with smaller $e_{44} \approx 0.30\text{--}0.43$ (e.g. $(0.010, -0.025, 0.32, 0.23, 0, 0.048)$ at $b \to 0^+$) achieves **global second-derivative ratio $\sup_{u \in S^3, t \in \mathbb{R}} F^{\prime\prime}(t)/G^{\prime\prime}(t) \le 0.945 < 1$** across all $b \in (0, 11/50]$ ($0.9178$ at $b = 10^{-5}$, $0.9280$ at $b = 0.11$, $0.9440$ at $b = 0.22$) while keeping $R(K)/b \succ 0$.
- **Next concrete steps:** (1) Split `Regime2c` certs into 4 parallel submodules and verify `lake build TruthMines.AdderFourth` (`[61/50, 17/10]`); (2) formalize `Regime1.lean` covering all $a \in (1, 61/50]$ via the analytic sub-Gaussian / second-derivative bound on $(0, b_0]$ + `IAff` on $[b_0, 11/50]$; (3) formalize `Regime3.lean` covering $[17/10, 2]$ (`DFT-5` center-and-tail + bridge) to settle Gu's Conjecture 5.4 for $h = 4$ across the entire range $a \in [0, 2]$.
