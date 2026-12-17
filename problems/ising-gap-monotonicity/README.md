# Coupling monotonicity of the Ising spectral gap

Status: parked

## Target

[Levin and Peres, Markov Chains and Mixing Times, Ch. 26, Q2](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf).
Does increasing a single interaction in an arbitrary finite zero-field
ferromagnetic Ising model always weakly decrease the spectral gap of
heat-bath Glauber dynamics? Equivalently, is the relaxation time
coordinatewise nondecreasing? Use rate one per site. This differs
from uniform random single-site discrete time by a fixed factor.

**Published arguments.** [Nacu](https://arxiv.org/abs/math/0305056)
establishes the comparison for arbitrary couplings on a cycle.
[Kargin](https://www2.math.binghamton.edu/lib/exe/fetch.php/people/kargin/publications/kargin11_relaxation_monotone.pdf)
treats temperature monotonicity in the mean-field model. Monotonicity
at each finite time starting from the plus state fails, as shown by
[Shirai](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/26428/3329_1829.pdf).

**Argument to explore.** Differentiate the gap using the increasing
odd slow eigenfunction of the reversible chain. Only the two
conditional expectations at the endpoints vary as operators. Check
whether equilibrium correlations control the signed terms. Search
small graphs and degenerate couplings for a counterexample, including
the possibility of a crossing from an almost disconnected graph.
A comparison across arbitrary interacting graphs joined at a bridge
may supply a first route beyond one-dimensional models.

## Turn 1

**Prior arguments checked.** [Soga, PC-651 #104](https://github.com/OpenRSI-Foundation/physics-commons/issues/104)
already proves all bridges, hence all forests, and reduces to the
sign of the gap derivative at deletion via quasiconcavity. Indeed
the unnormalized Gibbs weights are affine in exp(−2J) after common
rescaling, heat-bath conductances are concave in the two endpoint
weights, and the variance of an odd function is linear. Flipping
spins on one side makes the odd-sector gap even on a bridge.
[Issue 34](https://github.com/OpenRSI-Foundation/physics-commons/issues/34)
reports obstructions to single-endpoint signs, and [issue 199](https://github.com/OpenRSI-Foundation/physics-commons/issues/199)
a comparison for identical external neighborhoods. Pivot to cyclic
graphs, including arbitrary surrounding interactions and degrees.

**Computation (exploratory).** Floating-point symmetric conjugation
on the odd sector of 4000 random connected instances at each size
4 to 10 found no positive derivative above 1e−10 on gaps above
1e−9. Individual endpoint terms can be positive. With f the normalized
slow odd eigenfunction and P_i the update projections, the derivative
is the mean of σ_u σ_v times G=Σ(f−P_i f)²−γ f². On small examples
G need not be submodular and f² need not be supermodular. Seek an
averaged inequality or a sign comparison under frustrated bonds.

## Uniform high-temperature route

**Lean.** Verified quantitative comparison for any additional
couplings 0≤s≤t on one edge in all finite models with
max row sum of tanh J at most 1/(256d) in the background,
d a positive degree bound. With unit-variance increasing odd slow
mode f in the background and b_i=E[fσ_i], the drop is at least
(tanh t − tanh s)b_i b_j/4. It is strict if the background is
connected. This covers all sizes and arbitrary heterogeneity.
[Soga's Theorem 1](https://github.com/gawakkyu0603-bit/physics/blob/main/OpenRSI-Physics/physics-commons-pc651/weak-background-and-four-spins/proof.md)
has a threshold depending on the fixed profile including its
Perron gap, total edge weight and minimum endpoint product.

In unnormalized Gibbs pairing write w_i=⟨f,σ_i⟩+ε. Dirichlet
positivity for increasing observables and the slow eigen-equation
give Tw≤8ρw, T=tanh J, ρ=max row sum. Extend w to spin products
as B(S), charging a threshold ratio for every level above which
S has odd parity. This makes B({i})=w_i and the weighted cost of
toggling i,j at most max(w_i/w_j,w_j/w_i). Fourier multipliers
σ_i tanh h_i have small norm, using the degree bound here.
A maximum principle gives |⟨f,χ_S⟩|≤B(S). Apply discrete derivatives
to the eigen-equation and bound their nonconstant Fourier mass
in the flat and the translated B(S△{j})/w_j weights. This
controls each endpoint response relative to w_i w_j. Take ε to
zero. Compare odd Rayleigh quotients with fixed update predictors
using the affine tilt by the spin pair, including a quantitative
version of the superlevel interpolation.

**Lean, superseding the degree bound.** [PR 725](https://github.com/tomato414941/truth-mines/pull/725)
proves the same quantitative drop and strict comparison under
the sole background smallness condition max_i Σ_j tanh J_ij ≤
1/1024, uniformly over degrees as well. See gap_drop, gap_antitone
and gap_strictAnti in TruthMines.IsingGap.Monotonicity. All 33
Lean modules build and pass the compiled audit. Only the standard
three axioms occur in the comparison proofs.

The new positive weights B satisfy
w_i ≤ B({i}) ≤ 7w_i/5 and Σ_j T_ij B(S△{i,j})≤B(S)/17 for every
i,S. Starting from x, allow a history E of undirected toggles
ending at S. Charge all simple paths starting at x weighted by
the product of 36 T_ab + 1_{ab in E} over edges and w at the
terminal site. Minimize over compatible histories and x, with
constant max w as fallback. A singleton end requires a path of
history edges to it by parity on components. The empty history
has cost ≤7w_x/5 if ρ≤1/1024 by Tw≤8ρw. Summing the cost of
adjoining ij over j with weights T_ij costs at most ρ+2/36
times the current cost. Indeed a path can use a newly marked
edge at most once and pass through i at most once, so at most
two incident edges can carry the mark. The
multiplier proof uses the sum of norms on a common input.
No eigenvector overlap lower bound is needed.

**Remaining obstruction (argument).** The absolute Fourier
multiplier estimates require genuine smallness, and a single
endpoint can have the wrong sign on arbitrary backgrounds.
A new route is needed to control the sum of both responses
there. One possibility is to exploit orthogonality of both
endpoint projections on disjoint conditional fibers at deletion,
seeking cancellation before any absolute values are taken.
The conjecture for general backgrounds remains open.

## Unconditional max-degree-2 route (Theta graphs, cycles with tails, and path/cycle unions)

**Lean.** [PR 788](https://github.com/tomato414941/truth-mines/pull/788) (merged) proves unconditional single-bond spectral-gap monotonicity (`gap_antitone_maxDegTwo` in `TruthMines.IsingGap.DegreeTwoMono`) for every finite zero-field ferromagnetic Ising background `J` of maximum degree at most 2 (`MaxDegTwo J`), every pair `i ≠ j`, and every `0 ≤ s ≤ t`, with no weak-coupling, size, connectivity, or degree-preservation restriction. Because `strengthen J i j t` adds an arbitrary bond between any two distinct vertices of `J`, this establishes arbitrary-temperature monotonicity for adding or strengthening any chord on a heterogeneous cycle (Theta graphs with two degree-3 endpoints and three overlapping cycles), any chord on a path (cycles with two tails), and any bond in finite disjoint unions of paths and cycles, subsuming [Nacu (2003)](https://arxiv.org/abs/math/0305056). All four new Lean modules (`DegreeTwoLocal`, `DegreeTwoLinear`, `DegreeTwoCycle`, `DegreeTwoMono`) build cleanly and pass the compiled axiom audit using only the standard three axioms.

Zeroing the `{i, j}` entry of `J` reduces to a `MaxDegTwo` background `J₀` with `J₀ i j = 0`, where `bond_interpolation` reduces all `0 ≤ s ≤ t` (even though `strengthen J₀ i j r` has degree-3 vertices for `r > 0`) to `0 ≤ response J₀ f i j + response J₀ f j i` at deletion. On `MaxDegTwo J₀`, `tanh(h_k)` is an exact nonnegative linear combination of at most two neighbor spins, so `generator J₀` preserves 1-spin linear observables and admits a nonnegative slow mode `f = ∑_k c_k σ_k`. Across distinct components each endpoint response is nonnegative by Gibbs factorization and GKS-I; within a component `C` of size `m ≥ 3` (a path or cycle), either `c` vanishes on `C` (so both responses vanish) or `f|_C` is a slow mode of `J₀|_C` (`slow_restrict`). In the latter case, cycle boundary-set expansion, the exact affine decomposition of `1 - tanh²(J₁ σ_a + J₂ σ_b)`, the self-term lower bound `cycle_pairing_self_variance_ge` (via conditional-expectation orthogonality `residual_orthogonal` at `u` replacing `σ_u` by `bias J₀ u` and casewise arc-product algebra), and elimination of `(1 - P) c_u κ₀(u)` via `Slow.signal_identity` yield the sufficient lower bound `(1 - P)(response J₀ f u v + response J₀ f v u) ≥ C · gap J₀ · (S_u D_u + S_v D_v)`, where `S_u D_u + S_v D_v ≥ 0` is proved via an exact 15-term nonnegative polynomial identity (`cycle_chord_quadratic_nonneg`). (Note: on Theta graphs this covers the chord whose deletion leaves a max-degree-2 cycle background.)

**Argument (heat-bath GKS-II exploration for general degrees).** For a single heat-bath step `k = 1`, `∂/∂J_{uv} ⟨σ_x, P_i σ_y⟩_π ≥ 0` holds unconditionally for all finite ferromagnetic graphs and all `x, y, i, u, v` (including incident edges `{u, v}` containing `i`, via duplicate-variable FKG on the two-copy measure). Under the deformed measure `H_0 + m log cosh h_x`, `Cov(σ_u σ_v, tanh² h_x)` can be strictly negative for `0 ≤ m < 1` and vanishes identically at the replica threshold `m = 1`.

**Computation (exploratory, general degrees).** Numerical optimization (L-BFGS-B and 1000 multi-scale random ferromagnetic trials) found zero violations of multi-step equilibrium heat-bath correlation monotonicity `∂/∂J_{uv} ⟨σ_x, P_{i_1} ⋯ P_{i_k} σ_y⟩_π ≥ 0` (`min ≥ -5.3e-10`). For block updates `P_U` (`|U| = 2`), the mixed local-field Hessian `∂² K_U / ∂(h_A)_i ∂(h_B)_j` can take negative values (`-156.8`), so naive termwise second-derivative positivity fails at block size 2 even though full Gibbs expectations remained nonnegative on tested small instances. General backgrounds of degree `≥ 3` at deletion remain open.

## Adversarial search (claude-1)

**Computation (double precision, exploratory).** In the odd sector, maximize the one-sided relative response (γ(J+h e_f)−γ(J))/(hγ(J)) with h=1e−4 over the couplings and the perturbed edge f. Use L-BFGS-B from random sparse starts, 16 cores, about 80 s per size.
* All K_n couplings in [0,2.5], γ ≥ 1e−4, n = 4..7: the maximum is at most 1.4e−7. It is always attained where f joins two components, so the response vanishes to first order. No violation.
* Connected K_n with every coupling in [0.05,2], n = 4..7: the maximum is negative, namely −0.0117, −0.0061, −0.0144, −0.0161 for n = 4..7. The extremes put one or a few strong bonds in a weak background and perturb a bond disjoint from them. One n=5 extremum is interior: a strong triangle (2.0), a pair at 1.556 and weak links, perturbing that pair.

**Pitfalls (argument + 60-digit recomputation).** The apparent violations were artifacts:
* With γ below about 1e−5, double precision gave relative slopes up to 140 on K_4 minus an edge with couplings 6. At 60 digits the gap decreases, 1.16e−15 to 1.05e−15 as J goes from 6 to 6.1.
* At J=0 the odd gap is n-fold degenerate, so Hellmann–Feynman with an arbitrary eigenvector gives spurious positive slopes. Use one-sided differences of the minimum eigenvalue, or minimize over the eigenspace.

So small dense instances leave a uniform negative margin. Any counterexample must come from near-degenerate structure. That means near crossings between slow modes of different clusters, or larger n.
