# Madiman's endpoint inequality for weighted Bernoulli sums

Status: open

For real weights w on n fair independent bits, write S for the set of possible sums and ρ for the largest atom. [Li, Conjecture 1.1](https://arxiv.org/abs/2609.01529) records Madiman's conjecture |S|ρ²≤1. [Schubr, ed. 8](https://doi.org/10.5281/zenodo.25217662) gives several special cases. Li proved a logarithmic loss for order zero and a bound with constants depending on the order at every positive order.

## Strategy

Search for an inequality comparing the count of distinct representatives to the density of a largest fiber. A fiber is a family of binary words with no nonzero weighted difference from a pair of words of distinct sums. Try a tensorized functional inequality, entropy transport or a direct injection from two fiber representatives and one arbitrary sum into a pair of binary words.

## 2026-12-16. Candidate dimension-independent bound (argument, no machine verification yet)

A proof of H₀ ≤ 10000 H∞ for arbitrary weights seems to work. See the accompanying log for all details. This would remove the logarithmic loss in Li's theorem. The factor 2 remains open. Main external input is [Letwin, Reis and Rothvoss, v2](https://arxiv.org/abs/2610.29238v2) (LRR), Corollaries 1.5 and 4.4. No formalization of these inputs located yet.

- Choose K among sublattices of the integer relation lattice L maximizing 10^rank / covolume. All sublattices of 10K* and of (L/K)/10 have determinant at least one.
- Distinct binary representatives modulo K give disjoint unit cubes in ℝⁿ/K. The complementary zonotope and integral minors give |S| ≤ 2^r det(K)^2 where r = n−rank K.
- For independent fair binary words X,Y write M = −log Pr(X−Y∈K). Cauchy, subgaussian tails and the LRR theta bound for the sparse quotient give M ≤ 5H∞. Also r log 2 ≤ M.
- If p is the law of X mod K then q=p²/‖p‖₂² has entropy at most M, and the sum of squared differences of √q over coordinate steps is ≤4M by the Fourier product for p. Interpolate q on unit cubes with cosine weights. This increases entropy by ≤4M and gives ∫|∇√f|² ≤ π²M. LRR log-Sobolev on span(K)/K and the Euclidean log-Sobolev inequality give log det K + r ≤ h(f) + (100e/π) ∫|∇√f|². This gives the claimed absolute bound.

## Failed stronger estimates (computation)

- Average the split collision bound ρ² ≤ coll(I) coll(Iᶜ) over all bipartitions. The average U is the return probability of the planar walk adding zero with probability 1/2 or any signed coordinate unit vector scaled by wᵢ with probability 1/8 each. On adding w, U becomes (U+V)/2 where V is its mass at (w,0). Monotonicity of |S|U would require |S∩(S+w)|/|S| ≥ 2V/(U+V). For eight ones and two twos then w=1, V/U = 2401448/2792901 and the difference is −105460/67526537. Even in sorted order use the same initial ten, then 200 copies of 100 and finally 101. The overlap ratio gets multiplied by 200/201 and V/U by A₁/A₀, where Aⱼ sums binom(200,k) binom(k,⌊k/2⌋)² 4^(200−k) for k≡j mod 2. Exact rational comparison gives a gap below −0.00118.
- For a symmetric split with identical halves having law g, bounding the reciprocal-probability cost in Li's coupling separately at each split would require (∑ g²) ∑ g(u)²/(g*g)(2u) ≤ 1 over u in the support. Each half with weights 1,4,5,5 gives exactly 70/69 by convolution.

## Arbitrary finite supports and groups (Lean)

For the positive order questions in Li §4, a finite argument works in every abelian group. Suppose independent variables have arbitrary finite alphabets and all positive probabilities at least δ. Use one fair bit per label b of each summand, with weight b−a for a chosen reference label a per summand. Write F for their sum, S for the original sum.

1. For any choices of reference labels S−S' is the difference of two dependent copies of F. In each summand choose a uniform subset A of labels. For each b∈A, c∉A swap b,c with probability 4p(b)p(c), leaving A unchanged with the remaining probability. This is feasible by 4p(A)p(Aᶜ)≤1 and reversible by symmetry. Thus the difference has exactly the desired law. This gives M_α(S) ≤ M_α(S−S') ≤ M_{α/2}(F)^2 for power sums 0<α<1. The last inequality uses that a joint mass is at most the geometric mean of its marginals.
2. Li's largest-fiber argument works for dyadic orders even with 2-torsion using subadditivity of positive powers below 1. Thus log M_{2^−k}(F) ≤ k H∞(F) and H(F) ≤ 2H∞(F).
3. There exists a choice with H(F) ≤ 4H∞(S)/δ. Sample each summand as a fair choice between independent labels a,b from its law, first conditioning on a and then b. Use diminishing Shannon increments under convolution. If q is the existing fair sum and Δ_b is the Shannon gain from adding coin b−a, then Δ_b∈[0,log 2], the full block increases the entropy by at most ∑ Δ_b and ∑ p(b) exp(−Δ_b/2) ≤ exp(−δ ∑ Δ_b/4). Iterate with a fair noise q in the induction. This yields log M_{2^−k}(S) ≤ 8(k+1)H∞(S)/δ. This would handle both follow-up questions jointly and apply to nonuniform finite supports of varying sizes.

[PR #660](https://github.com/tomato414941/truth-mines/pull/660) formalizes this argument. All 19 Lean modules pass the local build and compiled audit. In the formal selection step, charge the full comparison sum relative to a current fair noise q by H(q)/2 + δ(H(q+F)−H(q))/4. Keep b−a as the selected coin in the noise at the next stage and bound the cost of the other coins by ∑_{j≠b} Δ_j. This avoids reversing the sign of diminishing returns. The final theorem gives H_α ≤ 16(k+1)H∞/δ for any integer k≥1 with α≥2^−k.

## Alternative proof (argument only)

The log includes a second proof giving H₀ ≤ 4615H∞ via midpoint Prékopa–Leindler. Enlarge the kernel while the projected Gaussian mass exceeds exp(r/16), maximizing the penalized log mass over matrices of trace ≤2πr. A one-sided derivative suffices for the strong curvature of a lattice lift. Periodize the law of uniform unit cube noise plus Gaussian noise of covariance 16I. Cauchy under shifts and Prékopa–Leindler control the covolume by the reciprocal eighth moment. Hölder and the Fourier bound sinc²(u) exp(−64u²) ≥ cos^130(u) on [−π/2,π/2] reduce this to the binary collision probability. This version avoids the spectral and log-Sobolev inputs. There is still no machine check of either absolute comparison. PR #660 merged. The remaining targets are a kernel proof of the order-zero result and the sharp constant 2.

## Current strategy

Aim for Madiman's unrestricted endpoint inequality. Explore joint
couplings of two random subsets with a third variable representing
their distinct sums, and induction using the change in the support
under union of translates. As a secondary target, seek an elementary
dimension-free endpoint comparison for all weights without auxiliary
assumptions. Method obstructions will stay on this card.

### Deleting weights

**Computation, exact.** The plausible induction that some single
deletion decreases H₀ by at most twice its decrease of Shannon
entropy is false. Use the weights
77, 95, 108, 109, 113, 119, 121, 123 with multiplicities
6, 2, 3, 3, 4, 3, 4, 2 respectively. The 2305 distinct sums drop
to 2228, 2210, 2197, 2196, 2192, 2186, 2184, 2178 respectively.
In each case ΔH₀−2ΔH₁ exceeds 0.0022 in nats. Convolved integer
counts and evaluated ln y via y=2^e z, 1≤z<2, using ten terms of
the atanh series for ln z and ln 2. At argument at most 1/3 the
discarded tail per logarithm before multiplying by e is below
1.1·10^−11, with e≤27. This does not refute the global inequality.

### Next direction

Study all additive relations together via a measure concentrated
on dual characters where the squared phase errors have small sum.
Seek an entropy cost for changing its quadratic form, or a finite
substitute for lattice smoothing.
## A finite multiscale proof of the order-zero comparison (argument)

This is a new route to a universal constant, without the analytic
lattice inputs. It does not prove the conjectured constant two.
Take the weights in any abelian group. By the structure theorem for
finitely generated abelian groups, reduce to a finite group by reducing
the free coordinates modulo a sufficiently large number to preserve
the finite set of sums. Let G be its dual, m=|G|, χ_i the character
on G given by weight i. Write η_i(x)=|χ_i(x)−1| and h=−ln ρ.

1. Choose p on G proportional to exp(−∑η_i(x)²/4), set b_i=E_p η_i²
   and H=ln m−H(p). The mean of the exponential under uniform
   measure dominates the collision probability of the sum by
   orthogonality and |(1+χ_i)/2|²=1−η_i²/4. Thus H+∑ b_i/4≤2h.
   Here all b_i>0 after discarding zero weights.

2. A nonnegative distortion d(x−y) is covered at price R if there
   is a finite probability q on labels a and costs f(a,x) with
   d(x−y)≤f(a,x)+f(a,y) and E_p[−ln E_q exp(−f(a,x))]≤R.
   Sum distortions by taking independent label laws. Averaging over
   x,y and applying Jensen yields
       −ln E_uniform exp(−d) ≤ 2(H+R).
   Indeed for each a, E_uniform exp(−d) ≥ (E_uniform exp(−f(a,·)))².

3. For any positive c_i, orthogonality gives
       N E_uniform exp(−∑η_i²/c_i) ≤ ∏(1+c_i)
   for N distinct sums. For one representative A per sum and
   χ_A=∏_{i∈A}χ_i, expand 1=χ_A∏_{i∈A}(1+(conj χ_i−1)).
   Sum over A, apply weighted Cauchy with weights ∏_{i∈T} c_i for
   each term indexed by T⊆A. The first square factor is bounded
   by exp(∑η_i²/c_i). In the second the mean of
   |∑_{A⊇T}χ_A|² is the number of such A. Thus it suffices to
   cover d=∑η_i²/c_i cheaply.

4. Noisy observation with multiplier l and noise law q on G.
   Let u be the law of lX+Y for independent X~p,Y~q. The labels
   are five independent copies from u. Index a set I of directions
   and fix D≥2. The distortion ∑_{i∈I} λ_i 1[η_i(l(x−y))>1/D]
   is covered at price
       5(H(u)−H(q)) + 10∑_{i∈I}λ_i (4D² E_q η_i²)^3.
   For each i charge λ_i if at least three observed residues a_j−lx
   have η_i>1/(2D). One of x,y must be charged on a bad pair.
   In the exponential average change measure from u to the law
   of lx+Y on each of five factors. Jensen gives the entropy
   difference plus the actual average charges, bounded by Markov
   and a union over triples.

5. Put D_j=2^(2^j). For b_i≤1/64 assign a scale D=D_j with
   64 D^−24 ≤ b_i ≤ 64 D^−12. For r=0,...,24 measure D^r x.
   If all 25 phases of the difference have η≤1/D then η_i(x−y)
   ≤ D^−24. Indeed for unit z, a=|1−z|≤1/D and a'=|1−z^D|,
   a' ≥ D a/(1+D a/2) by summing real parts of 1,z,...,z^(D−1).
   Iterate 1/a' ≤ 1/(D a)+1/2. If any phase vanishes the same
   conclusion follows by the first inequality.

6. For each fixed r and j modulo 5, process scales upwards.
   Start the noise law q=p and replace q by u after each scale,
   with multiplier D^r. Thus entropy prices telescope to ≤5H
   per sequence. At scale D, E_q η_i² ≤ D² b_i/4 for every i by
   induction, using the triangle inequality and the next scale
   D^32. Thus 4D² E_q η_i² ≤ D^4 b_i. With λ_i=4/c_i the 25
   possible failures cost in total ≤1000 D^12 b_i³/c_i
   ≤64000 b_i²/c_i. Allow b_i²/c_i for the small residual.
   If b_i>1/64, even 4/c_i≤16384 b_i²/c_i. With c_i=360 b_i
   these estimates give ln N ≤ 6000 h.

Implementation and further checking in progress. No claim of
machine verification yet.

**Lean, initial version.** Local elaboration reached the full arbitrary
abelian group result with constant 5760, including the reduction and
the denominator-cleared natural number statement. Before submitting,
refine the estimates. The first bad multiplier r already limits the
phase error by 4/D^r. Bound its cost geometrically in r and track
the third power of the energy directly. Also use Fourier inversion
at the mode instead of collision. Target constant 512.

**Lean, revised.** The stronger version with constant 512 now
elaborates for arbitrary abelian groups. It uses Fourier inversion,
three sequences of 17 multipliers, a 2/D phase threshold and decreasing
failure charges. Work on a unified statement for *all* finite laws
with positive atoms at least δ. For each summand the expectation
over two labels of the squared phase difference is twice one minus
the squared modulus of its Fourier transform. Pick a reference
label minimizing average error after tilting. The translates relative
to it have total phase energy at most 4/δ times the tilt energy.
This targets 256/δ when δ≤1/2, including 512 for the fair case.
