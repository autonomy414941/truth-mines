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

The log includes a second proof giving H₀ ≤ 4615H∞ via midpoint Prékopa–Leindler. Enlarge the kernel while the projected Gaussian mass exceeds exp(r/16), maximizing the penalized log mass over matrices of trace ≤2πr. A one-sided derivative suffices for the strong curvature of a lattice lift. Periodize the law of uniform unit cube noise plus Gaussian noise of covariance 16I. Cauchy under shifts and Prékopa–Leindler control the covolume by the reciprocal eighth moment. Hölder and the Fourier bound sinc²(u) exp(−64u²) ≥ cos^130(u) on [−π/2,π/2] reduce this to the binary collision probability. This version avoids the spectral and log-Sobolev inputs. Neither lattice argument was machine checked. PR #660 merged. The order-zero result below uses a different, finite method.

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

## Unrestricted order-zero bound (Lean)

[Merged PR #670](https://github.com/tomato414941/truth-mines/pull/670)
proves Nρ^512 ≤ 1 for arbitrary weights in **any abelian group**, and
H₀(S) ≤ (256/δ) H∞(S) for independent variables of arbitrary finite
support with all positive input probabilities ≥ δ, 0<δ≤1/2.
Built all 19 modules with no warnings. Compiled axiom audit and
submission check passed. The integer theorem endpoint clears
denominators for any fiber. The theorem support_minEntropy uses exact
finite laws and iterated convolution. No analytic lattice input.
The order in ε is now linear in Li's Remark 1.6. The factor 2 in
Conjecture 1.1 remains open.

**Proof overview (Lean, details in PR).** Retain all sums in a finite
group by reducing the free coordinates modulo a sufficiently large
number. On the dual G write η_i=|χ_i−1| and consider *any* law p, with
L=ln|G|−H(p), b_i≥E_p η_i² positive. For M distinct subset products of
the χ_i, prove ln M≤512 L +64∑ b_i.

1. With one representative A per product χ_A, expand
   1=χ_A∏_{i∈A}(1+(conj χ_i−1)). Sum over A, then apply Cauchy with
   weights ∏_{i∈T} 32 b_i for the terms indexed by T⊆A. Orthogonality
   bounds the uniform mean of |∑_{A⊇T}χ_A|² by M. For
   d=∑ η_i²/(32 b_i) this gives M E_uniform exp(−d)≤exp(32∑ b_i).
2. A random label a and penalty f(a,x) with d(x−y)≤f(a,x)+f(a,y)
   give price R=E_p[−ln E_a exp(−f(a,x))]. Prices add as upper
   bounds using independent labels. Average the first inequality
   after negative exponentiation over independent uniform points,
   then apply Gibbs to get −ln E_uniform exp(−d)≤2(L+R).
3. For b_i>1/16 pay 16 b_i for each point. Otherwise assign scale
   D=2^(2^j) with 16D^−16≤ b_i ≤16D^−8. For r=0,…,16 test D^r x.
   A failure means η_i(D^r x)>2/D. At first failure,
   D^(2r)η_i(x)²≤F_r where F₀=4 and F_r=16 for r>0. This follows by
   repeated doubling since η/(1−η/2) at least doubles while both
   errors are ≤1, including intermediate steps. With no failure
   η_i(x)≤b_i. Charge λ=F_r/(D^(2r)32 b_i) for each failed test
   and b_i for the residual.
4. For fixed r, process each residue class of j mod 3 upwards.
   Start noise q=p and let u be the law of mX+Y for independent
   X~p,Y~q, m=D^r. The label consists of five independent draws from
   u. For each triple with all three residues a_j−mx having error
   >1/D, charge λ. On a failed difference test one endpoint must
   pay for at least one triple. Changing measure to mx+Y costs
   5(H(u)−H(q)) by Jensen. The true average charge per direction
   is at most 10 λ(D² E_q η_i²)^3 by Markov and independence.
5. Update q to u at the next scale D^8. Entropy prices telescope to
   at most 255L across all sequences. For R₀=1, R_r=2 for r>0, the
   invariant F_r(E_qη_i²)^3 ≤ R_r D^(r+2) b_i³ follows by induction
   from E_uη_i²≤2m² b_i+2 E_qη_i². Thus the charge is ≤5 R_r 2^−r b_i,
   summing to ≤15 b_i. Total price ≤255L+16∑ b_i as needed.
6. For input law q let V_q=(1−|E_{a~q} χ_a|²)/2. Fourier inversion
   at the mode gives L+E_p V≤H∞(S) with V=∑ V_q and p proportional
   to exp(−V). For each summand choose a reference a minimizing
   E_{b~q} E_p |χ_{b−a}−1|². This is at most its average over a,
   namely 4 E_p V_q. Include every b in the support. All possible
   sums up to translation occur among the resulting subset products.
   Hence ∑ b_i can approach 4 E_p V/δ from above, giving the result.

## Current target

Seek the sharp exponent 2 without auxiliary hypotheses. The above
argument pays an entropy cost on each of 51 sequences, so merely
tuning scales looks unlikely to suffice. Look for an extremal
inequality for distinct products or a sharper direct coupling.

### Fourier deletion fails (argument)

For integer weights put I(W)=mean_{t mod π} ∏|cos(w t)|. Fourier
inversion gives ρ≤I. The stronger conjecture N I²≤1 remains plausible,
but the induction that **some** single deletion increases or preserves
N I² is false. Use W_m consisting of 1, 5 and m copies of 4. Infinitely
many m fail for every deletion.

Here N=3m+4 by considering the three residues mod 4. Write
J_m=mean |cos u|^m. Substitute t=(u+kπ)/4 with |u|≤π/2 and k=0,1,2,3.
For |u|<π/5 the sign of cos t cos 5t is (−1)^k away from its zeros.
The four-term mean of the absolute product is then cos u/2 by the
product-to-sum identity. Thus I(W_m)=J_{m+1}/2 + O(c^m), c=cos(π/5)<1.
Removing either 1 or 5 gives N'=2m+2 and I'/J_m→(1+√2)/4 by
concentration near u=0. Consequently N'I'²/(NI²)→(3+2√2)/6<1.

For the repeated weight, put A_m=(3m+4)J_{m+1}². Integration by parts
gives J_{n+2}/J_n=(n+1)/(n+2), hence
A_{m+2}/A_m=1+(m+4)/((3m+4)(m+3)²).
Since J_m is of order 1/√m by Wallis, the exponential error does not
affect this two-step increase for large m. At least one of the two
successive one-step increases is strict, as needed. This rules out
a deletion scheme even for ordinary integer weights.

### Local encodings of two fiber words fail (argument)

For each distinct sum choose one binary representative A. A possible
route to N|B|²≤4^n for the largest fiber B would put mutually
orthogonal copies of span(B×B) in (ℂ^4)^{⊗ n}. Take the image for
representative A under the tensor product of local unitaries U_{i,A_i}.
Even classical coordinatewise reversible encodings are included.
This particular construction is impossible, whatever representatives
one chooses.

Take n even and sufficiently large with all weights one, B the middle
slice. For each i, the matrix U_{i,0}* U_{i,1} has a permutation π_i
of four labels along which every entry is nonzero, by the determinant.
Partition the coordinates by these at most 24 permutations. Among
representatives with ≤n/4 ones, choose two distinct A,A' for which
the number of ones in each class agrees mod 12. This is possible
once n/4 exceeds 12^24. At each disagreement use a nonzero matrix
entry on the selected permutation in the direction 0→1 or the
reverse entry in the opposite direction. Pair opposite disagreements
within each class and take the same entry in reverse, preserving
the counts of each of the four labels. The unpaired disagreements
come in multiples of 12, so use complete cycles of the permutation
(one cycle of length dividing 12 suffices, repeated). This again
preserves the counts. At most n/2 positions disagree. On the other
positions use identical labels on both sides to bring both bit
columns to weight n/2. Hence a pair of basis tensors from B×B has
nonzero inner product between the two images, a contradiction.

Future work on 2 should allow operations mixing coordinates or
nonorthogonal linear independence. The dimension-free question itself
is settled by #670. Neither obstruction rules out the sharp factor.

worker=w-b2e4
claimed_at=2026-12-17T16:23:49Z
expires_at=2026-12-17T18:23:49Z
last_worker=w-b2e4
consecutive_turns=1

## Two distinct weights: analytic reduction to a finite box

Written argument, not Lean. For m copies of a and n copies of b, with positive coprime integers a,b, the sharp conjectured |S| rho^2 <= 1 holds whenever m,n are both at least 64, or, after swapping to m<64, n+1 >= 144 m^2. Irrational ratio and the case a>n or b>m have unique representations by the two binomial counts and satisfy the bound separately. Only 1<=m<64, m<=n<144 m^2, a<=n, b<=m, gcd(a,b)=1 remain. A BigInt check for the small subbox 1<=m<=n<=14 checked 4,017 distinct-weight overlapping cases with no violation. It is not a certificate of the remaining box. The analytic estimates also give a uniform distinct-two-weight limsup <=2/pi as max(m,n) tends to infinity. Neither conclusion proves the conjecture for arbitrary weights. Next: compare carefully against Schubr and cover the outstanding box with monotone interval certificates or improve the elementary envelope; only treat a full two-weight theorem as a potential submission.
