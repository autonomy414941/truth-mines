# Fixed-alphabet second term for non-overlapping codes

Status: solved

## Target

Determine the logarithmic correction to the optimal fixed-alphabet non-overlapping code size S_n(q). If a=1−1/q the conjectural normalized expansion is nS_n(q)/qⁿ = (a/e)(1+log_q(n)/n)+O_q(1/n).

## Result

Lean: [PR 635](https://github.com/tomato414941/truth-mines/pull/635), SecondOrder.logarithmic_correction, proves for all q≥2, n≥1024 that |n S_n(q)/qⁿ − (a/e)(1+log_q(n)/n)| ≤ 68/n with a=1−1/q. Both inequalities are uniform in q. All 14 modules passed the compiled axiom audit and the static gate. No external asymptotic bound enters the proof.

## Evidence and route

Argument (primary sources): [Blackburn, Theorem 1](https://arxiv.org/abs/2611.21913v3) gives an upper error O_q(n^(−1/4)). [Yoshida](https://doi.org/10.5281/zenodo.24690069) achieves the displayed expansion for an explicit family and leaves the coefficient for the optimum open. The key is the matching upper bound over arbitrary integer partition profiles, including binary ones.

Argument: Blackburn's Lemma 13 bounds the objective by a multiple of the product of the left and right remaining masses after a cutoff, plus a convolution term. Moving his cutoff near n leaves uncontrolled products in that last term. The proof here changes both the scale and the weights.

## New route

Lean (SecondOrder.Upper): cut at h=floor(n/2). Scale counts by (z/q)^i where z is the first positive root at which one of the partial sums reaches one. Define A_i,B_i scaled, X_j=1−∑_{i≤j}A_i, Y_j similarly, δ=z−1, c=1/q. The product identity gives δ≥0, total scaled mass of pairs with i,j≤h and i+j>h equal to δ, and A_j+B_j≤δ+X_{j−1}Y_{j−1}. Let W_j be the scaled half-horizon completion weights. Then W₀=1, W_j=max((A*W)_j,(B*W)_j)≤1. Set e_j=max(0,A_j−aX_{j−1},B_j−aY_{j−1}). Since X₁,Y₁≤a, each e_j≤δ. Each positive excess on the A side forces X_j<cX_{j−1}, so all its contributions after the first k cost at most c^k. Orient so A₁+A₂≥c+1/8. A positive B excess at j≥3 then implies Y_{j−1}≤8δ, costing at most 8δ in total. Thus E=∑e_j≤(k+10)δ+c^k.

Unroll the weight recurrence around a to get W_j≤a+∑_{1≤i≤j}e_i W_{j−i}, first giving W_j≤a+E and then W_j≤a+δ+(a+E)E. Pairing these weights with the truncated product bounds the normalized objective times zⁿ by δ times this last value plus at most δ² for the even-length central term (c A_h B_h≤δ² because X_h or Y_h vanishes). Take k=ceil(log_q n). Absorb the first kδ in (1+δ)^k and optimize the main term by Levenshtein's bound at n−k. The rest costs O(1/n²) uniformly, using (1+δ)^n ≥ (1+nδ/4)^3. Lean gives n²S_n(q)/qⁿ ≤ (a/e)(n+log_q n)+68 at every n≥1024, q≥2 (SecondOrder.upper), using the actual finite code maximum.

Lean for matching lower (SecondOrder.lower): take z=1+1/n and ρ=z/q, and greedily choose left digits floor(X_{j−1}/ρ^j). They are at most q−1 and feasible, since the second level has at least q−1 words and from then on the total count cannot decrease. The remainders satisfy 0≤X_j<ρ^j. On the first k=floor(log_q(n/4)) levels the digits are all q−1, so N_i=X_i−ρX_{i−1}=−δ. For later i, |N_i|≤ρ^i. The prefix identity ∑_{i=0}^{m−1}X_i B_{m−i}=δ+X_m implies B_m=(1−ρ)δ+N_m−∑_{i=1}^{m−1}N_i B_{m−i} for m≥2. Hence B_m≥aδ−O(δ²) for m near n, and a second substitution at n gains k a δ². Take t=ρ in the digit construction. Lean checks the error using ρ^(k+1)≤8δ and nρ^(n−k)≤4δ², giving uniform error 61/n in the normalized lower estimate.
