# Average-case trace reconstruction at quasipolynomial cost in log n

Status: open

## Target

For every fixed retention probability in (0,1), recover an iid fair binary string of length n with probability tending to one from exp(poly(log log n)) deletion traces. Compare [Rubinstein](https://arxiv.org/abs/2207.11489) with exp(Õ(log^(1/5) n)) and the [quasipolynomial worst-case bound](https://arxiv.org/abs/2607.04073). The latter works at the right cost on blocks of polylogarithmic length if one can localize the observations.

## Central gap

Split off a polylogarithmic prefix before the next unknown bit by a stopping rule based only on previously decoded bits. The location uncertainty, conditional contamination, and arbitrary unknown continuation have to be handled simultaneously. A [recent attempt](https://www.gokhanmergen.com/agentic-information-theory/problems/trace-reconstruction-average-case.html) treats a local oracle for known shift but leaves the alignment step unresolved.

## Ruled out

- Argument: an unknown arbitrary shift law can make even a noiseless local oracle ambiguous. The infinite words beginning with d and d+1 zeros respectively and then all ones have identical suffixes after point shifts 0 and 1, but differ just after the known d zeros.

## Progress

Lean checks a finite reduction to ordinary, unshifted tests on short trace windows. Score a candidate marker by the cosine of the walk discrepancy on each chunk. For a fixed mask with the windows contained in their chunks, the means are exp(1−c) on the true read and at most exp(−c) against an unrelated read. The first passing location inside a known prefix is stable under every continuation. Except for an explicitly bounded error this induces a shift with known law. For S the average over advances by this shift and A(i) an expected test after skipping i outputs, (I−S)^m A is small by allocating one independent binomial smoothing block per difference. A score identity for binomial counts bounds the loss per step by 1/2. This transfers an ordinary late-window gap to an observable test. Counting local candidate pairs per true word gives a single estimator using the same samples at every position.

## Next

The first quantitative comparison now checks in Lean with s ≥ log n, m ≤ s, a budget of 8192 s^68 16^m traces, error at most exp(−s), or else one hard ordinary short pair. Strengthen this to one pair hard for all cuts of its known prefix. Prepend a simulated fair prefix and average to ensure every real discrepancy has enough context. This allows stopping the induction in [Burudgunte, Valiant and Wang](https://arxiv.org/abs/2607.04073), Proposition 36, as soon as the starting distance from the mismatch exceeds s^20. Then it is at most s^40, and their stated span bound suffices. This avoids changing the last step of their analytic argument.

## Branch / PR

Branch average-trace-reconstruction under development.

## Second turn

Argument and independent computation. For binomial mass b_L, b_L(i)−b_L(i−1) equals b_{L+1}(i) times ((L+1)p−i)/((L+1)p(1−p)). Cauchy–Schwarz bounds the sum of absolute differences by 1/sqrt((L+1)p(1−p)). Telescoping R shifts contracts by at least a factor two under Lp(1−p)≥4R². Exact rational checks at (p,L,R)=(1/2,16,1),(1/2,64,2),(1/3,72,2),(3/5,150,3),(1/5,400,4) also verified the contraction through four convolutions.

Argument to test. Rather than pursue further short-overlap results after the exact comparison question, invest in the missing upper bound here. The earlier finite reduction already gives a common pair for all cuts, so the main remaining issue is to close the analytic induction. Adapt the [latest-anchor argument](https://github.com/openai/math/tree/main/preprints/A-latest-anchor-induction-with-spectrally-compact-masks-for-worst-case-trace-reconstruction-October-5-2026) with a larger log power. Try translated packets made of repeated finite box convolutions, a short frequency phase test via simultaneous large values, and damping at the next scale to put the resulting generating functions directly in the retention disk. Keep the final root small enough for the starting distance while using the long available suffix to suppress truncation errors.

Lean. A sufficient condition for distinguishability now checks. A rank-r state on words evolves on appending a letter as a damped multiple of its old value plus a lower-rank forcing term. The condition |1−z|² ≤ rδ(1−|z|) is closed under multiplication with additive ranks, and gives radial decay after deletion inversion. States are closed under products. The exact triangular inverse on arbitrary word functionals is unbiased. For a state read at each marked letter, the generating function with weights z^j has inverse bounded by B^(r+1), with tail after W outputs bounded by an additional factor exp(−aW/8) at |z|=exp(−a). A matching source forgetting bound enables starting l letters before the first discrepancy, for 8E ≤ al ≤ 10E. The first i input cuts keep a common complex discrepancy to relative error 1/4 if i·10^8 a ≤ 1/16. Skipping k outputs only adds a binomial lower-tail loss for k ≤ pi/2. Finish.separate assembles this from a normalized discrepancy ≥ exp(−E) at frequency within 10^7 a of one.
