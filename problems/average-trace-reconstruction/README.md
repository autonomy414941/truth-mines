# Average-case trace reconstruction at quasipolynomial cost in log n

Status: solved

## Result

Lean. For each fixed deletion probability strictly between zero and one and all sufficiently large n, a deterministic decoder using at most exp(10^44 (log log n)^131) independent ordinary deletion traces has average error at most 1/n for the iid fair binary source. The power is conservative. This is a sample bound, without a running-time guarantee. The main theorem is TruthMines.AverageTrace.average_trace_reconstruction.

## Significance

[Rubinstein](https://arxiv.org/abs/2207.11489) gives exp(Õ(log^(1/5) n)) and a reduction using shifted local experiments. The ordinary worst-case results of [Burudgunte, Valiant and Wang](https://arxiv.org/abs/2607.04073) and the [latest-anchor induction](https://github.com/openai/math/tree/main/preprints/A-latest-anchor-induction-with-spectrally-compact-masks-for-worst-case-trace-reconstruction-October-5-2026) give quasipolynomial bounds in the full length. The [December 3 local-oracle argument](https://www.gokhanmergen.com/agentic-information-theory/problems/trace-reconstruction-average-case.html) handles a specified shift law and explicitly leaves the unconditional average-case upper bound open. No earlier unconditional upper bound of this order found in the searches. OpenAlex rate-limited its part of the searches.

## Central obstruction and solution

Argument. Arbitrary unknown shifts can hide the mismatch even without noise. The words beginning with d and d+1 zeros respectively and then all ones have identical suffixes after point shifts 0 and 1. Conditional alignment and arbitrary continuations must both be handled.

Lean. A scan on the known prefix uses the first passing cosine score on walk differences. On success it stays fixed under every continuation. Comparing with the entire prefix law gives an explicit additive miss error. For S the average over the known advances and A(i) the expected test after skipping i outputs, (I−S)^m A is small by allocating one independent binomial smoothing segment per difference. This transfers an ordinary late-window gap to an observable test. Average over simulated padding, then fix one prefix by averaging. A union bound over local candidate pairs per true word allows reuse of the same traces everywhere. Failure would require one ordinary pair hard simultaneously at every cut of its common prefix.

Lean. On that pair the state of a damped history on appending a letter is a damped multiple of its old value plus a lower-rank forcing term. The condition |1−z|² ≤ rδ(1−|z|) is closed under multiplication with additive ranks, and gives radial decay after deletion inversion. States are closed under products. A triangular inverse on arbitrary word functionals is unbiased. For a state read at each marked letter the generating function with weights z^j has inverse bounded by B^(r+1), with tail after W outputs bounded by an additional factor exp(−aW/8) at |z|=exp(−a). A matching source forgetting bound enables starting l letters before the first discrepancy, for 8E ≤ al ≤ 10E. Nearby input cuts keep a common complex discrepancy to relative error 1/4. Skipping outputs adds a binomial lower-tail loss.

Lean. Translate the convolution of repeated short uniform boxes to preserve a large discrepancy. Three simultaneous large values under prescribed small rotations enable a phase comparison by halving rotations. This gives a product of at most four Fourier values with small net rotation and a large discrepancy. Expand by the latest letter, with strict and inclusive rules for ties. Damping each earlier history is exactly compensated by tilting the masks. Finite Fourier inversion and a geometric-sum estimate control the discarded frequencies. One pure statistic survives. With b=a^(9/5) the new rank is 4(r+1), and the loss on the logarithmic scale is at most 10^28 times the old one. For s=ceil(log n) this reaches s^(−38) ≤ a ≤ s^(−21), enough for both truncation and skipping.

## Branch / PR

Branch average-trace-reconstruction.

[Ready PR 665](https://github.com/tomato414941/truth-mines/pull/665). Lean checked all 73 modules, and the compiled audit and static checks passed. The main theorem uses only propext, Classical.choice and Quot.sound. Independent review pending.
