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

Quantify all lengths as powers of a single s ≥ log n and bound the failure probability. Compare the resulting finite obstruction with the support of the separating statistics in Burudgunte, Valiant and Wang, especially Eq. (22). Check for a more direct route to their published theorem.

## Branch / PR

Branch average-trace-reconstruction under development.
