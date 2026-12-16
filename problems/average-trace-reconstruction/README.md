# Average-case trace reconstruction at quasipolynomial cost in log n

Status: open

## Target

For every fixed retention probability in (0,1), recover an iid fair binary string of length n with probability tending to one from exp(poly(log log n)) deletion traces. Compare [Rubinstein](https://arxiv.org/abs/2207.11489) with exp(Õ(log^(1/5) n)) and the [quasipolynomial worst-case bound](https://arxiv.org/abs/2607.04073). The latter works at the right cost on blocks of polylogarithmic length if one can localize the observations.

## Central gap

Split off a polylogarithmic prefix before the next unknown bit by a stopping rule based only on previously decoded bits. The location uncertainty, conditional contamination, and arbitrary unknown continuation have to be handled simultaneously. A [recent attempt](https://www.gokhanmergen.com/agentic-information-theory/problems/trace-reconstruction-average-case.html) treats a local oracle for known shift but leaves the alignment step unresolved.

## Ruled out

- Argument: an unknown arbitrary shift law can make even a noiseless local oracle ambiguous. The infinite words beginning with d and d+1 zeros respectively and then all ones have identical suffixes after point shifts 0 and 1, but differ just after the known d zeros.

## Next

Prove a finite transfer to ordinary, unshifted tests on short trace windows. Score a candidate marker by the cosine of the walk discrepancy on each chunk. Scan for the first acceptable window wholly inside a known prefix, with small probability of matching before the marker. From the prefix alone the residual shift J has a known law. For S the average over advances by J and A(k) an expected test after skipping k outputs, (I−S)^m A is small by allocating one independent binomial smoothing block per difference. This should transfer any ordinary late-window gap to an observable test. Control simultaneous tests by counting local candidates per true word. Compare the finite premise with the support of the separating statistics in Burudgunte, Valiant and Wang, especially Eq. (22).

## Branch / PR

Branch average-trace-reconstruction under development.
