# Binary Sidon sets in the hypercube

Status: open

For C⊆{0,1}ⁿ with all unordered sums distinct under coordinatewise integer addition, determine the rate (log₂ |C|)/n, in particular whether it is at most 1/2+o(1). The Cohen–Litsyn–Zémor upper bound is about 0.57525. See [the discussion of the constant-weight version](https://arxiv.org/pdf/2603.27639#page=8) and the [formal conjectures entry](https://firsching.ch/formal-conjectures/src/FormalConjectures/GreensOpenProblems/%C2%AB31%C2%BB/).

## Approach

Investigate distance distributions. The number of ordered distinct pairs at distance d is at most binom(n,d) 2^d by unique differences. Seek stronger constraints across distances using the Fourier spectrum of the indicator and the restrictions on repeated coordinate projections. Compare with the LP methods for error-correcting codes and the entropy method for the two-user adder.
