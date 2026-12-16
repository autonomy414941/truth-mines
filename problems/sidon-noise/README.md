# Integer B₂ codes over larger alphabets

Status: open

For C⊆{0,...,q−1}ⁿ with unique unordered sums under coordinatewise ordinary addition, upper bound the asymptotic base-q rate. Aim at new unrestricted upper bounds for larger alphabets. Compare [Della Fiore, Table I](https://arxiv.org/pdf/2603.27639#page=6) (q=9,...,13), Wang, and Lindström.

## Approach (argument and computation)

For an arbitrary additive noise law P on a finite integer set, let H=H(P) and F=max H(X+Z) over letters X on the q-symbol alphabet independent of Z∼P. A Sidon difference argument with a typical noise set should imply a rate upper bound max(F/2,F−H)/ln q. Count collisions of C+noise. Distinct noise words allow at most one pair of distinct codewords per collision, and typical outputs can be restricted using a fixed reference measure for the output and concentration under each codeword. Numerical optimization (floating point, no certificate) gives about 0.547 for q=9 and 0.536 for q=13 versus the prior 0.55792 and 0.55206. Seek a uniform analytic improvement and a machine-checked proof. Check the literature for any use of this method before claiming novelty.
