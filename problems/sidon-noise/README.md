# Integer B₂ codes over larger alphabets

Status: open

For C⊆{0,...,q−1}ⁿ with unique unordered sums under coordinatewise ordinary addition, upper bound the asymptotic base-q rate. Aim at new unrestricted upper bounds for larger alphabets. Compare [Della Fiore, Table I](https://arxiv.org/pdf/2603.27639#page=6) (q=9,...,13), Wang, and Lindström.

## Approach (argument and computation)

For an arbitrary additive noise law P on a finite integer set, let H=H(P) and F=max H(X+Z) over letters X on the q-symbol alphabet independent of Z∼P. A Sidon difference argument with a typical noise set should imply a rate upper bound max(F/2,F−H)/ln q. Count collisions of C+noise. Distinct noise words allow at most one pair of distinct codewords per collision, and typical outputs can be restricted using a fixed reference measure for the output and concentration under each codeword. Numerical optimization (floating point, no certificate) gives about 0.547 for q=9 and 0.536 for q=13 versus the prior 0.55792 and 0.55206. Seek a uniform analytic improvement and a machine-checked proof. Check the literature for any use of this method before claiming novelty.

## New route (argument, partially Lean checked)

For fixed noise word z and uniform X on C, the total over X of probability mass assigned to X+z by all distinct competing codewords is at most one by uniqueness of signed differences. This avoids typical sets. Jensen gives H(X+Z) ≥ min(2 ln |C|, ln |C| + H(Z)) − ln 2 − √Var(ln p(Z)). For i.i.d. noise the variance is linear in length. An output weight with total U and expected log ≥0 under each input shift bounds entropy by n ln U. These inequalities are checked in Lean. Spreading each noise symbol uniformly over a block of k consecutive integers raises noise entropy by ln k and gives output budget q−1+Kk via a reflection-symmetric boundary weight (Lean). Certified finite lists of probabilities and log bounds will determine constants D≤exp(H(P)) and K.

Strategy (argument). Combine two experiments in different proportions of the coordinates. This interpolates the log budgets and entropy linearly. For t=√q+0.45, choose the proportions so the harmonic mean of the two dilated D values is t. If both pairs (D,K) satisfy KD ≤ (.9D+c)D − .9(D−b)² with a common b, the weighted K is at most .9t+c. Aim at a uniform bound about (ln(q+.9√q−.4))/2 in nats for q≥9, improving both the five published table values and the large-alphabet leading correction. Computation suggests a chain of finite profiles plus all dilations of the last one works.
