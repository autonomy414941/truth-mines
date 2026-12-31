# Why auxiliary witnesses matter

A fixed family of diagonal tests on **four qubits at a time** can realize the same even/odd promise with exact gap $1/13$ if it can use arbitrary label-dependent proof states. The consistency checks are independent of both labels. This separates a common encoding hypothesis from ordinary existential completeness.

For $n\ge1$, put $V=\mathbb F_2^n$, $W=\mathbb F_2^{n\times n}$. A computational basis assignment is three bit tables $U(a),V'(b),C(M)$ for $a,b\in V$, $M\in W$. Sample $a,b,M$ uniformly and independently. Use the following rejection predicates with the indicated probabilities. All expressions in a predicate are over $\mathbb F_2$.

| Weight | Reject if |
|---|---|
| $4/13$ | $U(a)\ne a\cdot s$ |
| $4/13$ | $V'(b)\ne b\cdot t$ |
| $4/13$ | $C(M)+C(M+ab^\top)\ne U(a)V'(b)$ |
| $1/13$ | $C(M)+C(M+I)\ne 0$ |

Coincident table entries in a predicate use the same bit. Each predicate is a diagonal projection. The Hamiltonian is their normalized average. The first two kinds use only one label each. The last two can use fixed ports with no dependence on the labels.

## Exact minimum

For even pairs take the correct linear tables and $C(M)=s^\top M t$. All terms vanish. For odd pairs, using $C(M)=s^\top M t+M_{11}$ makes the fourth predicate pass while the third rejects with probability $1/4$. Thus energy $1/13$ is attainable.

Conversely let $e_i$ be the four unweighted rejection probabilities on an arbitrary assignment at an odd input. Set $f(M)=(-1)^{C(M)+s^\top M t}$. The probability $d$ that $f$ changes under a random shift $ab^\top$ is at most $e_1+e_2+e_3$ by the union bound. Its probability of changing under the shift $I$ is $1-e_4$.

For a nonzero matrix $B$, the character $\chi_B(M)=(-1)^{\operatorname{Tr}(B^\top M)}$ changes under $ab^\top$ with probability
\[
 \Pr[a^\top B b=1]=\tfrac12(1-2^{-\operatorname{rank}B})\ge\tfrac14.
\]
Indeed $Bb$ is uniform in the image, and a nonzero vector has a balanced scalar product with a uniform $a$. Expand $f$ in the orthonormal character basis with the uniform probability measure. For a fixed shift $D$ the change probability is
\[
  \tfrac14\mathbb E_M(f(M)-f(M+D))^2
           =\sum_B |\widehat f(B)|^2\mathbf1_{\chi_B(D)=-1}.
\]
The zero mode never contributes. Hence $1-e_4\le\sum_{B\ne0}|\widehat f(B)|^2\le4d$. The energy is at least $1/13$. Since the Hamiltonian is diagonal, the same bound holds on every physical state, including coherent superpositions.

## What the example costs

The proof has $2^{n^2}+2^{n+1}$ bits. It contains the two labels in full, via the linear tables. This is an exact finite separation of hypotheses and gives no efficient reduction. The high locality of the original source can also be retained instead of using tables. The source itself has a presentation with $c=1$ and $k\le n+1$ by taking the weighted identity, the $Z$ string on the left and the $X$ string on the right. Thus linear growth in marked support is sufficient when the encoding is held fixed.

[Exact checks](escape_checks.py) exhaust the proof tables at $n=1$, all matrix tables after removing the linear term at $n=2$, and every nonconstant Fourier mode up to $n=4$. For the second enumeration one may take both unary tables honest since correcting them can increase the third rejection probability by at most the sum of their previous rejection probabilities.
