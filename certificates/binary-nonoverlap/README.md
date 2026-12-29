# Exact binary non-overlapping code sizes at lengths 36 through 51

Let $S(n)$ be the largest size of a set of binary words of length $n$ such
that no nonempty proper prefix of a word is a suffix of a word in the set,
including itself. A single split certificate proves the following table.

| $n$ | $S(n)$ | Extra left indices | $n$ | $S(n)$ | Extra left indices |
|---:|---:|:---|---:|---:|:---|
| 36 | 390756098 | 7 | 44 | 80311284475 | 6 |
| 37 | 757394656 | 7 | 45 | 156437698320 | 6 |
| 38 | 1470237509 | 6 | 46 | 304858476436 | 6, 8 |
| 39 | 2863863696 | 6 | 47 | 595368440308 | 6, 8 |
| 40 | 5578496817 | 6 | 48 | 1162715184506 | 6, 8 |
| 41 | 10866308613 | 6 | 49 | 2275600946906 | 6, 7 |
| 42 | 21166394233 | 6 | 50 | 4454751140788 | 6, 7 |
| 43 | 41229847303 | 6 | 51 | 8739089177552 | 5 |

[Stanovnik, Moškon and Mraz](https://arxiv.org/abs/2307.12593) give an
exact integer formulation (Proposition 10) and values through 29. The
[MathLab archive](https://doi.org/10.5281/zenodo.24841553) and the
[length 34 release](https://github.com/Govindest/nonoverlap-30/releases/tag/v1.3.0)
extend the table through 34. The
[Leaps in Bounds research note](https://github.com/daniel-munro/leaps-in-bounds/blob/d169b4c651c6088ded4c33d45c1d2b1f414bfd3e/notes/binary-nonoverlapping-code.md)
reports an exhaustive search at 35 with about 14 billion nodes and
constructs good codes beyond 35. The advance here is **optimality** for
the next sixteen lengths. [Blackburn](https://arxiv.org/abs/2611.21913v3)
determines the leading asymptotic constant, leaving room for different
optimal constructions at finite lengths.

## Attainment and the search space

For $2\le i\le n$ put $u_i=\sum_{j=1}^{i-1}\ell_j r_{i-j}$. A profile has
$\ell_1=r_1=1$ and splits each $u_i$ for $i<n$ as $\ell_i+r_i$. The maximum
of $u_n$ is exactly $S(n)$ by the two directions proved in
[Basic.lean](../../TruthMines/Results/NonOverlappingCodes/Basic.lean).
For each row the left counts are one on $1,2,3,4$ and the extra indices,
zero elsewhere. The verifier computes every right count, checks
nonnegativity and checks the final convolution against the displayed target.

## A split proof for the upper bounds

Write $A,B$ for polynomials of assigned left and right counts. Put
$P=AB+2X-A-B$. The remaining counts $U,V$, including all of $u_n$
in degree $n$ on one side, satisfy through degree $n$

$$
T=U+V=P+BU+AV+UV.
$$

Exchanging sides if necessary, take $A=X+X^2$, $B=X$, $P=X^3$ at the root.
We maintain nonnegativity of $P$. At **any** degree $j<n$ with $P_j>0$
let $x=\lfloor(P_j+1)/2\rfloor$ and $y=P_j+1-x$.
Every completion has $U_j\ge x$ or $V_j\ge y$. The first child adds
$xX^j$ to $A$ and the second adds $yX^j$ to $B$. Substituting in the
formula for $P$ gives exactly the two identities of `Tree.split`.

### Fractional weights

Let $k$ be the first degree of $P$. For $a+b=256$, start with $W_0=1$
and define through degree $n-k$

$$
W_i=\max\left((BW)_i+\left\lceil a(PW^2)_i/256\right\rceil,
               (AW)_i+\left\lceil b(PW^2)_i/256\right\rceil\right)
\quad(i>0).
$$

The endpoints give the two one-sided tests in the Leaps in Bounds note.
Interior choices distribute the cost of the same mixed product between
the two sides. Multiplying the residual equation by $W$ and using the
two inequalities gives

$$
256 T\ \le\ 256 PW+256 UVW-a(PW)UW-b(PW)VW.
$$

Since $U,V$ start in degree at least $k>0$, induction gives $T\le PW$.
This is the first terminal test, `Tree.leaf`.

### Keeping the quadratic terms

Set $N=PW-T$. The previous inequality gives
$256N\ge W(aU(U+N)+bV(V+N))$. To keep some of this saving at degree
$n$, put $h=\lfloor n/2\rfloor$ and assume $k\le h$. Compute $Z_0=1$
and $Z_i=\min((AZ)_i,(BZ)_i)$ for $1\le i\le h-k$. Then $PZ\le T$
through $h$. Use weights $d_i=2^{h-i}$ on $[k,h]$, write
$m(F)=\sum_{i=k}^h d_i F_i$, and take $L=m(PZ)$, $H=m(PW)$.
With

$$
\rho=2^{2(h-k)},\qquad
\gamma=\min_{n-2h\le s\le n-2k} W_s 2^{n-2k-s},
$$

we have $\gamma d_i d_j\le\rho W_{n-i-j}$ on the entire square, by
setting $s=n-i-j$. This converts the quadratic terms to products of
masses. Using $L\le m(U)+m(V)$ and $H=m(U)+m(V)+m(N)$, the scalar
inequality `saving_le` yields the second test, `Tree.sharpen`. It suffices
for target $M$ that

$$
\rho\,256^2\big((PW)_n-M\big)\le
\gamma L\big(abH+(H-L)\min(a,b)^2\big).
$$

## Verification boundary and encoding

[BinaryReduction.lean](../../TruthMines/Results/NonOverlappingCodes/BinaryReduction.lean)
and its imports prove the implication from a witness and a tree to
`maxNonOverlappingCard 2 n = M` in `FractionalBound.binary_exact`.
This includes the split rule, both terminal tests and induction over
trees. The numerical witnesses and the traversal of `tree.gz` are
checked independently by `verify.cpp` outside the Lean kernel.

The uncompressed stream is preorder with little-endian 16-bit integers.
An invocation covers $[36,t]$, initially $t=51$.

* A code $32768+j$ splits at $3\le j\le25$. Both children cover $[36,t]$
  in left, right order. The verifier recomputes $P$ from scratch at each
  node, in every degree up to the degree bound of the product.
* A smaller code $257(s-36)+a$, $0\le a\le256$, proves $[s,t]$ at the
  current node with the indicated weights. If $s>36$ the next subtree
  covers $[36,s-1]$ at the same node. The bounds depend only on the
  coefficients computed for the corresponding length.

The checker requires the whole tree and end of input. There are
21,027,662 instructions, including 35 cases where a terminal test covers
only part of the interval. The verifier checks 26,683,654 instances of
the quadratic test. A premature root leaf and a split with absent
children are the two invalid controls.

All stored coefficients and masses are capped at $2^{60}$. Each convolution
has at most 52 products, accumulated in 128 bits. The largest shift is
45 bits in the minorant computation. The scaled excess takes at most
$44+16+60$ bits in the exponent bound, and the two multiplications forming
the correction are checked for overflow. Exceeding any range guard rejects
the proof.
