# Permutation arrays one below a prime

Let $M(n,d)$ be the largest size of a permutation array of length $n$ and
minimum Hamming distance at least $d$. At $d=n-1$ two distinct rows may
agree in at most one position.

[`contraction_bounds`](Solution.lean) (stated as `Claim.contraction_bounds` in [Statement.lean](Statement.lean) and proved in [ContractionBounds.lean](ContractionBounds.lean)) gives eight strict improvements
on Bereg, Miah and Islam, [Table 1, pp. 14–15](https://arxiv.org/pdf/2612.06826v1#page=14).
Read the table at row $10t$ and column $j$ for $n=10t+j$. Both columns of
bounds below concern $M(n,n-1)$.

| Length | Table 1 | Here | Contracted rows | Additional rows |
| ---: | ---: | ---: | ---: | ---: |
| 232 | 1624 | 1642 | $7\cdot232$ | $18$ |
| 310 | 2170 | 2179 | $(7+6)\cdot155$ | $155+9$ |
| 346 | 2415 | 2772 | $8\cdot346$ | $4$ |
| 546 | 3822 | 4103 | $(8+6)\cdot273$ | $273+8$ |
| 556 | 3892 | 5576 | $(9+10)\cdot278$ | $278+16$ |
| 562 | 3934 | 4508 | $8\cdot562$ | $12$ |
| 586 | 4680 | 5576 | $(9+9)\cdot293$ | $293+9$ |
| 598 | 4784 | 5094 | $(8+8)\cdot299$ | $299+11$ |

Lean verifies the strict inequalities and [`HasArray`](Statement.lean)
for each entry, including the existence of a finite set of the stated
size and the Hamming distance condition. The transcription of Table 1
is a bibliographic comparison. These are lower bounds only.

## Controlling agreements after contraction

Write $q=n+1$ and work over the field of order $q$. Contraction of affine
permutations is classical. For example, Bereg, Miller, Mojica, Morales and
Sudborough [Section 2, Corollary 7](https://arxiv.org/pdf/1804.03768#page=8)
obtain arrays of length $q-1$ at distance $q-3$ for $q\equiv1\pmod 3$.
Here the target distance is $q-2$. We select lines by requiring every
replacement point to avoid every original line.

For each selected pair $(v,u)$ of nonzero elements, start with the line
$L_{v,u}(x)=u(1-x/v)$. It sends $0$ to $u$ and $v$ to $0$. Delete input
$0$ and replace the output at $v$ by $u$, obtaining a permutation of the
nonzero elements. If no selected point lies on any selected line, distinct
rows cannot agree at a replacement position. The original lines are
distinct and meet at most once.

[Contraction.lean](Contraction.lean) also permits extra permutations that
are pairwise disjoint at every input. An extra permutation missing every
original line can only agree with a contracted row at the replacement
position. A line through the origin avoiding every replacement point
can only agree at an ordinary position.

## Hyperbolas on the two square classes

For $n=310,546,556,586,598$, put $h=n/2$ and $\chi(x)=x^h$.
Each signed coefficient $(s,c)$ contributes all $h$ points
$(v,c^2/v)$ with $\chi(v)=s$. Consider a candidate point $(x,a^2/x)$
with $\chi(x)=t$. If it lies on the original line for $(v,c^2/v)$,
then $r=x/v$ satisfies $a^2=c^2r(1-r)$ and hence

$$
r c(c+2a)=(cr+a)^2,\qquad r c(c-2a)=(cr-a)^2.
$$

Thus either choice of sign giving $t\chi(c(c\pm2a))=-s$ rules out
the incidence. [SplitHyperbolas.lean](SplitHyperbolas.lean) proves this
test and adds two families of rows.

* Pair one admissible root for each input class to get the permutation
  $x\mapsto a_{\chi(x)}^2/x$. It preserves each class. The same test
  ensures it misses all original lines.
* Use all $h$ maps $x\mapsto mx$ with $\chi(m)=-1$. They exchange the
  classes. Each replacement point has slope $(c/v)^2$ from the origin,
  so these maps avoid all replacements.

For example, at length 556 the first nine entries of `roots557` use the
positive class and the remaining ten use the negative class. The two
lists in `extra557` supply sixteen paired roots. This gives
$19\cdot278+278+16=5576$ rows.

## Full curves

[ContractionCurves.lean](ContractionCurves.lean) uses every nonzero $v$
for each coefficient $c$. At length 562 the replacement points are
$(v,c/v)$. An incidence with $(x,a/x)$ requires $a=cr(1-r)$ for
$r=x/v$, making $c(c-4a)$ a square. The nonsquare test also allows
twelve extra reciprocal permutations $x\mapsto a/x$.

At length 346 take $(v,cv^2)$. Incidence with $(x,ax^2)$ requires
$a=cr(r-1)$ for $r=v/x$, making $c(c+4a)$ a square. The two spare
coefficients $a=87,282$ pass the avoidance test. For each of them and
each $s\in\{1,-1\}$ use $ax^2$ on $\chi(x)=s$ and $sax$ elsewhere.
Here $-1$ is a nonsquare and all the coefficients are squares. Squaring
is injective on each class and the two pieces have opposite output
classes. The quadratic piece avoids all original lines and the linear
piece cannot hit a replacement point. This gives four more rows.

## Eight classes at length 232

[OcticParabolas.lean](OcticParabolas.lean) uses $z=v^{29}$ over the field
of order 233. There are eight possible classes. The seven coefficients
$b_i(z)$ depend only on $z^4$ and give replacement points
$(v,b_i(z)v^2)$. The extra rows have the form $a_j(\epsilon x^{29})x^2$
with nine choices of $j$ and two signs $\epsilon$. Each row induces a
permutation $z\mapsto a_j(\epsilon z)^{29}z^2$ of the classes. Within a
class the square determines the input since $x^{29}=(x^2)^{14}x$.

Set $t=x/v$. After cancelling $v^2$, an agreement requires

$$
b_i(z) R(t) = a_j(\epsilon t^{29} z)t^2,
\qquad R(1)=1,\quad R(t)=1-t\ \text{for }t\ne 1.
$$

Changing $z$ to $-z$ leaves the base coefficients unchanged, so checking
the positive sign on all eight classes covers both signs. The kernel
filters the field for solutions and checks each list has length at most
one. Using $1-t$ throughout and the base coefficients on both sides
checks avoidance of the original lines separately.

## Finding and checking the coefficients

For the curves, use vertices for coefficients passing their own
avoidance test, including the input class when the curve is split.
Join vertices when both ordered avoidance tests pass. A clique gives
the contracted rows. For reciprocal additions only the tests against
the selected lines are needed. For the eight-class additions, search
for coefficient choices with distinct output classes and no repeated
agreement for a fixed base row and class of $v$.

The proof needs only the resulting coefficients. Kernel evaluation
checks the finite tests, independently of the search and of any
maximality question. Build the aggregate theorem with
`lake build TruthMines.Results.PermutationArrays.Solution`.
