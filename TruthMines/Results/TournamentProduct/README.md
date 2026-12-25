# Coloring products of tournaments

Let $t(n)$ be the minimum chromatic number of the directed categorical
product of two tournaments of order $n$. An edge in the underlying
undirected graph joins two cells if there is an arc in the same
direction in both coordinates.

[Tardif, *Chromatic numbers of products of tournaments*, DIMACS 63
(2004), pp. 171–175](https://narchives.dimacs.rutgers.edu/archive/Volumes/Vol63.html)
proved that $t(n)/n$ tends to a limit in $[1/2,2/3]$.
[Zhu, Question 6.6](https://arxiv.org/abs/2502.16078) asks for that
limit. We improve its upper bound to

$$2-\sqrt 2 = 0.585786\ldots.$$

The exact limit remains open. The Lean theorem
`TruthMines.Results.TournamentProduct.tournament_bound` in `Statement.lean` / `Solution.lean`
constructs, for every $\varepsilon>0$ and all sufficiently large $n$,
two tournaments on $\mathrm{Fin}\,n$ with a product coloring using at
most $(2-\sqrt2+\varepsilon)n$ colors. This statement needs no
assumption about the existence of the limit.

## Switching and lifting

Order each tournament by position, reversing an arc exactly when
the bits at its endpoints differ. Let $s,t$ be the two bit sequences
and suppose $t(y+N)$ is the opposite of $t(y)$ for every $y$.
For any $n\le N$, lift cell $(x,y)$ to $(x,y')$ with
$y'\in\{y,y+N\}$ chosen so that $s(x)=t(y')$.

For adjacent cells, order them by increasing first coordinate. If
their original second coordinates increase, both lifts use the same
shift. Otherwise they use opposite shifts. Adding $2N$ to the second
lift's vertical coordinate when needed therefore gives an increasing
pair with each coordinate difference strictly between 0 and $N$.
This is the reduction in `Lift.lean`.

## The coloring

The two scales of runs and the different costs of matching the two
bits are inspired by the common-subsequence span bound of
[Bukh, Guruswami and Håstad, §3.2.1](https://arxiv.org/abs/1507.01719).
The score below gives a periodic coloring directly.

Take positive $p$ and nonnegative $q$ with
$p^2=2pq+q^2+1$ and $R=3p+q$ odd. Put $L=p(p+4)$.
The first sequence repeats $1^p0^q$. The second repeats $1^L0^L$.
Take $N=LR(2j+1)$, so translating by $N$ flips the second bit.

For $u=x\bmod(p+q)$ and $v=y\bmod L$, use the score $F=A+B$ with

$$
A(x)=px+\begin{cases}
qu&u<p,\\
(2p+q)(u-p)&u\ge p,
\end{cases}
$$

$$
B(y)=p(y+z(y))+L\lfloor y/L\rfloor,\qquad
z(y)=\begin{cases}
v&t(y)=1,\\
L-v&t(y)=0.
\end{cases}
$$

* Between positions carrying a one, $A$ gains at least $p+q$.
  Between positions carrying a zero, it gains at least $R$ by the
  Pell equation.
* Within one long run, $B$ gains at least $2p$ per step on ones
  and is constant on zeros. Across a run boundary it gains at least
  $L$, enough to absorb the entire possible drop of $p^2$ in the
  extra term of $A$ and still gain $R$.

Thus every increasing pair of matching positions gains at least $R$.
One vertical period adds exactly $RC$, where
$C=2(p+1)L(2j+1)$. For steps shorter than $N$ in both coordinates,
the gain is at most $RC-R$. Indeed it is at most
$2pN+p^2+pL+N$, and $N\ge p^2+pL+R$.
Hence $\lfloor F/R\rfloor\bmod C$ separates adjacent cells and is
unchanged by the choice of lift modulo $2N$.

Start at $(p,q)=(1,0)$ and iterate $(5p+2q,2p+q)$.
These pairs satisfy the required conditions and $q/p\to\sqrt2-1$.
For example, $(29,12)$ gives 57,420 colors at order 94,743.
For fixed $p,q$, every order can be rounded up to one of the
construction orders at additive cost at most $3LR$.
Finally $C/N=2(p+1)/(3p+q)\to2-\sqrt2$.
