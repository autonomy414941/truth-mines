# Working notes on the three-variable modular question

Nothing in this file is checked by Lean or by a second reader. Each item says whether it is proved
here, computed, or only a heuristic.

Throughout, $p$ is a prime and $a=(a_1,a_2,a_3)$ is admissible: no non-empty subset of the
coefficients sums to $0$ modulo $p$. A set $S$ of non-zero residues is *solution-free* when
$0\notin a_1S+a_2S+a_3S$. Let $\chi(p,a)$ be the least number of solution-free sets that cover the
non-zero residues.

## What small primes do and do not show

- Computed ([chi.py](chi.py)): the largest $\chi$ is 4, 6, 5, 6, 6, 6, 6, 7, 7 for
  $p=5,7,11,13,17,19,23,29,31$, and ten triples at $p=37$ need 7.
- Computed ([band.py](band.py), [slsmod.c](slsmod.c)): for random triples the fewest colours a SAT
  solver or a local search reaches is 7 at $p=41$, 8 at $p=61$, 9 at $p=101$, 9 to 10 at $p=151$,
  12 at $p=211$. These are upper bounds found by search, not values of $\chi$.
- These numbers say little about large $p$. Solutions with two equal variables give pair constraints
  $x\not\sim t x$ for the three multipliers $t=-(a_1+a_2)/a_3$, $-(a_1+a_3)/a_2$, $-(a_2+a_3)/a_1$,
  a graph of degree 6 on $p-1$ vertices. For $p=7$ it is complete, which is the only reason for
  $\chi=6$ there. For $p=13$ and $(1,2,4)$ a minimal uncolourable core has 11 of the 12 residues.
- The bound below shows that $(p-1)/\alpha$, with $\alpha$ the largest solution-free set, stays below
  27 or so, while at $p\le 100$ it is forced to be small only because $p$ is small. So data at these
  sizes cannot separate a bounded $\chi$ from one that grows like $\log p$.

## Bounds that hold for every admissible triple

- Proved here (short). Write $\{t\}$ for the fractional part. If $I_1+I_2+I_3$ contains no integer
  for three sets $I_j\subset(0,1)$, then for every unit $m$ the set
  $\{x:\{ma_jx/p\}\in I_j\text{ for }j=1,2,3\}$ is solution-free, because
  $m(a_1x+a_2y+a_3z)\equiv0$ would make $\{ma_1x/p\}+\{ma_2y/p\}+\{ma_3z/p\}$ an integer.
- Heuristic, and stated in the merged outside reductions in another form: with thirds of the circle
  these sets have density about $1/27$, so the fractional chromatic number is bounded. The
  hypergraph is invariant under multiplication by units, so dilates of one large solution-free set
  cover everything with $O(\log p)$ of them. Hence $\chi=O(\log p)$; the question is whether it is
  $O(1)$.
- Proved here. Scale $a$ so that $a_1+a_2+a_3\equiv1$. Cut the circle into $M$ arcs and colour $x$
  by the arcs of $a_1x/p$, $a_2x/p$, $a_3x/p$. A class with arc indices $(i,j,k)$ is solution-free
  unless $i+j+k\equiv -1$ or $-2 \pmod M$, and every $x$ whose least absolute residue is at least
  $3p/M$ lies in a solution-free class. What one chart leaves is the interval $|x|<3p/M$. A second
  chart (multiply by about $M/6$) leaves $|x|<18p/M^2$, and so on: $M^3$ colours per chart and
  about $\log p/\log(M/6)$ charts. Reusing colours across charts fails as written, because a
  solution can take its three members from three different scales, and dividing by a power of
  $M/6$ modulo $p$ does not keep the arc of $a_jz/p$.

## A view that may help

- A unit multiple $\lambda a$ with small integer lifts $n$ contains the integer equation
  $n\cdot v=0$ on the window $|v_i|<p/2$: every integer solution is a solution modulo $p$. The
  lifts form the lattice $\mathbb Za+p\mathbb Z^3$ of covolume $p^2$, so a generic triple contains
  about $B^3/p^2$ integer equations with coefficients up to $B$, each of which alone needs at most
  12 colours on the positive integers. A valid colouring avoids all of them at once.
- Heuristic. For the family $Nx+Ny\equiv(N+1)z$ with $p\equiv1\pmod{N-1}$, write
  $x=j(q-1)+\xi$ with $q=(p-1)/(N-1)$. Solutions with small $\xi$ are exactly
  $j_1+j_2\equiv2j_3\pmod{N-1}$ together with $N(\xi_1+\xi_2)-(N+1)\xi_3=N(j_3+Ni)$, where
  $j_1+j_2=2j_3+i(N-1)$: three-term progressions in the first digit, coupled to the second digit by
  a carry. A colouring by arcs handles everything away from the $N-1$ points near $jp/(N-1)$.
- Heuristic. For measurable colourings of the positive reals by bands $[\rho^k,\rho^{k+1})$ with
  $k$ taken modulo $m$, the equation $Nx+Ny=(N+1)z$ needs $m$ of order $N$: with $y$ much smaller
  than $x$ the third member is $x(1-\tfrac1{N+1})(1+y/x)$, which creeps through a forbidden window
  in steps smaller than the window. The integers escape this with valuations. Whether colourings of
  the residues can imitate valuations across the wrap-around is the heart of the question.

## Reformulations found on 2026-12-01

- Proved in [LOG-BOUND.md](LOG-BOUND.md): colourings whose classes avoid the condition against all
  points of $\Omega$, not only against multiples of one triple, need $\log_2(p-2)$ colours. A bounded
  colouring has to use the fact that the three members of a solution are multiples of the same triple.
- Proved by a one-line substitution. For $Nx+Ny\equiv(N+1)z$ put $\varphi(t)=\chi((N+1)t)$ and
  $\lambda=N/(N+1)$. A colouring $\chi$ is valid exactly when no Schur triple $x+y=w$ has
  $\varphi(x)=\varphi(y)=\varphi(\lambda w)$. For $\lambda=1$ this is Schur's problem, which has no
  bounded colouring; the question is how $\lambda\ne1$ helps.
- A failed attempt, recorded so that it is not repeated. Take residues $g\delta$ for small integers
  $g$ and colour $g$ by $\varphi(\lambda^{\lfloor\log_2 g\rfloor}g\delta)$. Two gaps in one dyadic block
  and their sum would then give a forbidden triple, but the colouring by the parity of
  $\lfloor\log_2 g\rfloor$ avoids all of these with two colours. Arguments that use only that the
  equation is homogeneous cannot give a lower bound, because the integers have bounded colourings.
  A lower bound has to use the wrap-around modulo $p$.

## A framework for the generic case (2026-12-01, later)

Write the equation as $x+by+cz\equiv0$ with $b=a_2/a_1$, $c=a_3/a_1$.

**Consequence for number rings (proved).** Suppose every admissible triple modulo every prime has an
$r$-colouring. Let $O$ be an order in a number field and $\beta,\gamma\in O$ with
$\beta,\gamma,1+\beta,1+\gamma,\beta+\gamma,1+\beta+\gamma$ all non-zero. Then $O\setminus\{0\}$
has an $r$-colouring without a monochromatic solution of $x+\beta y+\gamma z=0$. *Proof.* Infinitely
many prime ideals $\mathfrak p$ have $O/\mathfrak p\cong\mathbb F_p$, and all but finitely many of
them contain none of the six elements. For such $\mathfrak p$ colour $x\notin\mathfrak p$ by the
colour of its residue. A solution with $x,y,z\notin\mathfrak p$ reduces to a solution modulo
$\mathfrak p$, so it is not monochromatic. A finite set of non-zero elements avoids all but finitely
many $\mathfrak p$, and compactness gives one colouring of $O\setminus\{0\}$. $\blacksquare$
So the modular question for three variables implies a bound, uniform over all number rings, for the
number of colours of three-variable equations. Two families were tried against this and both have
boundedly many colours over the ring (heuristic, not written out): roots of unity as coefficients, by
magnitude and argument under a suitable complex embedding; and
$x+(\varepsilon^n-1)y+(\varepsilon^{-n}-1)z=0$ over $\mathbb Z[\varepsilon]$,
$\varepsilon=(1+\sqrt5)/2$, by valuation and two digits at a prime that divides $\varepsilon^n-1$
exactly once.

**Two kinds of colouring (heuristic).** A colouring of $\mathbb F_p=O/\mathfrak p$ is a colouring of
$O$ that is periodic under $\mathfrak p$. Valuations of $O$ are not periodic; functions of
boundedly many characters of $O/\mathfrak p$ are. This is the split of Fox and Radoičić between
colourings of $\mathbb R$ that use the axiom of choice and measurable ones. For bounded integer
coefficients the periodic world still sees digits, through characters with frequency $q^{-k}$, which
is what the outside reduction uses. For generic $b,c$ the three members of a solution are read
through three unrelated coordinate systems.

**Limit object (heuristic).** For generic $b,c$ the characters $t\,b^ic^j$ of $\mathbb F_p$ become
independent, and a residue $x$ becomes a point $\omega\in\Omega=K^{\mathbb Z^2}$ with $K$ the circle
or a solenoid. A solution becomes $\omega+\sigma_1\omega'+\sigma_2\omega''=0$ with the two shifts
$\sigma_1,\sigma_2$. Whether the number of colours is bounded for generic triples should be the same
question as whether $\Omega$ has a finite measurable partition with almost no monochromatic
solution. With the axiom of choice nine classes suffice over the ring $\mathbb Z[u^{\pm1},v^{\pm1}]$
(leading monomial modulo 3), which says nothing about measurable partitions.

**No finite cover by boxes (proved).** Let $K$ be a compact metrizable abelian group with Haar measure
$\mu$ and no atoms. There are no measurable $A_i,B_i,C_i\subset K$, $i\le r$, with
$\iint 1_{A_i}(u)1_{B_i}(v)1_{C_i}(-u-v)\,du\,dv=0$ for every $i$ and
$\bigcup_iA_i\times B_i\times C_i$ of full measure in $K^3$. *Proof.* $h_i=1_{A_i}*1_{B_i}$ is
continuous and vanishes almost everywhere on $-C_i$, so $C_i$ is almost disjoint from the open set
$-U_i$, $U_i=\{h_i>0\}$. If $u$ and $v$ are density points of $A_i$ and $B_i$, then $u+v\in U_i$.
For almost every $(u,v)$ this holds for every $i$ with $u\in A_i$, $v\in B_i$; the intersection $W$
of the finitely many sets $-U_i$ is an open neighbourhood of $-(u+v)$ that is almost disjoint from
the union of those $C_i$. But for almost every $(u,v)$ that union has full measure.
$\blacksquare$ This is the measurable form of the bound $\log_2(p-2)$ in
[LOG-BOUND.md](LOG-BOUND.md). It does not settle the limit question, because a class in $\Omega$
reads the three roles through overlapping coordinates and is not a box.

**What a proof of unboundedness would need (plan, not done).** A lower bound, depending only on the
number of classes, for the measure of monochromatic solutions of a measurable partition of
$K^W$, $W\subset\mathbb Z^2$ finite, under the constraints
$X_t+Y_{t+e_1}+Z_{t+e_2}=0$ at the corners of $W$; and an arithmetic regularity lemma to carry it to
$\mathbb F_p$ for generic triples. The truncated scale colouring shows that such a bound can be at
best exponentially small in the number of classes.

## One generic coefficient (2026-12-01, evening)

[SHIFT-MODEL.md](SHIFT-MODEL.md) treats the family $x+y\equiv cz$. What it adds to the framework
above:

- Proved there: bounded colourings for every $p$ and $c$ would give a finite cover, by sets with
  almost no solution of $x+y=\sigma z$, of a connected compact group with an automorphism $\sigma$.
  This makes one direction of the "limit object" paragraph precise for this family.
- Proved and checked by programs: when the circle is replaced by $\mathbb F_Q$, the model has a
  colouring with $Q+4$ colours for every window length, and $x+y=uz$ in $\mathbb F_{Q^n}$ needs at
  most $Q+4$ colours. The first exact values ($3,4,5$ for $Q=3$) had looked like unbounded growth.
  A trend read from the first few sizes of a model was wrong here; the explicit colouring settled it.
- Open: whether $\mathbb T^{\mathbb Z}$ has such a finite cover. A cover of $\mathbb T^{\mathbb Z}$
  lifts to every group of the reduction, so a disproof has to rule out every such group.

**Structured against generic coefficients (computed, upper bounds only).**
[structured_vs_generic.sh](structured_vs_generic.sh) records the fewest colours for which the local
search of [slsmod.c](slsmod.c) finds a colouring of $x+by+cz\equiv0$ within 20 seconds. Here $\omega$
and $i$ are roots of unity of order 3 and 4 modulo $p$.

| $p$ | $(1,1,\omega)$ | $(1,i,1)$ | $(1,2,3)$ | $(1,\omega,i)$ | random | random |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 61 | 5 | 5 | 6 | 7 | 7 | 8 |
| 109 | 6 | 5 | 6 | 6 | 10 | 9 |
| 157 | 6 | 5 | 6 | 8 | 11 | 11 |
| 313 | 6 | 5 | 6 | 10 | 16 | 14 |
| 421 | 7 | 5 | 6 | 10 | 13 | 16 |
| 601 | 7 | 5 | 6 | 12 | 18 | |

The second random triple at $p=601$ was not admissible. These numbers bound $\chi$ from above and
measure the search as much as the equation: the search is weak, and the true values for random
triples may be far smaller. They are consistent with the picture that triples with coefficients in
a small number ring need few colours and that the difficulty sits in generic triples.

## Open steps

1. Decide whether $Nx+Ny\equiv(N+1)z$ needs a number of colours that grows with $N$ when $p$ is
   large. The outside reduction gives $O(N^2)$ colours.
2. Either prove a lower bound that grows with $p$ for a family of triples, or find a way to reuse
   colours across scales.
3. Decide whether $\mathbb T^{\mathbb Z}$ is a finite union of sets with almost no solution of
   $x+y=\sigma z$ ([SHIFT-MODEL.md](SHIFT-MODEL.md), section 4).
