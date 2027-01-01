# A numerical primitive obstruction to Lefschetz lowering

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) specify and prove
one theorem, `tensorGap`, for rational correspondence algebras in graded Poincaré
spaces. Its application to Grothendieck's standard conjectures is the following
mathematical implication.

Let $X$ be a smooth connected projective $n$-fold with a polarization $L$.
Use geometric $\ell$-adic cohomology with $\ell$ invertible, or Betti cohomology
over $\mathbb C$. Assume the cohomological degree projectors are rationally
algebraic, i.e. $C(X)$. Put $M=p_1^*L+p_2^*L$ on $X^2$ and write $N^i$ for rational cycles of codimension $i$
modulo numerical equivalence. Then

$$
\left[(-1)^n\deg(u^2)\ge 0\quad
 \text{for all }u\in\ker(M\colon N^n(X^2)\to N^{n+1}(X^2))\right]
 \quad\Longrightarrow\quad B(X).
$$

Only nonnegativity in the middle on this one square is needed. There is no
assumption of numerical hard Lefschetz or equality of numerical and homological
equivalence. Over $\overline{\mathbb F}_p$ the projector hypothesis follows by
descent to a finite field and [Katz–Messing, Theorem 2(1)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/PPN356556735_0023.pdf#page=83).
It is a genuine hypothesis in general, including over $\mathbb C$.

**Verification boundary.** Lean proves the entire operator dichotomy below,
including rational descent, the signed intersection identity, and
satisfiability checks. The specialization to varieties uses the usual
cycle-class formalism and hard Lefschetz on paper. It does not construct
a cohomology theory in Lean or prove nonnegativity or $B(X)$ for arbitrary $X$.

## The operator statement

Over an algebraically closed coefficient field $K$ of characteristic zero,
take a finite-dimensional nonzero space $V$ with an ambient Lefschetz triple

$$
[h,e]=2e,\qquad [h,f]=-2f,\qquad [e,f]=h .
$$

The rational algebra $R\subseteq\mathrm{End}_K(V)$ consists of even operators
and contains $e$ and the integral weight projectors of $h$. Degrees are
weights plus $n$. Write $\epsilon$ for degree parity and $D$ for adjoint
under a nondegenerate graded-symmetric pairing. Require $D(h)=-h$, $D(e)=e$,
closure of $R$ under $D$, and rational traces on $R$. The field need not be
ordered and $R$ need not have finite rational dimension.

Write $I(x,y)=\mathrm{Tr}(\epsilon xD(y))$. A numerical middle primitive is an
$x\in R$ commuting with $h$ such that $ex+xe$ pairs to zero against all of $R$.
It is liftable if some ambient $y$ satisfies $ey+ye=0$ and gives all the same
intersection numbers. Such a $y$ need not have weight zero or belong to $R$.

* If $f\in R$, every numerical middle primitive has a lift in $R$ of weight zero.
* Otherwise $f$ is outside even the $K$-span of $R$. There is a numerical middle
  primitive $x$ with $(-1)^n I(x,x)<0$ and **no ambient lift**.

## Why the sign is forced

1. Put $A=\mathrm{span}_K R$. Its trace radical $J$ equals its Jacobson
   radical. Consider the subalgebra $Z$ of weight-zero elements commuting
   with $e$ modulo $J$. If $\mathrm{Tr}(hZ)=0$, duality in opposite weights
   gives $b$ of weight $-2$ with $[e,b]-h\in J$. Projecting coefficients
   through a rational-linear retraction $K\to\mathbb Q$ and cutting by the
   weight projectors gives such a $b$ in $R$.
2. On every radical layer put $E=\mathrm{ad}(e)$ and $F=\mathrm{ad}(b)$.
   On weight two in $\ker E^{i+1}$, $E^2F^2$ acts by $((i+1)(i+2))^2$
   modulo $\ker E^i$. Inverting these rational numbers, then passing through
   the layers, solves $E^2 y=-2e$ in rational weight $-2$. Its unique
   ambient solution there is $f$. With a rational lowering, the same
   calculation inside the radical repairs numerical primitives.
3. Thus failure forces $\mathrm{Tr}(hZ)\ne0$. Represent this functional by
   trace pairing with $z_0\in Z$. It kills the internal trace radical of $Z$
   because $h$ commutes with $Z$. The representative is central modulo that
   radical, so nilpotence would make every product with $Z$ nilpotent and
   the functional zero. For every primary projector $p$ of $z_0$ the corresponding
   eigenvalue is $\mathrm{Tr}(hp)/\mathrm{rank}(p)$, a rational number.
   Consequently $q=\mathrm{Tr}(z_0^2)=\mathrm{Tr}(hz_0)>0$. Descent gives
   $z\in Z\cap R$ preserving every rational-valued rational trace test.
   In particular $D(z)\in Z\cap R$ and
   $\mathrm{Tr}(D(z)z)=\mathrm{Tr}(hD(z))=-q$.
4. The operator $s$ acting by $(-1)^{\lfloor j/2\rfloor}$ in degree $j$
   anticommutes with $e$ and satisfies $D(s)s=(-1)^n\epsilon$. Hence $x=sz$
   is a numerical primitive of signed square $-q$. The functional
   $v\mapsto\mathrm{Tr}(hsv)$ kills all liftable vectors since $h=[e,f]$
   and $s$ takes exact primitives to commuting operators. It takes value
   $q$ on $x$.
## Specialization to cycles

Use [Kleiman (1968), §§1.3–1.4 and Proposition 2.3](https://download.uni-mainz.de/mathematik/Algebraische%20Geometrie/Lehre/WS23.Padische.1966.kleiman.weil.pdf).
Extend coefficients to an algebraic closure and fix a Tate generator if needed.
Let $V=H^*(X)$, $h$ act by $j-n$ in degree $j$, and $e=L\cup-$. On a primitive
string starting in degree $k$, take $f(L^jv)=j(n-k-j+1)L^{j-1}v$, zero at
$j=0$. Algebraicity of this weighted lowering is equivalent to $B(X)$.

Take $R$ to be the image of all rational self-correspondences in all shifts.
The cup-product pairing gives the Poincaré form. Transposition of cycles
acts by its adjoint on even operators. Proposition 1.3.6(ii)(c) identifies
the intersection number with $\mathrm{Tr}(\epsilon xD(y))$ by cyclicity and
evenness. Inserting the algebraic parity operator gives rational ordinary
traces. Weight zero selects the middle degree. Multiplication by $M$ acts
by $x\mapsto ex+xe$ since $D(e)=e$. All complementary rational cycles
occur among the tests. Consequently invisibility is exactly numerical
vanishing on cycle classes, irrespective of any kernel of the cycle map.
The distinction agrees with the quotient by the degree pairing in
[Core](../../Core/AlgebraicGeometry/EtaleMotives/Deformation/NumericalPairing.lean).
The realization connecting those Chow groups to cohomology is external.

## How this differs from other tests

* [Grothendieck (1969), §4](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/StandardConjs.pdf)
  tests cohomologically primitive classes. The negative directions above
  have no such representatives. [Agugliaro, Conjecture 2.2](https://doi.org/10.4171/DM/1057)
  uses the numerical primitive kernel.
* Kleiman (1968), Theorem 3.11 assumes $B$ to construct Lefschetz adjoints.
  Theorem 3.16 includes $D$ alongside numerical positivity.
  [Kleiman (1994), Theorem 4-1 and §5](https://download.uni-mainz.de/mathematik/Algebraische%20Geometrie/Lehre/WS23.Padische1994.Kleiman.Standard.Conjectures.pdf)
  uses hard Lefschetz on algebraic cohomology classes of the square or
  works with cohomological primitivity. [Critical surjectivity on the
  Segre square, Theorem 1](https://hexagonmath.org/pdf/2612.04457v2)
  uses the map from codimension $n-1$ to $n+1$ on algebraic cohomology
  classes. Here the obstruction is a negative direction in the numerical
  middle kernel itself.
* [Milne (2020), §6](https://arxiv.org/pdf/2011.06563) gives $D(X^2)\Rightarrow B(X)$
  (Corollary 6.2) and $C$ with conservativity (Proposition 6.4). Proposition
  6.6 transfers the inverse of a Lefschetz map from numerical to homological
  motives through a nilpotent radical, under the existence of a Weil
  cohomology satisfying $D$ and hard Lefschetz. Remark 6.8 identifies
  invertibility of the numerical Lefschetz map as the remaining question
  in that route. Thus the lifting through the radical is not itself the
  novelty here: instead, nonnegativity on a single numerical middle kernel
  forces the lowering, without either $D$ or numerical hard Lefschetz.
* [Smirnov (1997), Invent. Math. 128, 201–206](https://doi.org/10.1007/s002220050140)
  is a close graded-associative-algebra approach to the implication from
  semisimplicity of the correspondence algebra. The publisher record
  was accessible, but its full article is subscription-only; the detailed
  hypothesis comparison remains unchecked. Unlike that reported route,
  this theorem does not require semisimplicity of the given algebra; it
  permits a nonzero trace radical, and gives a signed witness if rational
  lowering fails.
* [Models.lean](Models.lean) checks both alternatives on the square.
  Take a two-dimensional string in degrees $0,2$ with the antidiagonal
  form. Use all rational matrices, or those preserving the upper weight
  filtration. In the latter case the numerical quotient on the square
  consists of diagonal matrices. The two off-middle numerical spaces
  vanish, so critical numerical surjectivity is automatic. The signed
  square on $\mathrm{diag}(a,b)$ is $-2ab$. Exact primitives satisfy
  $a+b=0$, yet the identity has negative signed square and no lift.
  This tests the operator hypotheses only. It makes no assertion that
  this restricted algebra occurs as the full correspondence algebra of
  a variety.
