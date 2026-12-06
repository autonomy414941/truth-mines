# Sharp adjoint separation on Grassmann bundles over curves

Let $E$ be a vector bundle of rank $r\ge2$ on a smooth connected complex projective curve
$C$. Let $X=\operatorname{Gr}_s(E)$ parametrize rank-$s$ quotients,
where $1\le s<r$. Fix a length $\ell\ge1$. How many arbitrary ample line
bundles must one add to $K_X$ to separate every subscheme of length $\ell$?

**Theorem.** The least uniform threshold, over all such $C,E$ with the
given ranks, is
$$
N(r,s,\ell)=r+\ell-1+\mathbf 1_{\gcd(r,s)=1}.
$$
For all $k\ge N(r,s,\ell)$ and all ample $L_1,\ldots,L_k$ on $X$,
the restriction of global sections of $K_X+\sum_i L_i$ to any
length-$\ell$ subscheme is surjective. At $k=N-1$ the assertion can
fail even when all the $L_i$ coincide.

For very ampleness take $\ell=2$. This gives the mixed Fujita bound
on every such bundle since $\dim X=1+s(r-s)\ge r$.
For example, every $\operatorname{Gr}_2(E)$ of rank $r=4$ over a curve
has dimension five. Five ample summands suffice and four can fail.
For $\operatorname{Gr}_2(E)$ with $r=5$, seven suffice and six can fail.
Higher $\ell$ gives $(\ell-1)$-very ampleness, defined using schemes of
length $\ell$. At the borderline $k=r+\ell-1$ for $\ell\ge2$, every
failure occurs on a section of the Grassmann bundle. In particular
a nonstable $E$ already achieves separation at this smaller count.
For a threefold $X=\mathbb P(E)$ this gives a precise test at four
summands. A fifth is needed for the uniform very-ampleness statement
on this fixed $X$ exactly when $E$ is stable of degree $3v+1$ and
admits a line quotient of degree $v+1$.

## Reusable core & next barrier

A failure of separation on a projective bundle over a curve gives a
quotient bundle $U$ of rank $t$ and a slope bound
$m\mu_{\min}(U)+\deg B\le\ell/t$. The factor $1/t$ comes from a single
elementary modification of colength at most $\ell$, including for schemes
with vertical tangent directions. The Plücker embedding lets us apply
this estimate with the denominator of a slope controlled by $r$, even
though the ambient bundle has rank $\binom rs$.

The next barrier is a base of dimension two. A modification at a point
of a surface can have positive colength and leave the first Chern class
unchanged. The degree comparison in the curve proof then loses the
length of the test scheme. The general threefold question for $K_X+5L$
remains open.

## Separation on a projective bundle

Write $\mathbb P(V)$ for one-dimensional quotients of a vector bundle
$V$ on $C$, $H$ for its tautological line and $p$ for the projection.
For a line bundle $B$ on $C$ and $m\ge\max(1,\ell-1)$, consider
$$
A=H^{\otimes m}\otimes p^*(\omega_C\otimes B).
$$

**Colength lemma.** If $A$ fails to separate some length-$\ell$ scheme
$Z\subset\mathbb P(V)$, then a nonzero quotient bundle $V\twoheadrightarrow U$
satisfies
$$
m\mu_{\min}(U)+\deg B\ \le\ \ell/\operatorname{rk}U. \tag{1}
$$
Here $\mu_{\min}$ denotes the slope of the last Harder–Narasimhan quotient.

**Proof.** Put $S=\operatorname{Sym}^m V$. Evaluation gives a surjection
$S\to p_*(H^m|_Z)$. Indeed, after taking the fibre over a point of $C$,
the target is the space of sections on the scheme-theoretic fibre of $Z$
because $Z\to C$ is finite. Each nonempty fibre has length
$1\le j\le\ell$, as its coordinate algebra is a quotient of that of $Z$.
On any such scheme in projective space choose a linear form nonvanishing
on its support. After trivializing by that form, polynomials of degree
at most $j-1$ span the coordinate algebra. To see
this, filter the affine algebra by polynomials of degree at most $i$.
The filtration starts with the constants. Equality of two consecutive
spaces implies stability under every coordinate and hence equality to
the entire algebra. Thus degree $j-1$ suffices. Homogenization with the
chosen linear form gives sections in every degree at least $j-1$. Apply Nakayama's
lemma at each point of the base.

Let $K$ be the kernel. It is locally free on the smooth curve. Since
$p_*H^m=S$, global sections of $A$ are those of $S\otimes\omega_C\otimes B$.
By the projection formula, a failure of evaluation on global sections gives
$H^1(C,K\otimes\omega_C\otimes B)\ne0$. By Serre duality there is a
nonzero morphism $K\to B^{-1}$. Since $S/K$ is torsion, $K$ and $S$ coincide at the
generic point. There the morphism defines a nonzero symmetric $m$-linear
form $q$ on $V$ valued in $B^{-1}$. Let $U$ be the quotient of $V$
by the saturated subbundle whose generic fibre is the radical of $q$ in
one slot. Symmetry makes $q$ descend in every slot to $U$.

Set $V'=\ker(V\to p_*(H|_Z))$ and let $U'$ be its image in $U$. It has
the same generic fibre as $U$. The quotient $U/U'$ is a quotient of $V/V'$, which embeds in a sheaf of
length $\ell$. Hence $\deg U'\ge\deg U-\ell$. Multiplication takes
$V'\otimes\operatorname{Sym}^{m-1}V$ into $K$ because its first factor
vanishes on $Z$. Composing with $K\to B^{-1}$ therefore gives a regular
pairing. It descends to $U'\otimes\operatorname{Sym}^{m-1}U$ because
the maps to these factors are surjective and the generic form annihilates
their kernels. The target is torsion-free. The resulting map
$$
U'\longrightarrow(\operatorname{Sym}^{m-1}U)^\vee\otimes B^{-1}
$$
is generically injective by the definition of the radical, hence injective.
Write $t=\operatorname{rk}U$. The maximal slope of the target is
$-(m-1)\mu_{\min}(U)-\deg B$ by the characteristic-zero tensor and
symmetric power slope rules. These follow from semistability of tensor
products on a complex curve and the induced Harder–Narasimhan filtration.
[Lazarsfeld, Corollary 6.4.14](https://www.math.stonybrook.edu/~roblaz/Reprints/Laz.PAG.Chapt6.pdf#page=57)

Consequently
$$
t\mu_{\min}(U)-\ell\le\deg U-\ell\le\deg U'
\le t\bigl(-(m-1)\mu_{\min}(U)-\deg B\bigr).
$$
This proves (1). The argument applies to schemes with arbitrary finite
local algebra. At length two, Dao's rank-drop argument gives
$1+1/t$ on the right under an additional slope hypothesis. Keeping the
colength of $U'$ gives $2/t$, and the same argument works at all lengths.
See [Dao, Proposition 1.8, Lemmas 2.2–2.3 and equation (2.3)](https://arxiv.org/html/2611.09532v2).

## Plücker slopes and mixed summands

Let $Q$ be the universal quotient, $H=\det Q$, $V=\bigwedge^s E$ and
$\pi:X\to C$. The relative Plücker embedding $X\hookrightarrow\mathbb P(V)$
pulls the tautological line back to $H$. The Picard group is generated
by $H$ and pullbacks from $C$. Indeed, after removing the common Plücker
degree on the fibres, a line bundle trivial on each fibre descends by
cohomology and base change and evaluation. The relative tangent bundle
$\operatorname{Hom}(\ker(\pi^*E\to Q),Q)$ gives
$$
\omega_X=H^{-r}\otimes\pi^*(\omega_C\otimes (\det E)^s).
$$

Write $\theta=\mu_{\min}(V)$ and $d$ for its reduced positive denominator.
In the Harder–Narasimhan slopes of $E$ listed with multiplicity,
$\theta$ is the sum of the smallest $s$ entries. Indeed the induced
filtration on $\bigwedge^s E$ has graded pieces that are tensor products
of exterior powers of semistable factors, semistable in characteristic
zero. The lowest weight occurs as a quotient. In particular
$c=s\deg E-r\theta\ge0$. The complete slope blocks contributing to
$\theta$ have integer total degree. At most one partially used block
remains, so $d\le r$. If $d=r$, that block must have rank $r$. Then $E$
is semistable and $\theta=s\deg E/r$, forcing $\gcd(r,s)=1$.

Write $L_i=H^{a_i}\otimes\pi^*M_i$, with $b_i=\deg M_i$. The ample cone is the interior of the nef cone.
Its two defining inequalities give $a_i\ge1$ and $a_i\theta+b_i>0$ for each
ample summand. Conversely these inequalities imply ampleness. This
criterion allows polarizations with base points. [Biswas and Parameswaran, Proposition 4.1 and equation (3.5)](https://arxiv.org/pdf/1302.2390)

Set $a=\sum_i a_i$, $m=a-r$ and $B=(\det E)^s\otimes\bigotimes_i M_i$.
The adjoint on $X$ is the restriction of $A$ above. Surjectivity for the
ambient sections on each $Z\subset X$ suffices. For any quotient
$V\twoheadrightarrow U$ write $x=\mu_{\min}(U)\ge\theta$, and let $h$
be the rank of its last Harder–Narasimhan quotient. Then $hx$ is integral,
$h\le t=\operatorname{rk}U$, and
$$
a_i\theta+b_i\ge 1/d,\qquad a_i x+b_i\ge1/h.
$$
At $k\ge r$ the number $T=mx+\deg B$ has the two bounds
$$
\begin{aligned}
T&=\sum_i(a_i\theta+b_i)+c+m(x-\theta)
   \ge k/d+c+(k-r)(x-\theta),\\
T&=\sum_i(a_i x+b_i)+c-r(x-\theta)
   \ge k/h+c-r(x-\theta).
\end{aligned}
$$
Averaging with respective weights $r/k$ and $(k-r)/k$ gives
$$
T\ge c+\frac r d+\frac{k-r}{h}. \tag{2}
$$
This is Dao's two-slope interpolation with the anticanonical fibre
index $r$ and the Plücker denominator $d$ in place of the ambient
projective-bundle rank. [Dao, Proposition 2.4](https://arxiv.org/html/2611.09532v2#S2.SS2)

For $k\ge r+\ell$, (2) exceeds $\ell/t$. For $d<r$ it already exceeds
$\ell/t$ when $k\ge r+\ell-1$, since
$1+(\ell-1)/h\ge\ell/t$. In both cases $m\ge\ell-1$.
Equation (1) proves surjectivity whenever $m\ge1$. If $m=0$ at the
stated threshold, then $\ell=1$, $k=r$ and $d<r$. Here $\deg B\ge r/d>1$,
using the first bound with $m=0$. For every $p\in C$ Serre duality gives
$H^1(C,\omega_C\otimes B(-p))=0$, so the pullback is generated as well.
This proves the upper bounds.

## Sharpness for each pair of ranks

For any $r,s$, take the trivial Grassmann bundle and repeat a polarization
of fibre degree one and positive base degree. At $k=r+\ell-2$ the
adjoint restricts to $\mathcal O_{\mathbb P^1}(\ell-2)$ on a Plücker
line in a fibre. It fails to separate $\ell$ points on that line. This
proves optimality for $\gcd(r,s)>1$.

Suppose $\gcd(r,s)=1$. Choose $e$ with $se=rv+1$ for an integer $v$.
On an elliptic curve take indecomposable bundles $E,F$ of ranks $r,s$
and degrees $e,v+1$, respectively. Existence for every rank and degree
follows from [Atiyah, Theorem 7](https://math.berkeley.edu/~nadler/atiyah.classification.pdf#page=21).
These bundles are semistable. The slope difference
$\mu(F)-\mu(E)=(r-1)/(rs)>0$ and the ranks satisfy $r>s$.
There is therefore a vector bundle surjection $E\twoheadrightarrow F$,
giving a section $\sigma:C\to X$. This uses the unequal-rank case
of [Chirvasitu, Theorem 2.7(1) and Remark 1.4](https://arxiv.org/html/2407.07344v1).

Take $L=H\otimes\pi^*M$ with $\deg M=-v$. Its numerical margin is
$\theta-v=1/r$, so $L$ is ample. Along $\sigma$, the degree of $L$ is
one and the degree of $K_X$ is $-r(v+1)+se=1-r$.
At $k=r+\ell-1$, the restriction $D_\sigma=(K_X+kL)|_\sigma$ has
degree $\ell$. Riemann–Roch on the elliptic curve gives a nonzero
section with zero divisor $Z$ of length $\ell$. The source and target
of evaluation of $D_\sigma$ at $Z$ both have dimension $\ell$, and that
section is in the kernel. Evaluation from $X$ factors through this
map, proving the claimed failure.

## Which schemes can fail at the borderline?

Fix $\ell\ge2$, $k=r+\ell-1$ and the ample summands $L_i$. Write
$B=(\det E)^s\otimes\bigotimes_i M_i$ as above. A given length-$\ell$
scheme $Z$ fails to impose independent conditions **if and only if**
all of the following hold.

1. $E$ is stable, $s\deg E=rv+1$ for some integer $v$, and every
   $L_i=H\otimes\pi^*M_i$ has $\deg M_i=-v$.
2. There is a rank-$s$ quotient bundle $E\twoheadrightarrow F$ with
   $\deg F=v+1$ whose section contains $Z$. Writing $D=\pi(Z)$ for the
   corresponding effective divisor on $C$, one has
   $\mathcal O_C(D)\simeq B\otimes(\det F)^{\ell-1}$.

**Proof.** Failure on $X$ implies failure of ambient evaluation. For the
quotient $U$ constructed in the proof of the colength lemma, (1) and
(2) give at this $k$
$$
\ell/t\ \ge T\ \ge c+r/d+(\ell-1)/h\ \ge 1+(\ell-1)/t .
$$
Thus $t=h=1$, $c=0$, $d=r$, and equality holds throughout.
In particular $E$ is semistable and $\gcd(r,s\deg E)=1$, so it is stable.
The integral $x=\deg U$ strictly exceeds $\theta$ because $d=r>1$.
Both interpolation weights are positive. Equality in the first bound
forces $m=k-r$ and $a_i\theta+b_i=1/r$ for every $i$. Hence all $a_i=1$,
$\theta=v+1/r$ and $b_i=-v$. The second bound forces $x+b_i=1$,
giving $x=v+1$.

Equality in the degree comparison proving (1) gives
$\operatorname{length}(U/U')=\ell$. The natural surjection
$V/V'\to U/U'$ is therefore an isomorphism because its source embeds in a
sheaf of length $\ell$. Consequently $\ker(V\to U)\subseteq V'$ and
all the linear equations of the section $\mathbb P(U)\subset\mathbb P(V)$
vanish on $Z$. It follows that $Z$ is a divisor $D$ on this section
and $U'=U(-D)$. The contraction map in the colength lemma is a nonzero
map of line bundles of equal degree. It gives
$U^m\otimes B\simeq\mathcal O_C(D)$.

In fact this section lies in $X$. Let $R\subset\operatorname{Sym}^2 V$
be the bundle of quadratic Plücker relations. It is obtained from the
$\mathrm{GL}_r$-invariant subspace of quadratic relations on a single
fibre. Complete reducibility over $\mathbb C$ makes $R$ a direct
summand. Since $V$ is semistable of slope $\theta$, its symmetric
square is semistable of slope $2\theta$. Thus any nonzero $R$ is
semistable of this same slope. Restriction of the relations to the
section gives a map $R\to U^2(-D)$ because they vanish along $Z$.
Its target has degree $2(v+1)-\ell<2\theta$, so the map vanishes.
On a local trivialization of $E$ these are the usual quadratic
Plücker equations. Their zero set is the Grassmannian, so the section
of the reduced curve factors through $X$. The universal quotient pulls
back to a quotient $E\twoheadrightarrow F$ with $\det F=U$.
[Michałek and Sturmfels, *Invitation to Nonlinear Algebra*, Theorem 5.4](https://math.berkeley.edu/~bernd/gsm211.pdf#page=91)

Conversely, under conditions 1 and 2 the adjoint restricts to
$\omega_C(D)$ on the section. The restriction to $D$ has cokernel of
dimension one by Serre duality, since $D$ is nonzero. Evaluation from
$X$ factors through this restriction, proving failure.

**Corollary for a fixed bundle.** For $\ell\ge2$ the optimal count on a
fixed $X=\operatorname{Gr}_s(E)$ is $r+\ell-1$, except that it is
$r+\ell$ precisely when $E$ is stable, $s\deg E=rv+1$ and $E$ has a
rank-$s$ quotient $F$ of degree $v+1$. Indeed, at $r+\ell-2$ repeat
$H$ twisted by a sufficiently positive base line and use a Plücker line
in a fibre. At $r+\ell-1$ the criterion above is necessary. Given such
an $F$, choose any effective degree-$\ell$ divisor $D$ on its section.
After choosing $k-1$ base factors of degree $-v$, solve condition 2 for
the last factor. Its degree is also $-v$, so all summands are ample.
This realizes the failure on the prescribed section. Every failing
scheme at this count is curvilinear, since it is a divisor on a smooth curve.

[Sources and verification](sources-and-audit.md) · [Registry search](prior-work.md)
