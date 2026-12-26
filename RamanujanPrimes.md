# Simultaneous Ramanujan primes for GL(3) and square-index coefficients

## 1. Results

Let $F$ be any number field and let $\pi$ be a unitary cuspidal automorphic representation of $\mathrm{GL}_3(\mathbb A_F)$. A Ramanujan prime is an unramified finite place at which the three Satake roots all have modulus one. Write $Nv$ for the absolute norm. Omit any fixed finite set of primes.

**Theorem 1.** For one such cusp the lower natural density of Ramanujan primes is at least $c_1>0.62642$. For **any two** such cusps over the same field, the lower natural density of simultaneous Ramanujan primes is at least $c_2>0.26786$. The following refinements hold.

* Both bounds hold relative to every specified nonempty union of conjugacy classes in a fixed nilpotent or metabelian Galois extension, including every fixed narrow ray class. One may impose these restrictions simultaneously whenever compatible. The lower density here means the liminf of the ratio of counts up to norm $X$, with primes satisfying the finite conditions in the denominator.
* For every $m\ge1$ there is $H<\infty$ such that infinitely many intervals of length $H$ contain at least $m$ distinct rational primes $p$, each admitting a prime $v$ with $Nv=p$ meeting **all** the indicated conditions, including temperedness for both forms.
* A form can be required to have three **distinct** roots as well, if its adjoint stays cuspidal over every tower of cyclic prime-degree extensions. This includes every non-essentially-self-dual form having infinitely many non-Ramanujan primes. In the simultaneous result a form with this hypothesis can be required to have distinct roots even if its partner does not satisfy it.

There are no archimedean, algebraicity or self-duality restrictions in the first two assertions. The constants are specified in §§4–5. We also determine the sharp constants for the local moment problems used there. This does not assert optimality for actual automorphic forms.

**Theorem 2.** Suppose $B=\operatorname{Ad}\pi$ is cuspidal. Let $S$ be a fixed finite set containing all bad places for the weak transfer, all archimedean and all dyadic places, and let $a_\pi$ denote the standard ideal coefficients. Then

$$
 \sum_{Nv\le X,\ v\notin S}|a_\pi(v^2)|^2\log Nv \sim X,\qquad
 \sum_{N\mathfrak a\le X,\ (\mathfrak a,S)=1}|a_\pi(\mathfrak a^2)|^2
     = C_\pi(S)X+O(X^{1-\eta})                                         \tag{1}
$$

for $C_\pi(S),\eta>0$. The same assertions hold for the coefficients at $v$ and $\mathfrak a$ of the formal symmetric square Euler product, with its own positive constant for the second sum. The two coefficients generally differ at nonsquarefree ideals. The first estimate admits Bombieri–Vinogradov distribution as specified in §6. If $B$ has no nontrivial self-twist the second has an individual power-saving estimate in narrow ray classes of polynomially growing modulus, as in §7.

**Comparison.** Ramakrishnan, [Existence of Ramanujan primes for GL(3)](https://arxiv.org/pdf/math/0209140), proves infinitude over the rationals. [Walji](https://arxiv.org/pdf/1308.1470), §6 and Theorem 1.5, discusses the positive-density question over number fields and bounds the set on which a root exceeds a prescribed threshold greater than one. The bounds just from the standard second moment degenerate as that threshold tends to one. See also Lau–Ng–Wang, [On the exceptional set of the generalized Ramanujan conjecture for GL(3)](https://www.math.hku.hk/imrwww/IMRPreprintSeries/2020/IMR2020-3.pdf), for natural density. For simultaneous Ramanujan primes in rank two compare Huang–Zhao [arXiv:2605.09807](https://arxiv.org/abs/2605.09807). The inputs here include the newly available adjoint theorem. We combine it with the *symmetric square of the adjoint*, a different operation from taking its Rankin square. The distinction supplies the real cubic moment, without a symmetric-square transfer of GL(3). The joint estimate uses a negative mixed term in the majorant for failure. A union bound from the single estimate would give only about $0.25284$.

The density proof through §5 uses qualitative analytic inputs. For the quantitative results we give the extension of the distribution lemma and sieve of the companion **PrimeClusters.md**, §§2–3 and 5–6. The specialized distribution statement for the new symmetric-square factor, including the needed uniform logarithmic derivative estimate, is proved in §6. Neither paper assumes a conjectural higher transfer or the generalized Ramanujan conjecture.

## 2. A projective cubic moment

Write $\Omega$ for the central character of $\pi$. At a good place and **also at any positive power** of its parameter, put
$$
 a=\operatorname{tr}g,\quad w=\det g,\quad x=|a|^2,\quad
 y=\Re(a^3/w),\quad H=|a^2-w\bar a|^2=x^2+x-2y.
$$
Here $|w|=1$ and the dual trace is $\bar a$ by unitarity, without a temperedness hypothesis. In particular $H=|\operatorname{tr}(\operatorname{Sym}^2 g)|^2$.

We use the following inputs in the indicated versions. [Gan–Shin–Takanashi](https://arxiv.org/pdf/2612.41383v1), Theorem 3.8, Proposition 3.9 and Corollary 3.11, give the unitary isobaric weak lift $B=\operatorname{Ad}\pi$ on GL(8). When cuspidal it is orthogonal with trivial determinant, by [Takanashi](https://arxiv.org/pdf/2612.41393v1), Theorem 6.1, and the good parameters. The adjoint support criteria used below are [Gan](https://arxiv.org/pdf/2512.08307v3), Theorems 8.2, 8.4, 9.2 and 10.1. For the last theorem's construction hypothesis, GST Corollary 3.11 passes from a constituent on SL(3) to Corollary 3.10, which uses Theorem 3.8 to lift to an inner form and Proposition 3.9 for standard transfer, the composite of Gan (1.1). The last paragraph of GST Corollary 3.11 removes real shifts of the cuspidal constituents. No discrete series place or deferred proposition of the earlier paper is assumed.

The key identity is
$$
       \operatorname{tr}(\operatorname{Sym}^2\operatorname{Ad}g)=H.         \tag{2}
$$
Indeed the adjoint trace is $x-1$ and at $g^2$ it is
$|a^2-2w\bar a|^2-1=x^2+4x-4y-1$.
Add this to $(x-1)^2$ and divide by two. Equivalently as rational representations
$\operatorname{Sym}^2(\mathfrak{sl}_3)\simeq
\operatorname{End}(\operatorname{Sym}^2\mathbb C^3)$.
This follows also by decomposing
$\operatorname{Sym}^2\operatorname{End}(V)=\operatorname{End}(\operatorname{Sym}^2 V)\oplus\operatorname{End}(\wedge^2 V)$
and cancelling $\operatorname{End}(V)$ for $\dim V=3$.

Assume temporarily $B$ cuspidal. For a finite-order Hecke character $\chi$ use partial functions
$$
 D_\chi=L^S(s,B,\operatorname{Sym}^2\otimes\chi),\qquad
 E_\chi=L^S(s,B,\wedge^2\otimes\chi),\qquad
 D_\chi E_\chi=L^S(s,(B\otimes\chi)\times B).                            \tag{3}
$$
Here and below enlarge $S$ by the ramified places of the varying twist. By [Takeda](https://arxiv.org/pdf/1506.04791v1), Theorem 7.1, and [Belt](https://arxiv.org/pdf/1108.2200), Theorem 5.2, both factors are holomorphic except for possible simple poles at $0,1$. For Belt the degree is $2n=8$ and the characters relevant to possible imaginary shifts are finite order. Both factors are nonzero on the one-line by [Shahidi](https://msp.org/pjm/1997/181-3/pjm-v181-n3-p17-s.pdf), Theorem 2.4. Extra omitted factors introduce no zeros there by Luo–Rudnick–Sarnak. Thus a pole at 1 requires $B\chi\simeq B$. For $\chi=1$ it belongs to $D_1$ by orthogonality. Write $d_\chi=1$ if $D_\chi$ has a pole there, 0 otherwise.

**Prime powers and positivity.** Write $R_v$ for the largest modulus of a Satake root of $\pi$ at a good $v$. If $R_v>1$ the roots are $zR_v,z/R_v,z'$ for unit complex $z,z'$. Thus $R_v\le1+|a|$ at first powers and the largest modulus on $B$ is $R_v^2$. With $\delta=1/65$ we have
$$
          R_v^4\le (Nv)^{1-2\delta},\qquad
          \sum_v R_v^4 (Nv)^{-1-\epsilon}<\infty
          \quad (\epsilon>0).                                         \tag{4}
$$
The first inequality follows from Luo–Rudnick–Sarnak for $B$. For the second use $R_v^4\ll1+x^2$ and the nonnegative logarithm of the Rankin product of $1\boxplus B$ with its dual. It converges for real $s>1$ by Landau's lemma and the pole theorem. In particular for $0<\delta'<\delta$,
$$
 \sum_v \log Nv\sum_{j\ge2}R_v^{4j}(Nv)^{-j(1-\delta')}<\infty             \tag{5}
$$
by the geometric series and $R_v^8\le R_v^4(Nv)^{1-2\delta}$. This applies to the logarithmic derivatives of (3) and their twists, since the traces are bounded by the fixed degree times $R_v^{4j}$. It also controls mixed fourth moments by the arithmetic-geometric mean.

Write $\mathbb E f$ for the limit of $X^{-1}\sum_{Nv\le X} f(v)\log Nv$. Equations (2)–(5) give
$$
 \mathbb E(\chi H)=d_\chi,\qquad
 \mathbb E x=1,\quad\mathbb E x^2=2,\quad \mathbb E y=1.                 \tag{6}
$$
In detail the negative logarithmic derivative of $D_1$ has nonnegative coefficients by (2) at every power. Use Wiener–Ikehara with its simple pole of residue 1. To handle twists, take the dominating untwisted coefficients on the same good set plus or minus the real or imaginary parts of the twisted coefficients. Apply the same theorem to these nonnegative combinations using the reflected analytic functions $f(s)\mapsto\overline{f(\bar s)}$. Remove higher powers by (5). The assertions for $x,x^2$ follow identically from Rankin products for $\pi$ and $1\boxplus B$ with their respective duals. Finally solve for $y$. In the absence of self-twists of $B$, the means of $1,x,x^2,y$ after any nontrivial finite-order twist are all zero by the same pole check. These arguments prove the prime asymptotic in (1) and use no general higher-prime-power hypothesis.

## 3. Base change and local coincidences

We explain why the same moments can be used with the indicated finite restrictions. Use cyclic base change with its fibre and cuspidality theorems (Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Chapter III, §§4–5). Base change along a tower is made on isobaric constituents. At good primes the classes are raised to residue degrees, so infinitely many nontempered primes downstairs imply infinitely many upstairs.

### 3.1. Forms to which (6) applies stably

Suppose the form is not essentially self-dual and has infinitely many nontempered primes. Then it is not a cubic Hecke induction. Gan Theorem 10.1 gives $B$ cuspidal or a pair of fours. The latter would make a quadratic base change a cubic Hecke induction, impossible. Here a unitary cusp induced from a Hecke character is tempered at all good places, since the norm exponent of the inducing character must be zero. At a step of prime cyclic degree the GL(3) input stays cuspidal, since a split would be induction from a character. The base change of $B$ is its weak adjoint by uniqueness at good places. Its constituents have degrees powers of two by cyclic base change. Hence the new rank-three cusp cannot be essentially self-dual. Indeed such a cusp is a twist of a determinant-one self-dual form by the determinant identity for the multiplier, hence a twist of an adjoint of GL(2) by Gelbart–Jacquet. Its adjoint would include a rank-three cusp by Gan (9.1). This proves the assertion inductively up every cyclic tower.

More generally if $B$ remains cuspidal over every such tower, the rank-three cusp must stay cuspidal as well. A split would give extra trivial summands in $1\boxplus B$ after base change, as seen from its pole order by comparison with the Rankin product of the base-changed input with its dual. Both the rank-three and rank-eight forms over every intermediate field have no nontrivial self-twists, since taking a power gives a prime-order self-twist, forcing a split in a further cyclic extension. We call this the persistent case below. Forms with only finitely many nontempered places and without this hypothesis can simply be omitted from the tests of Theorem 1, enlarging the finite excluded set.

For two persistent forms, write $x_i,y_i$ for their local numbers. Unless the forms are twists up to duality, over every cyclic tower and for every finite character $\chi$ of its top field we have
$$
                    \mathbb E(\chi x_1 x_2)=1_{\chi=1}.                  \tag{7}
$$
Indeed the extra pole could only come from $B_1\chi=B_2$. After a further cyclic tower killing $\chi$, the two adjoints would agree. By Takanashi Theorem B the rank-three forms become twists up to duality. Choose the appropriate dual there and descend one cyclic step at a time. At each step the twisting character is unique by absence of self-twists. Hence it is invariant under the step's Galois group and descends by cyclic character descent. The cyclic fibre theorem accounts for any remaining twist. Thus the original forms were already twists up to duality. In that case the local tests are identical, including distinctness of roots, so just one test is required.

### 3.2. Essentially self-dual forms

Such an input is a twist of $\operatorname{Ad}P$ for a non-dihedral GL(2) cusp. In case of infinitely many nontempered primes, $P$ stays cuspidal and outside the solvable polyhedral types after every cyclic tower. Indeed any split or solvable polyhedral type is tempered almost everywhere, by Hecke induction or the finite projective parameter in the tetrahedral and octahedral cases (also proved directly in **TensorFibres.md**, §5). Normalize the three traces
$$
    1,\qquad A=|\operatorname{tr}P|^2-1,\qquad C=A^2-A-1.
$$
They belong to cusps of ranks $1,3,5$ by Gelbart–Jacquet and Kim with the Kim–Shahidi criterion for the fourth power. Each stays cuspidal over all cyclic towers by the same argument and good-place compatibility. Therefore they are orthonormal in the prime mean sense, with all products having zero mean after nontrivial finite twists. This uses the usual Rankin pole calculation. To see the prime-power deletion directly, the fourth-power roots have maximum modulus $R_P^4$ at good places, and $R_P^8\ll 1+|C|^2$ by the reciprocal-conjugate pairs of $P$. Now argue as in (4)–(5). At a nontempered place $A>3,\ C>5$. The nonnegative expression
$$
                     (1+3A+5C)^2/35^2                                  \tag{8}
$$
is therefore a majorant for failure, with mean $1/35$.


### 3.3. The finite restriction

Let $D/F$ be a finite Galois extension of group $G$. We need only that complex class functions on $G$ be spanned by characters induced from linear characters of subnormal subgroups. This holds for the following groups.

* In a nilpotent group every cyclic subgroup is subnormal, and testing orthogonality on cyclic subgroups suffices by Frobenius reciprocity.
* In a metabelian group restrict an irreducible representation to the abelian derived group $N$. Fix a weight and its stabilizer $J\supset N$. The weight space is irreducible under $J$ and induces the given representation by the transitive action on weights. On that space $N$ acts by scalars. Since $J/N$ is abelian, commutators pair $J/N$ alternatingly into the scalars. For a maximal isotropic subgroup take its preimage $I$ in $J$. Then $I$ acts by commuting matrices and has an eigenline with character $\lambda$. The stabilizer of $\lambda$ in $J$ equals $I$ by maximal isotropy. The $J/I$ translates of the line are independent and span by irreducibility, proving induction from $\lambda$. Here $I$ is even normal in $G$, since it contains $N$.
* The property passes to direct products by tensoring, and to subgroups by Mackey restriction, since intersection preserves subnormality. Thus it applies to the compositum of any finite list of the indicated extensions, including ray class fields.

For each such induction from $J$, let $K=D^J$. The extension $K/F$ is a tower of cyclic prime degrees, since the groups in use are solvable and the subnormal chain can be refined. Use the corresponding finite Hecke character of $K$. A good prime $v$ of $F$ contributes to the induced trace via its fixed cosets, precisely the degree-one primes above it with their character values. Thus evaluation over $K$ reduces the stated averages to (6)–(8) and their twisted forms. Primes of relative degree $j\ge2$ upstairs cost $O(X^{1-\epsilon_0})$ in all these log-weighted sums for some $\epsilon_0>0$, by (5) **over the original field**, using powered Satake classes and the bounded extension degree. This estimate also holds with any extra unitary character or progression restriction. It follows by linearity that for every class function $f$ the insertion of $f(\operatorname{Frob}_v)$ into the averages multiplies the main terms by $|G|^{-1}\sum_G f$, by reciprocity against the trivial representation. All of this applies to the constant 1 too.

## 4. The single majorant

Divide the three roots by a common cube root of the determinant, and put $z=a/w^{1/3}$. The normalized polynomial is
$$
              t^3-zt^2+\bar z t-1,\qquad
 \operatorname{disc}=x^2+18x-27-8y.
$$
For unit-modulus roots the discriminant is nonpositive, with equality exactly at a repeated root. For other triples it is positive. Indeed for unit roots it is minus the product of squared chord lengths. In the other case write the normalized roots as $r e^{i\theta},r^{-1}e^{i\theta}, e^{-2i\theta}$ with $r>1$. The discriminant becomes
$(r-r^{-1})^2(r+r^{-1}-2\cos(3\theta))^2$.
Thus for the whole failure set, counting repeated roots as failure, one has
$$
               y\le Y(x):=(x^2+18x-27)/8.                              \tag{9}
$$
For all triples $y\le x^{3/2}$.

For $0<u<4$ use the nonnegative test
$$
 P_u=x^2-2uy+u^2x=|z^2-u\bar z|^2.
$$
On failure it is at least the minimum of $x^2-2uY(x)+u^2x$ over real $x$, namely
$$
 M(u)=u(3-u)^3/(4-u),\qquad x_*=\frac{u(9-2u)}{4-u}.                    \tag{10}
$$
Use $0<u<1$. In the persistent case $\mathbb E P_u=2-2u+u^2$. Hence the signed minorant $1-P_u/M(u)$ has mean
$$
                       1-(2-2u+u^2)/M(u).
$$
Take $u$ the root near $0.9545541811862$ of
$u^4-6u^3+12u^2-32u+24=0$.
This gives $c_1=0.626421\ldots$. Already $u=21/22$ gives $239747/382725>0.62642$.

By §3 the mean is the same conditional on the finite restriction, and (8) gives an even better estimate in the essentially self-dual case. A prime sum with weights $\log Nv$ gives the asserted lower natural density by partial summation against $1/\log X$ and the prime theorem for the denominator. One can apply partial summation directly to the signed test, whose cumulative sum is a linear main term plus $o(X)$.


## 5. Two forms, and sharpness for the local moment constraints

Two copies of (8), or (8) and a single majorant of §4, suffice by the union bound when one form is essentially self-dual. Cases with only one test were covered above. Thus assume two persistent forms, distinct modulo twists and duality. By (7) the mixed mean is 1. Use the joint test
$$
 P=a_0(x_1+x_2)+b(x_1^2+x_2^2)-y_1-y_2-dx_1x_2                         \tag{11}
$$
with $d>0,\ b>1/8,\ 2b>d,\ a_0(4b-2d)\ge1$. Then $P\ge0$ for all inputs by $y_i\le x_i^{3/2}$, $2x_1x_2\le x_1^2+x_2^2$ and completing a square in each $\sqrt{x_i}$. Suppose the first form fails. With
$$
 h=b-1/8,\quad A=(9/4-a_0)/(2h),\quad k=d/(2h),\quad M=27/8-hA^2,
$$
completing a square in $x_1$ using (9) gives
$$
 P\ \ge\ h(x_1-A-kx_2)^2+M+
 x_2\big((b-hk^2)x_2-\sqrt{x_2}+a_0-dA\big).
$$
Thus if $b-hk^2>0$ and $(a_0-dA)4(b-hk^2)\ge1$, then $P\ge M$ on either failure. With $M>0$ we obtain the joint lower bound
$$
        1-\mathbb E P/M =1-(2a_0+4b-2-d)/M.                            \tag{12}
$$
For a direct rational choice use $a_0=199/212,\ b=24/53,\ d=8/45$. Then $A=2,\ M=875/424$ and (12) is $10547/39375>0.26786$. These rational numbers alone suffice for all reported strict density thresholds and for the sieve application. The mixed term improves the result even though the input was just a fourth moment.

### Exact constants and local optimality

Here we give the precise $c_2$ and verify optimality under just the four scalar moments in (6) (normalization, $x,x^2,y$), with (7) in the pair case. This part can be omitted if only the rational estimates are wanted. All numerical enclosures below can be checked with rational intervals in **RamanujanCheck.py**.

For the single test use the three local possibilities $x=0,u^2,x_*$ with $y=0,u^3,Y(x_*)$, respectively. Put mass
$$
                  \frac{2-u^2}{x_*(x_*-u^2)}
$$
at $x_*$, then choose the other two masses by $\mathbb E x=1$ and total mass 1. These are positive, the second moment of $x$ is 2 and the condition $\mathbb E y=1$ reduces to the displayed quartic in §4. All three points are realizable. For $x$ on the top curve $y=x^{3/2}$ here take $z=\sqrt x$ and roots $1,e^{i\phi},e^{-i\phi}$ with $1+2\cos\phi=z$. For $1<x<9$ on (9) take the repeated-root triple of §4 with $r=1,\ \cos(3\theta)=(x-5)/4$. The majorant $P_u/M(u)$ is exactly the indicator of this last point on the support.

For the pair choose $(u,k)$ near $(1.1669611871130961,0.2722910789505574)$, independently of the single-test parameter, and set
$$
 h=\frac{4-u}{8u(1-k^2)},\quad b=h+1/8,\quad d=2hk,\quad
 A=\frac{u(9-2u)(1-k)}{4-u},\quad a_0=9/4-2hA,\quad Z=A+ku^2.
$$
Then $b-hk^2=1/(2u)$ and $a_0-dA=u/2$. Take mass $r$ on $(A,0)$ and its swap **in total**, mass $t$ in total on $(Z,u^2)$ and its swap, each equally split, and remaining mass on $(0,0)$. Here $A,Z$ use the repeated-root curve and $0,u^2$ the top curve. Put
$$
       t=1/(Zu^2),\quad r=(2-t(Z+u^2))/A.
$$
The first moments and mixed moment are now correct. Define $u,k$ by the last two equations
$$
 \begin{aligned}
  rA^2+t(Z^2+u^4)-4 &=0,\\
  rY(A)+t(Y(Z)+u^3)-2 &=0.                                             \tag{13}
 \end{aligned}
$$
There is a unique solution in the box of radius $10^{-12}$ in maximum norm about the displayed rational center. To check existence, denote the left sides by $f$, the center by $c$ and the box by $I$. The Jacobian $J(c)$ is invertible,
$\|J(c)^{-1} f(c)\|_\infty<10^{-14}$ and
$\sup_I\|1-J(c)^{-1}J\|_\infty<1/10$ (matrix norm given by maximum row sum). These checks use only interval arithmetic on the displayed fractions. Thus $z\mapsto z-J(c)^{-1} f(z)$ is a contraction from the box to itself. All above inequalities for (11) hold, with $1<A<2<Z<3$, $0.42<r<0.43$, $0.30<t<0.32$, $M>2$ and $1-r-t>0$. The indicator of either failure agrees with $P/M$ on this support. This gives
$$
            c_2=1-r-t=0.2678614469\ldots
$$
and proves the local optimality assertion with repeated roots counted as failures.

For failure of temperedness alone, move the repeated-root triples slightly outside the tempered region. More explicitly replace $Y(x)$ at the contacts by the actual value of $y$ for $r_0>1$ close to 1 in the parametrization of §4, with
$\cos(3\theta)=(x-1-(r_0+r_0^{-1})^2)/(2(r_0+r_0^{-1}))$.
It is smooth near the contacts since the cosines are strictly between $-1$ and 1. In the single calculation use (10) for $x_*$ while varying $u$ to restore the last moment, and in the pair calculation restore (13) by varying $(u,k)$. The single residual has nonzero derivative at the simple quartic root and the pair Jacobian is invertible by the contraction check. The implicit function theorem therefore supplies exact moments with positive masses and genuinely nontempered failures tending to the asserted boundary proportions. These are local models only.


## 6. Distribution of the new moment and the cluster assertion

We use the notation of **PrimeClusters.md**, Lemma 3, with $K$ the field of the input form and $B_0$ a subfield (denoted $B$ in that lemma). Here $B$ continues to mean the adjoint cusp over $K$. We may include a fixed finite character $\xi$ of $K$. For a primitive finite character $\chi$ of $B_0$ use $\nu=\xi(\chi\circ N_{K/B_0})$. Put
$$
 C_H(\mathfrak q,b)=\frac{1}{h_{B_0}(\mathfrak q)}
  \sum_{\chi\bmod\mathfrak q}\overline{\chi(b)}\,d_\nu .
$$
The pole in this formula uses the primitive character inducing the twist. Only a fixed finite list of primitive $\chi$ can contribute, by the self-twist and norm-kernel argument preceding the cited lemma. With $\mathfrak q$ over $B_0$, $b$ a unit narrow ray class, $h$ the narrow ray class number and $\phi$ the ideal Euler function, the estimate is
$$
 \sum_{N\mathfrak q\le X^\theta}\frac{h(\mathfrak q)\tau_j(\mathfrak q)}{\phi(\mathfrak q)}
 \max_b\sup_{2\le Y\le X}
 \left|\sum_{\substack{Nv\le Y\\ [N_{K/B_0}v]_{\mathfrak q}=b}}
          \xi(v)H(v)\log Nv-Y C_H(\mathfrak q,b)\right|
       \ll_{j,A} X(\log X)^{-A}.                                       \tag{14}
$$
Here $\tau_j$ counts ordered factorizations into $j$ ideals, $A>0$ is arbitrary, all data except the displayed variables are fixed, and
$0<\theta<2/(4+3\cdot8^2[K:B_0])$.
The implied constants can be ineffective. This is the first quantitative assertion of Theorem 2, including the case $K=B_0=F$.

### 6.1. A uniform bound for the individual factor

We give details since a bound on the logarithmic derivative of the product in (3) is not a bound for the individual factors near their zeros. Write $Q=3+N\mathfrak f_\chi$. Use the fixed omitted set, enlarged by places over the conductor and those of $\xi$. Their total log norm is $O(\log Q)$, by change of field with fixed degree. Put
$$
              F_\nu(s)=s(s-1)D_\nu(s),\qquad G_\nu(s)=s(s-1)E_\nu(s).
$$
Both are entire of finite order by the holomorphy results of §2 and Gelbart–Lapid–Sarnak, [A new method for lower bounds of L-functions](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.04.024.pdf), Theorem 4.1, applied to the partial Langlands–Shahidi factors (the realization for these twists is Shahidi loc. cit., Lemma 2.3 and proof of Theorem 2.4). No uniform order bound is needed.

Every zero of $F_\nu$ is a zero of $F_\nu G_\nu$. The latter is the pole-cleared partial Rankin product, with the two extra polynomial factors understood literally. Its zeros belong to the following list with multiplicities, after allowing extra zeros in the list.
* The nontrivial zeros of the completed Rankin product.
* The zeros of the inverse archimedean factors and finitely omitted inverse Euler polynomials of that product.
* At most two each at 0 and 1.

Use [Thorner, arXiv:2608.12257v1](https://arxiv.org/pdf/2608.12257v1), (4.5), (4.8) and Lemma 4.7, with ranks 8, and the conductor estimate of **PrimeClusters.md**, §3. The analytic conductor is polynomial in $Q$. The first group has $O(\log(Q(3+|t|)))$ zeros in each unit height interval at height $t$. The second group lies in $\Re s\le1-2\delta$. It consists of a bounded number of horizontal arithmetic progressions going left from fixed shifts (the archimedean possibilities are finite), and vertical progressions with $O(\log Q)$ points in each unit interval in total. Indeed the latter count per omitted place is $O(1+\log Nv)$ by the unramified polynomial or the local Rankin polynomial. In particular the number in $|s|\le R$ is $O(R\log(Q(3+R)))$ for $R\ge1$.

For a fixed twist the canonical product of genus one on the nonzero zeros therefore converges. In Hadamard factorization its remaining exponential polynomial has degree at most one. To see this, take the logarithmic derivative on the real axis at $\sigma\to+\infty$. The sum of
$1/(\sigma-\rho)+1/\rho$ over nonzero zeros is $O_\nu(1+\log^2\sigma)$, splitting at $2\sigma$ and using $\Re\rho\le1$. The logarithmic derivative of $F_\nu$ is bounded there by the absolutely convergent series and the polynomial. Hence the derivative of the exponential polynomial is constant. There is no need to estimate that constant as a function of $\nu$.

Subtract the value of $F_\nu'/F_\nu$ at $2+it$, bounded uniformly by (4), from its value at $\sigma+it$ for $1-3\delta/2\le\sigma\le2$. The constant cancels. Zeros at distance $>3$ from $2+it$ cost $O(\log(Q(3+|t|)))$ in total by the inverse-square distance bound and the counts just given (sum separately along the horizontal progressions). Nearby trivial zeros have the same bound for the logarithmic derivative by their real-part gap. Thus
$$
 \frac{D_\nu'}{D_\nu}(s)=
 -\frac{d_\nu}{s-1}
 +\sum_{\substack{\rho\text{ zero of }D_\nu,\ |\rho-2-it|\le3\\
                   \Re\rho>1-2\delta}}\frac1{s-\rho}
 +O(\log(Q(3+|t|))).                                                    \tag{15}
$$
The sign and coefficient at 1 follow by subtracting $1/(s-1)$ from the pole-clearing polynomial and accounting for its residual zero when $d_\nu=0$. Constants are independent of $Q$. All the zeros displayed are nontrivial Rankin zeros with at most their multiplicities.

One further consequence used below is
$$
       |(s-1)D_\nu(s)|\ll (Q(3+|t|))^{C}
       \quad(1-3\delta/2\le\sigma\le2) .                                \tag{16}
$$
Integrate the real part of the logarithmic derivative horizontally **from the right**, with the pole cleared. Each nearby zero contributes the log of the ratio of distances to that zero, bounded above by a fixed constant since the starting distance is at least 1. The count is logarithmic. At a crossing use the real logarithm of the distance on both sides, or continuity from neighboring heights. The starting value follows again from (4).


### 6.2. Progressions

Here are the details transferring the sieve input. Use a smooth decreasing cutoff $W(t)$ equal to 1 up to 1 and zero past $1+\Delta$, with derivatives $O_i(\Delta^{-i})$, $\Delta=(\log X)^{-L}$ for fixed $L$. Mellin inversion of $-D_\nu'/D_\nu$ and (15) give, uniformly for $1\le Y\le 2X$, $Q\ll X^\theta$, an error from the pole term $d_\nu Y\widehat W(1)$ at most
$$
 \ll_J \Delta^{-J}\left(X^{1-\delta}\log(2X)
 +\sum_{\rho:\,\beta\ge1-3\delta/2}\frac{X^\beta}{(1+|\gamma|)^J}\right) \tag{17}
$$
where the sum now ranges over nontrivial zeros $\rho=\beta+i\gamma$ of the Rankin product in (3). Indeed move the line from 2 to a real part in $[1-3\delta/2,1-\delta]$, using $|\widehat W(s)|\ll_J\Delta^{-J}(1+|\Im s|)^{-J}$. The vertical integral can be bounded by averaging the absolute integrals over that fixed interval of real parts, since inverse distances in (15) are locally integrable in two dimensions and the zero counts per unit height are logarithmic. Choose horizontal sides at heights tending to infinity avoiding zero ordinates by a sufficiently small multiple of $1/\log(Q(3+|t|))$. The residue terms have been bounded absolutely including possible zeros of only the other factor. For the prime sum use (5) with $\delta'=9\delta/10$, costing $O(X^{1-9\delta/10})$. Here $9\delta/10>1/98$. Imprimitive deletion of primes dividing the modulus costs $O(X^{1-2\delta}\log^2(2X))$ by (4). Both remain admissible after summing over the moduli.

For $N\mathfrak f_\chi\le(\log X)^D$, split the zero sum at height $(\log X)^U$. The tail, by the unit height count, is $O(X(\log X)^{-A'})$ including the smoothing loss for any fixed $A'$ on choosing $U$ large and $J>2$. Below that height use [Thorner, Theorem 1.2 and (1.8)] with $B$ fixed, $B\otimes\nu$ varying. The conductor bound is polynomial in $\log X$ with fixed exponent. Choose its epsilon small enough to give $\beta\le1-c(\log X)^{-1/2}$ throughout. This gives every desired log saving in (17) after summing small conductors with the weights below. This step uses a zero-free region for the ambient product, without separating a possible exceptional zero by hand.

For $R<N\mathfrak f_\chi\le2R$ with $R\gg(\log X)^D$, [Pascadi–Thorner, Theorem 1.3](https://arxiv.org/pdf/2508.14888v3) and the unit-height zero count give the bound (7) of the companion proof,
$$
             \ll_\epsilon R^{b(u)+\epsilon} T^{C'},\qquad
 b(u)=\min\{2,\alpha u/(1+2u)\},\qquad \alpha=8+3\cdot8^2[K:B_0],
$$
for the total number of the zeros in (17) with $\beta\ge1-u,\ |\gamma|\le T$, $0\le u\le1,\ T\ge1$. There are $O(R^2)$ twists, with bounded multiplicity after passing to $B\otimes\nu$, and conductor $O(R^{8[K:B_0]})$ for that factor, as in Lemma 3 there. The families are normalized on positive scalars. Choose $\theta<\theta_1<2/(\alpha-4)$. As shown after (8) of the companion, $b(u)-u/\theta_1\le1-\xi_0$ for some fixed $0<\xi_0<1$. Taking $J>C'+3$, integrating in $u$ and summing dyadic heights gives $O_\epsilon(XR^{1-\xi_0+\epsilon})$ before the smoothing loss. Orthogonality of the ray characters gives each primitive character total weight
$$
 \ll \tau_j(\mathfrak f_\chi)\phi(\mathfrak f_\chi)^{-1}
                           (\log(2X))^{O_j(1)}
$$
as in (6) of the companion proof, by submultiplicativity and the harmonic ideal estimate. Thus a large dyadic range costs
$O((\log(2X))^{O_{j,J,L}(1)}(XR^{-\xi_0+2\epsilon}+X^{1-\delta}R^{1+\epsilon}))$
apart from the already charged prime-power deletions. Choose $L$ large enough for the target log saving, then $D$ sufficiently large and $\epsilon$ sufficiently small. This proves the smoothed estimate.

For $\xi=1$ positivity of $H$ sandwiches the sharp sum between the smoothed sums with parameters $Y/(1+\Delta),Y$. For a fixed twist use this untwisted estimate to majorize the transition interval. The cost from the main terms is $O(\Delta X/h(\mathfrak q))$ since the numerator of $C_H$ is bounded uniformly, and is admissible in aggregate by the same harmonic estimate. This proves (14).

### 6.3. Applying the cluster argument

In the persistent case $2y=x^2+x-H$ now has the same distribution by (14) and Lemma 3 of the companion paper. The remaining terms in the majorants are covered by that lemma for ordinary Rankin products. Include the finite restriction by the inductions of §3.3, with base $B_0=\mathbb Q$ and the finite characters as fixed twists. Decrease $\theta$ to work for all the finitely many fields and be less than the $\epsilon_0$ in §3.3. The total discarded higher residue degrees still have a power saving, even in the weighted sum over moduli.

In each case let $P(v)$ be 1 minus the chosen majorant for failure, or 1 itself if no test is necessary. Then $P\le1$, positive values imply success, and
$$
             A(n)=\sum_{Nv=n}1_{\mathcal D}(\operatorname{Frob}_v)
                                     P(v)\log Nv
$$
has positive mean, is supported on prime powers and is at most $[F:\mathbb Q]\log n$. Here $\mathcal D$ is the finite restriction. The preceding work gives precisely (12) of **PrimeClusters.md**, with main terms finite Fourier sums divided by $\varphi(q)$, from a fixed finite list of primitive rational characters. Consequently §6 of that paper applies. To recall the crucial sign point, in the square of the Maynard weights for a shift $h_i$, impose $d_i=1$ before expanding. This leaves the value unchanged at prime shifts and gives only unit classes for the inner progression sums. The contribution of all proper powers to the upper bound is $O_\epsilon(N^{1/2+\epsilon}\log^2 N)$ by the upper bound on $A$, regardless of large negative terms. Thus the signed test gives the asserted bounded clusters, completing Theorem 1.


## 7. The ideal sum

Write $b(\mathfrak a)$ for either family of coefficients in Theorem 2 before taking squared absolute values. For the formal product the roots at a place are all pairwise products of the three roots with repetition, so both families are multiplicative with
$$
               |b(v)|^2=H(v),\qquad |b(v^j)|\ll(j+1)^5 R_v^{2j}.
$$
For a character $\nu$ of the narrow ray group modulo $\mathfrak q$ over $F$, including the trivial character, omit $S$ and all primes dividing $\mathfrak q$. In the region of absolute convergence
$$
  \sum_{(\mathfrak a,S\mathfrak q)=1}
       \frac{|b(\mathfrak a)|^2\nu(\mathfrak a)}{(N\mathfrak a)^s}
     =D_\nu(s)J_\nu(s),                                                 \tag{18}
$$
where $D_\nu$ uses the same deletions. Multiply each series by the reciprocal of the corresponding local factor of $D_\nu$. The linear terms cancel and the result is $1+O((R_v^4(Nv)^{-\sigma})^2)$ on $\sigma\ge1-\delta/2$ by the polynomial bound and (4). Thus $J_\nu$ converges normally and is bounded uniformly there by (5). For the untwisted series each factor at 1 is positive, using (2) for the local logarithm, hence $J_1(1)>0$. This proves the positive residue assertion, with $C_\pi(S)$ the residue of (18) at 1 for the unit modulus, and with the analogous definition for the other family.

For clarity suppose $B$ has no nontrivial self-twist when the modulus is allowed to vary. For the unit modulus alone this is unnecessary. The estimate (16) holds with $Q=3+N\mathfrak q$, also with imprimitive deletion, since it used only the polynomial conductor bound, the log norm of omitted places and the good Euler product. Move the smoothed Mellin contour to $1-\delta/2$ with transition parameter $\Delta=X^{-\lambda}$. By (16)–(18) and integration by parts this gives an error
$$
                    O(Q^C X^{1-\delta/2}\Delta^{-J})
$$
for fixed $C$ and sufficiently large fixed $J$. Choose $\lambda>0$ and then $\theta'>0$ sufficiently small so that this is $O(X^{1-\lambda})$ for $N\mathfrak q\le X^{\theta'}$. The only pole crossed is for the trivial character, and its residue is
$$
 C_\pi(S,\mathfrak q)=C_\pi(S)
    \prod_{v\mid\mathfrak q,\ v\notin S}
      \left(\sum_{j\ge0}|b(v^j)|^2(Nv)^{-j}\right)^{-1}.
$$
This is bounded above uniformly. Ray orthogonality, positivity for a fixed ray class and the two smooth cutoffs therefore give
$$
 \sum_{\substack{N\mathfrak a\le X,\ (\mathfrak a,S)=1\\
                 [\mathfrak a]_{\mathfrak q}=c}} |b(\mathfrak a)|^2
      = \frac{C_\pi(S,\mathfrak q)}{h_F(\mathfrak q)}X+O(X^{1-\lambda}).
$$
The main term dominates even uniformly after decreasing $\theta'$, since $h_F(\mathfrak q)\ll_F N\mathfrak q$ and the individual factors removed are bounded with limit 1 by (4). This completes Theorem 2.

## 8. A limitation for the absolute first moment

If the harmonic mean of $(|a|-1)^2$ tends to zero in the persistent case, (6) also forces the harmonic mean of $|z^3-1|$ to tend to zero. Indeed $\mathbb E|a|^4=2$ transfers to harmonic weights by partial summation. The difference $||a|^3-1|$ then has vanishing harmonic mean by Cauchy–Schwarz. Since $\Re z^3$ has harmonic mean 1, the nonnegative $|z|^3-\Re z^3$ has vanishing mean, and taking out the phase or using $|z^3-1|\le||z|^3-1|+\sqrt{2|z|^3(|z|^3-\Re z^3)}$ proves the claim. Thus the projective polynomial would concentrate at the single class of roots $1,i,-i$ up to common scaling. Any missing fourth moment would escape to large roots. The positive-density theorem by itself does not exclude this alternative or prove a general sixth moment estimate.
