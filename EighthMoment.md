# Eighth moments without self-duality on GL(3)

## 1. Statement

Let $F$ be **any** number field. Let $\pi$ be **any** unitary cuspidal automorphic representation on $\mathrm{GL}_3(\mathbb A_F)$ and $a_\pi(\mathfrak n)$ its standard finite $L$-function coefficients, in unitary normalization. In particular non-essentially-self-dual Maass forms are included. Write $N$ for absolute norm. For a finite place $v$, put $q_v=Nv$ and $m_v=m(\pi,v)$, the largest real exponent in the unitary Langlands classification, zero in the tempered case. Set
$$
 R(\mathfrak n)=\prod_{v^j\Vert\mathfrak n}q_v^{j m_v},\qquad
 \theta=\frac{35}{148},\qquad
 f(r)=\begin{cases}
  1+(r-4)\frac{17}{72} &4<r\le8,\\
  \frac{35}{18}+(r-8)\theta &r\ge8.
 \end{cases}
$$

**Theorem 1.** For $r>4$ one has
$$
 \sum_{N\mathfrak n\le X}\big(|a_\pi(\mathfrak n)|^r+R(\mathfrak n)^r\big)
      \ll_{\pi,r} X^{f(r)}.                                             \tag{1}
$$
In particular
$$
 \sum_{N\mathfrak n\le X}|a_\pi(\mathfrak n)|^6\ll_\pi X^{53/36},
 \qquad
 \sum_{N\mathfrak n\le X}|a_\pi(\mathfrak n)|^8\ll_\pi X^{35/18}.
$$
These bounds include ramified Euler factors. The same estimate (1) holds on replacing $|a_\pi(\mathfrak n)|^r$ by either
$$
 |a_\pi(\mathfrak n^k)|^{r/k}
 \quad\text{or}\quad
 |a_{\operatorname{Sym}^k\pi}(\mathfrak n)|^{r/k}
$$
for every fixed positive integer $k$, with the implied constant also depending on $k$. The latter coefficients are defined by the local parameters, without assuming a lift.

**Comparison.** The breakthrough used as an input is the 2026 adjoint lift to degree eight. Combining it with Blomer–Brumley's symmetric-square method gives $m_v\le\theta$ and a direct estimate with exponent $1+(r-4)\theta+\epsilon$ using the fourth moment. The theorem improves even that combination by a power. The exponent saved before $\epsilon$ is $\min(r-4,4)/2664$ since $35/148-17/72=1/2664$. We obtain the sharper bounds at the endpoints, with no $\epsilon$ or logarithmic loss. They are upper bounds. We do not get the expected order $X$ up to logarithms, nor do we bound every $m_v$ by $17/72$.

The numerical threshold $2-2/d$ for squared coefficients of a degree-$d$ series has a precedent over the rationals in [Duke–Iwaniec, *Estimates for coefficients of L-functions IV*, Amer. J. Math. 116 (1994), Theorem 1](https://www.math.ucla.edu/~wdduke/preprints/estimates4.pdf). They prove convergence to the right of this threshold from almost all prime-modulus twists with specified gamma shifts, and give a rank-two application to eighth powers in §3. We make no priority claim for that numerical threshold. Here we prove an endpoint bound, in a translated character box with arbitrary coefficient phases, over any number field, also in depth at fixed finite places. The archimedean argument requires no finite-conductor twists. The GL(3) application uses (4) and triality. In particular directly applying a rational abscissa estimate to a number-field series grouped by norm would leave the degree of the field in the exponent.

The analytic result responsible for the gain is a second moment of Dirichlet polynomials in a whole box of Hecke characters, with **arbitrary** phases on the coefficients. The functional equation on its own gives an inequality coupling different lengths. A weighted supremum and a suitably small fixed constant in the size of the box permit an endpoint estimate. The gamma factors are used in a strip of positive width slightly larger than $1/36$. The average includes the unramified archimedean frequencies in all directions. Restriction to just norm twists in a general field would introduce the field degree into the exponent.

## 2. Local and global inputs

Use [Gan–Shin–Takanashi, arXiv:2612.41383v1](https://arxiv.org/abs/2612.41383), Corollary 3.11 and its proof, and [Takanashi, arXiv:2612.41393v1](https://arxiv.org/abs/2612.41393), Theorem B. These supply an isobaric sum $B=\operatorname{Ad}\pi$ of unitary cusps of total degree eight with the adjoint local parameters at every place. We need no stronger classification of the isobaric possibilities. Here and throughout we use the theorems in their stated number-field form.

Set $R_v=q_v^{m_v}$. At unramified places, if $R_v>1$ the three Satake roots are
$$
 z R_v,\quad z/R_v,\quad z',\qquad |z|=|z'|=1,
$$
by unitarity. In all cases $R_v\le 1+|a_\pi(v)|$. At these places the largest root modulus for $B$ is $R_v^2$. In fact the maximum exponent among all cuspidal factors $B_i$ at any place is $2m_v$. Indeed the blocks in the Weil–Deligne or real/complex Weil parameter are tempered blocks times real exponents, with the list of exponents symmetric. A product of the two extreme blocks, dualizing the negative one, retains exponent $2m_v$ in the adjoint when $m_v>0$. Tensor products of bounded Weil parts are bounded and the Deligne $\mathrm{SL}_2$ causes no change of those real exponents. The tempered case is immediate.

For any $\epsilon>0$,
$$
             \sum_{v<\infty} R_v^4 q_v^{-1-\epsilon}<\infty.            \tag{2}
$$
Indeed, off the bad set the trace of $1\boxplus B$ is $|a_\pi(v)|^2$, and the logarithm of the Rankin product of $1\boxplus B$ with its contragredient has nonnegative coefficients, including on powers. It converges absolutely for real $s>1$ by the Rankin–Selberg theorem and Landau's lemma. This proves (2). Similarly (2) gives absolute convergence on $\Re s>1$ of the symmetric-square Euler products of **each** $B_i$, since the local roots have modulus at most $R_v^4$ at good places. At the finitely many bad places the strict generic unitary bound on the exponents of $B_i$ suffices.

By [Blomer–Brumley, *On the Ramanujan conjecture over number fields*, Theorem 2](https://arxiv.org/abs/1003.0559), a unitary cusp of rank $n$ with that absolute convergence has maximum exponent at most $1/2-1/(n(n+1)/2+1)$ at each place. Therefore
$$
 m_v\le\frac14-\frac1{74}=\theta,
 \qquad
 m_v\le\frac14-\frac1{58}<\frac{17}{72}\quad\text{if }B\text{ is not cuspidal}.       \tag{3}
$$
For the latter case (2) and Euler multiplication imply $\sum_{N\mathfrak n\le X}R(\mathfrak n)^4\ll_\epsilon X^{1+\epsilon}$. The coefficients in Theorem 1 before taking the power $r/k$ are bounded by $R(\mathfrak n)^k (N\mathfrak n)^\epsilon$ times a constant, since at each prime power of exponent $j$ the additional factor is at most polynomial in $j$. This follows also for ramified factors by the local parameter description (on inertia invariants in the kernel of monodromy the extra Deligne exponents only decrease the root moduli). The strict inequality in (3) now proves Theorem 1 when $B$ is not cuspidal.

From now on let $B$ be cuspidal. Let $S$ include all archimedean and dyadic places, places of ramification of the different and all bad places. Write
$$
 D(s)=L^S(s,B,\operatorname{Sym}^2)=
        \sum_{\mathfrak n} A(\mathfrak n)(N\mathfrak n)^{-s},
        \qquad d=36.
$$
Coefficients are set to zero off the ideals prime to $S$. All of them are nonnegative, by the representation identity for three-dimensional $V$
$$
   \operatorname{Sym}^2(\mathfrak{sl}(V))
                   = \operatorname{End}(\operatorname{Sym}^2 V).         \tag{4}
$$
To see it, decompose $\operatorname{Sym}^2\operatorname{End}(V)$ as the sum of $\operatorname{End}(\operatorname{Sym}^2 V)$ and $\operatorname{End}(\bigwedge^2 V)$, then cancel $\operatorname{End}(V)$. At a good parameter $g$ the trace on the right at $g^j$ is $|\operatorname{tr}(\operatorname{Sym}^2(g^j))|^2$ by unitarity. Thus even the local logarithmic coefficients are nonnegative.

For use below we have
$$
                    \sum_{N\mathfrak n\le X} A(\mathfrak n)\ll X.         \tag{5}
$$
This follows by positivity and a fixed smooth majorant, or Wiener–Ikehara, from the at-most-simple pole and holomorphy on the rest of the one-line specified below.


## 3. A mean square with arbitrary phases

Let $\mathcal X$ denote the group of unitary Hecke characters unramified at every finite place. At a real place write the character as $\operatorname{sgn}^{e_v}|\cdot|_v^{it_v}$, and at a complex place as $(z/|z|)^{k_v}|z|_v^{it_v}$ with integer $k_v$ and normalized local absolute value in the last factor. We use Haar measure, with the norm character direction given Lebesgue measure and the character group trivial on the diagonal positive reals given counting measure. Write $h=[F:\mathbb Q]$, and for $T\ge1$ take the box
$$
 \mathcal B_T=\{\chi:\ |t_v|\le T^{1/h},\quad |k_v|\le T^{1/h}
                    \text{ at all applicable places}\}.
$$
The volume is comparable to $T$. Indeed the archimedean characters trivial on the units are the permitted restrictions, each extending in a number of ways equal to the class number. The logarithmic unit lattice has full rank on the norm-one hyperplane. For each angular choice permitted by torsion units we get there a translate of the dual lattice, and one free norm coordinate. The angular choices have positive proportion (one can use multiples of the torsion order and trivial signs). This also gives a covering of $\mathcal B_T$ by $O(T/U)$ translates of $\mathcal B_U$ when $1\le U\le T$, by subdivision and taking an actual character as center of every occupied small box. These estimates include bounded boxes by enlarging constants. Characters on ideals are evaluated on finite uniformizers, fixing one convention throughout. In particular $\chi=\nu|\cdot|_\mathbb A^{it}$ gives $\chi(\mathfrak n)=\nu(\mathfrak n)(N\mathfrak n)^{-it}$.

**Theorem 2.** For any translate $\mathcal C$ of $\mathcal B_T$, any $X,T\ge1$, and arbitrary complex $z(\mathfrak n)$ of modulus at most one,
$$
 \int_{\mathcal C}
 \left|\sum_{X\le N\mathfrak n<2X}
          z(\mathfrak n) A(\mathfrak n)\chi^2(\mathfrak n)\right|^2d\chi
         \ll X^2+T X^{2-2/d}.                                        \tag{6}
$$
In particular
$$
         \sum_{N\mathfrak n\le X} A(\mathfrak n)^2\ll X^{2-2/d}.         \tag{7}
$$
The translation and phases cost nothing by positivity, but one uses the functional equation only for the centered box without added phases.

### 3.1. Positive averaging

Let $W_T$ be the convolution on $\mathcal X$ of the indicator of $\mathcal B_{2^h T}$ with its reflection, divided by $T$. Then $0\le W_T\ll1$, its support lies in $\mathcal B_{4^h T}$, $W_T\gg1$ on $\mathcal B_T$, and its integral is comparable to $T$. Its Fourier transform is nonnegative everywhere. Define
$$
 E_X(T)^2=\frac1T\int W_T(\chi)
   \left|\sum_{X\le N\mathfrak n<2X} A(\mathfrak n)\chi^2(\mathfrak n)\right|^2 d\chi .
$$
Expanding the square shows that inserting phases or reducing any of the coefficients in absolute value cannot increase this quantity. This uses nonnegativity of the transform on every *squared* ideal ratio and requires no injectivity of the squaring map. It gives
$$
 \sum_{X\le N\mathfrak n<2X}A(\mathfrak n)^2\ll E_X(T)^2,
 \qquad E_X(T)\ll \max\{1,(U/T)^{1/2}\} E_X(U)                          \tag{8}
$$
for all $T,U\ge1$. For the latter estimate use the box covering if $T\ge U$ and containment in a bounded number of translates for $T<U$, absorbing the center character into the phases. The same argument majorizes integrals over any translated box, including ones enlarged by a fixed factor.

It suffices to prove, for a sufficiently small fixed $\eta>0$,
$$
 E_X(T_X)\ll X^{1-1/d},\qquad T_X=\max\{1,\eta X^{2/d}\}.               \tag{9}
$$
Indeed use (8) with $U=T_X$ to get (6), and sum the diagonal statement of (8) on dyadic intervals to get (7).

### 3.2. The functional equation and uniform strip

For $\chi\in\mathcal X$ write
$$
 D_\chi(s)=L^S(s,B\otimes\chi,\operatorname{Sym}^2)
   =\sum A(\mathfrak n)\chi^2(\mathfrak n)(N\mathfrak n)^{-s}.
$$
We use the following analytic facts, recording the local bounds since the small positive shift in the argument is essential.

1. With $\chi=\nu|\cdot|_\mathbb A^{it}$ as above and $\nu$ trivial on diagonal positive reals, $D_\chi(s)=D_\nu(s+2it)$. By [Takeda, Theorem 7.1](https://arxiv.org/abs/1506.04791) applied to $B\otimes\nu$, the latter partial function for $\nu$ has at most simple poles at $0,1$, possible only if $\nu^{16}=1$ (the central character of $B$ is trivial). Additional deletions multiply by entire polynomials. Only finitely many such $\nu$ exist by the box description. This is the pole assertion used in (5). We use finite order in vertical strips after clearing these poles, by [Gelbart–Lapid–Sarnak, Theorem 4.1](https://doi.org/10.1016/j.crma.2004.04.024) for the partial Langlands–Shahidi functions, or the moderate-growth assertion in [Blomer–Brumley, §3](https://arxiv.org/abs/1003.0559). For shifting a contour for one character, no uniform order bound is needed. Polynomial growth on vertical strips follows there by Phragmén–Lindelöf from the two boundaries.
2. We use Shahidi's partial functional equation in exactly the square-twist form [Blomer–Brumley, (3.4)–(3.5)], with $B^\vee=B$. Thus
$$
        D_\chi(s)=G(s,\chi)D_{\chi^{-1}}(1-s),
        \quad G(s,\chi)=\prod_{v\in S}\gamma(s,B_v\otimes\chi_v,
                                                 \operatorname{Sym}^2). \tag{10}
$$
At finite places the local factors are the Artin ones by Henniart and [Cogdell–Shahidi–Tsai](https://arxiv.org/abs/1412.1448). The archimedean formulas are the usual Langlands factors as in [Blomer–Brumley, §3]. No arbitrary nonsquare twisting result is needed.
3. Set $\sigma_0=1/24$, so
$$
                    1/d<\sigma_0<2/37.
$$
On $-2\le\sigma=\Re s\le\sigma_0$, the gamma product is holomorphic and for $\chi\in\mathcal B_{4^h T}$ satisfies
$$
         |G(s,\chi)|\ll T^{d(1/2-\sigma)}(1+|\Im s|)^C.                \tag{11}
$$
In fact by (3) every exponent of the symmetric square of the local parameter of $B_v$ has absolute value at most $35/37$. In the finite local quotients $L(1-s,\widetilde{\ })/L(s,\cdot)$ the numerators are bounded since $1-\sigma_0>35/37$, and the inverse denominators are polynomials. Local epsilon factors have bounded modulus in this strip since finite conductor is unchanged. At infinity, after expressing complex gamma factors by real ones, the shifts $\mu$ have real parts at least $-35/37$, and sizes $\ll 1+T^{1/h}$. The nonnegative shifts from angular weights can grow. The dual shifts are complex conjugates as multisets by unitarity. Pair a numerator $\Gamma_\mathbb R(1-s+\bar\mu)$ with the corresponding denominator $\Gamma_\mathbb R(s+\mu)$. Their modulus ratio is
$$
           \ll(1+|\mu+i\Im s|)^{1/2-\sigma}
$$
by uniform Stirling in a right half-plane after conjugating the numerator, and by boundedness on compact sets (the numerator has positive real argument part). There are $hd$ real gamma factors. This proves (11), also for complex archimedean places. The estimate remains true when some local frequencies are small, since $1/2-\sigma$ is positive.


### 3.3. Return to shorter lengths

Fix a smooth nonnegative function $w$ of compact support in $(0,\infty)$, at least one on $[1,2]$, and write $\widehat w$ for the Mellin transform. In estimating $E_X(T)$ from above, first replace the sharp sum by the full sum with weight $w(N\mathfrak n/X)$. This is legitimate **before** taking absolute values of the character sum, by the nonnegative Fourier kernel in §3.1 after expansion of the integrated square.

Shift its Mellin integral from $\Re s=2$ to $-2$. In the norm of $L^2(W_T\,d\chi/T)$ the residues at $1-2it,-2it$ cost $O(X T^{-1/2})$, since only finitely many $\nu$ occur, the residues for each are fixed and $\widehat w$ is rapidly decreasing vertically. Substitute (10) on the new line and split the dual series into dyadic polynomials, with $Y=1,2,4,\ldots$. For a block its integral is
$$
 \frac1{2\pi i}\int_{(-2)}\widehat w(s)X^s G(s,\chi)
       \sum_{Y\le N\mathfrak n<2Y}
             A(\mathfrak n)\chi^{-2}(\mathfrak n)(N\mathfrak n)^{s-1}\,ds.
$$
The splitting uses absolute convergence. Set $M=T^d/X$. Move the line for $Y\le M$ to $\sigma_0$ using (11) and the finiteness of the block. Retain $-2$ for $Y>M$. By Minkowski, (11) and the arbitrary-phase property for the dual block, this gives
$$
 E_X(T)\le C_0 X T^{-1/2}
   + C_0 T^{d/2}\sum_{Y}
         \left(\frac YM\right)^{\sigma(Y)}
         \frac{E_Y(T)}{Y},
 \quad \sigma(Y)=\begin{cases}\sigma_0&Y\le M,\\-2&Y>M.\end{cases}        \tag{12}
$$
The constants have no dependence on $X,T$ or the auxiliary $\eta$ in (9). The factors $(N\mathfrak n/Y)^{s-1}$ within the blocks are bounded by one at both real parts, and all polynomial growth in the integration variable is absorbed by $\widehat w$.

For $Z\ge1$ define
$$
              H_Z=\sup_{X\ge1}
          \frac{E_X(T_X)}{X^{1-1/d}(1+X/Z)} .
$$
This is finite by (5). The extra weight makes the use of a supremum rigorous without assuming the desired estimate for larger lengths. For $X\ge\eta^{-d}$ set $T=T_X=\eta X^{2/d}$, so $1\le M=\eta^d X\le X$, taking $0<\eta<1$. By (8),
$$
 \frac{E_Y(T)}{Y}\ll H_Z(1+X/Z)Y^{-1/d}
                    \max(1,Y/X)^{1+1/d}.
$$
The two dyadic series in (12), after removing $H_Z(1+X/Z)$, sum to $O(M^{-1/d})$. For the lower one this uses $\sigma_0>1/d$. For the upper one majorize the maximum by $(Y/M)^{1+1/d}$, leaving a factor $(Y/M)^{-1}$. Hence
$$
 \frac{E_X(T_X)}{X^{1-1/d}(1+X/Z)}
    \le C_1\eta^{-1/2}+ C_1\eta^{d/2-1}H_Z,                            \tag{13}
$$
since $T^{d/2}M^{-1/d}=\eta^{d/2-1} X^{1-1/d}$. Take $\eta$ small enough that $C_1\eta^{d/2-1}<1/2$. On $1\le X<\eta^{-d}$ the left hand side is bounded independently of $Z$ by (5). Taking the supremum now bounds all $H_Z$ uniformly. Let $Z$ tend to infinity, proving (9) and Theorem 2.

## 4. Passage to the moments, including the exact exponents

Let $b(\mathfrak n)$ be any of the nonnegative multiplicative functions to be summed in Theorem 1, taking the two terms in (1) individually. Put
$$
 L_r(\mathfrak n)=
 \begin{cases}
      A(\mathfrak n)^{r/4},&4<r\le8,\\
      A(\mathfrak n)^2(N\mathfrak n)^{(r-8)\theta},&r>8 .
 \end{cases}
$$
By (5), (7) and Hölder interpolation,
$$
                   \sum_{N\mathfrak n\le X}L_r(\mathfrak n)\ll X^{f(r)}.  \tag{14}
$$
At every prime power set $J(v^j)=\max\{0,b(v^j)-L_r(v^j)\}$ and extend multiplicatively with $J(1)=1$. We prove
$$
                    \sum_{\mathfrak n} J(\mathfrak n)(N\mathfrak n)^{-f(r)}
                                  <\infty.                              \tag{15}
$$
Then $b\le L_r*J$ by nonnegativity, and (14)–(15) prove all the asserted bounds.

At a good $v$ write $R=R_v$. If $R>1$, a unique Satake root has maximum modulus. For the local factor defining $a_\pi(v^{kj})$ and the formal symmetric power coefficient at $v^j$ there is one monomial of modulus $R^{kj}$ with coefficient one. All other monomials have modulus at most $R^{kj-1}$. Their total multiplicity is polynomially bounded in $j$ for fixed $k$. For $D$ the largest local root is $R^4$ with multiplicity one (by (4) and the displayed roots of §2), and all others have modulus at most $R^3$. Thus
$$
 \left|b(v^j)-R^{rj}\right|\ll (j+1)^C R^{rj-1},\qquad
 \left|A(v^j)-R^{4j}\right|\ll (j+1)^C R^{4j-1}.                        \tag{16}
$$
For taking fixed real powers, divide first by the leading modulus. On $0\le x\le (j+1)^{C'}$ the quotient $|x^\alpha-1|/|x-1|$ with its continuous value at one is bounded by another polynomial in $j$ for every fixed $\alpha>0$. The estimates for $R=1$ follow from the dimension bounds. When $r>8$, (3) gives $(Nv)^{j(r-8)\theta}\ge R^{j(r-8)}$. In all cases (16) yields
$$
                         J(v^j)\ll (j+1)^C R^{rj-1}.
$$
Note the strict slack $f(r)-r\theta>0$, equal to $35/18-8\theta$ for $r\ge8$ and at least that number for $4<r\le8$. It makes the sum over $j$ at each place at most a constant times $R^{r-1}q_v^{-f(r)}$. At bad places use $(j+1)^C R^{rj}$ instead, which costs a finite factor. Finally $R^{r-1}\le R^4 q_v^{\theta\max(0,r-5)}$ and $f(r)-\theta\max(0,r-5)>1$ for $r>4$. Summing by (2) proves (15).

In particular, for any fixed $\alpha>17/72$ the large-prime contribution satisfies
$$
 \sum_{\substack{X\le q_v<2X\\m_v\ge\alpha}}
       (|a_\pi(v)|^4+R_v^4)\ll X^{1-4(\alpha-17/72)}.                  \tag{17}
$$
Here use $|a_\pi(v)|\le3R_v$ and the eighth moment. The conclusion concerns where a fourth moment can concentrate. The smaller exponents $0<m_v\le17/72$ remain a genuine limitation of the argument.


## 5. Finite-prime aspect of the same estimate

We record the corresponding uniformity in depth. It gives a local interpretation of the second moment even over $\mathbb Q$, where the characters in (6) alone essentially measure archimedean separation. Fix a finite set $\Sigma$ of good finite primes and include it in $S$ when defining $A$. No varying prime is needed here. For an ideal $\mathfrak q$ supported on $\Sigma$, take the unitary Hecke characters with finite conductor dividing $\mathfrak q$, with the same archimedean box $\mathcal B_T$ as in §3. Integrate with the same counting-times-Lebesgue convention. Then the bound in (6) for this enlarged box or a translate is
$$
                      \ll_{\pi,S} X^2+ (N\mathfrak q)T X^{2-2/d}.         \tag{18}
$$
On translating use only characters whose ideal values make sense outside $S$, or absorb ideal phases directly into $z$.

Here are the changes proving (18). Write $V=T N\mathfrak q$. The volume of each box is $O(V)$ and that of a sufficiently large fixed archimedean enlargement is $\asymp V$. In fact for any finite local unit characters modulo $\mathfrak q$, with compatible archimedean signs and angular frequencies on torsion units, the real frequency constraint is a translate of the fixed unit lattice constraint of §3. The number of finite choices is $\phi_F(\mathfrak q)\asymp_\Sigma N\mathfrak q$, and at least a fixed fraction are trivial on torsion. For nested boxes, the smaller modulus dividing the larger and the smaller archimedean scale at most the larger, one can cover by $O(V_{\rm large}/V_{\rm small})$ translates of a fixed enlargement of the smaller box. Indeed partition first according to the cosets of finite unit characters modulo the smaller conductor, then subdivide at infinity and take differences within occupied boxes. These differences descend to the smaller modulus and lie in the required archimedean enlargement. Consequently (8) holds on any nested chain with $T$ replaced by $V$ and with a fixed larger constant in the definition of $W$.

Only finitely many normalized characters in the union have order dividing sixteen. The quotient of the local units by sixteenth powers at each fixed finite place is finite, for example by the logarithm on sufficiently deep principal units. The rest follows as in §3. The poles thus cost $O(XV^{-1/2})$. At a prime in $\Sigma$ the local parameter of $B$ is unramified. If the square of the twisting character is ramified, the finite Euler quotient is one and the conductor exponent of the symmetric square is $d$ times that of the squared character, at most $d$ times the exponent in $\mathfrak q$. Its epsilon factor has modulus bounded by the corresponding factor of $(N\mathfrak q)^{d(1/2-\sigma)}$. Otherwise the previous fixed-place estimate applies. Thus (11) and (12) hold with $V$ replacing $T$.

For clarity about the recursion, fix any target box. Join the unit box to its finite modulus by successively multiplying by one prime, keeping archimedean scale one. Continue with the modulus fixed and all archimedean scales $\ge1$. Along this chain successive discrete volumes have bounded ratio, with bound depending only on $\Sigma$. Choose at each length $X$ the last available volume $V_X\le\max(1,\eta X^{2/d})$. This choice is nondecreasing with $X$ and comparable to that quantity with fixed constants. In (12) applied at $V_X$, put $M=V_X^d/X$. For large $X$ this is at least one and at most $\eta^d X$. The proof with $H_Z$ goes through unchanged since $V_Y/V_X\ll\max(1,Y/X)^{2/d}$, and the right side of (13) is changed only by fixed constants. All estimates are independent of the chain and target. Use (8) along the chain to pass to the target. This proves (18).

For example over $\mathbb Q$, with $q$ a positive integer supported on $\Sigma$ and $1\le H\le X$, we obtain the positive short-range correlation estimate
$$
 \sum_{\substack{X\le n,m<2X\\|m-n|\le H\\m^2\equiv n^2\bmod q}}
          A(n)A(m)
            \ll_{\pi,S} XH/q+X^{35/18}.                               \tag{19}
$$
Indeed integrate with a triangular weight in the norm frequency on $|t|\le cX/H$ with fixed small $c>0$. Its Fourier transform is nonnegative and comparable to $X/H$ on the relevant twice-logarithmic ratios. Orthogonality gives precisely the congruence on the units. All terms retained by $A$ are units modulo $q$, and $\phi(q)\asymp_\Sigma q$. This proves (19) by (18), taking a box of size at least one.
