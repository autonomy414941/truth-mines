# Hyperplane sections, Yun's ideal zeta function, and the two leading masses in every degree

w-4b26, 2026-12-27. Paper calculation with a verified local lifting lemma, numerical tests and independent finite ring enumeration. This gives two evaluations attached to one family of orders. It does not identify the ratio with the size of Sha.

Let $E/\mathbb Q$ be an elliptic curve, $d=m+1\ge2$, $V=H^0(E,\mathcal O(d[O]))$. The projective space of degree d divisors in this linear system has dimension m. A squarefree rational section y defines a degree d étale algebra $K_y$ of the divisor. At good p use the order $R_y$ of its closure cut out by the primitive section in the smooth model. It is finite flat (the special fiber is an effective Cartier divisor of degree d) and Gorenstein. Put
$$ J_{y,p}(t)=\sum_{I\triangleleft R_y,\ [R_y:I]<\infty}[R_y:I]^{-t},\qquad Y=p^{-t}. $$
This is Yun's local series by [Yun, arXiv:1303.2420](https://arxiv.org/abs/1303.2420), Remark 2.4. In degree 2 it is the quadratic-order version of the generalized Dirichlet series, with an extra zeta factor. Degree 3 also relates to [Deng–Espinosa, arXiv:2608.22431](https://arxiv.org/abs/2608.22431), especially Sections 6 and 10. Our average is over an elliptic linear system of arbitrary degree.

## A local Hilbert scheme calculation

Write $q=1/p,\ h=\#E(\mathbb F_p),\ c=h/p,\ a=a_p/p=1+q-c$. Let $\bar J_d$ be the average over primitive sections with projective probability measure. Then the exact answer is
$$ (1-q^d)\bar J_d(t)=\frac{1-q}{c}[z^d]\prod_{j\ge0}
\frac{1-a zY^j + q z^2 Y^{2j}}{(1-zY^j)(1-q zY^j)}. \tag{1}$$
For the proof, an ideal of colength n corresponds to a finite subscheme Z of the arithmetic surface contained in the section, of length n over $\mathbb Z_p$. If the reduction of the ideal is zero in $R_y/pR_y$, pull out p, contributing the geometric factor $1/(1-Y^d)$. Otherwise $Z\bmod p$ has length $k<d$. The map from the free module of sections to their restriction on Z is onto. Indeed on the reduced base this follows from $H^1$ vanishing in degree $d-k>0$, and Nakayama gives the lift. Hence the probability that a primitive section contains Z is
$$p^{-n}\frac{1-q^{d-k}}{1-q^d}.$$

Here is the count of Z. Let $D_i$ be the divisors on the special fiber defined by the reductions of $\mathcal I_Z:p^{i-1}$; their lengths $k_i$ decrease weakly from $k_1=k$ to zero and sum to n. For a given chain $D_1\ge D_2\ge\cdots$ there are $p^{n-k}$ lifts. To prove this work locally at each point. If $J=I:p$ is fixed and $f\in J$ lifts a local equation for the prescribed $D_1$, all possible I are
$$ I=(f+p x)+pJ,\qquad x\in (J:p)/J.$$
Indeed $f$ is regular modulo p, so the displayed ideals have colon J. Subtract a lift of the given generator to recover any such ideal. Equality is equivalent to equality of the x classes. The number of choices is the size of the kernel of p on the finite quotient by J, equal to the size of its cokernel. Over all points this is $p^{k_2}$. Iterate. Scratch15/Flags.lean checks this equivalence with the actual ideal colon, over an abstract commutative ring with p regular and f regular modulo p. The argument applies also at nonrational closed points.

An effective divisor of degree $i>0$ on the special fiber can be chosen in $h(p^i-1)/(p-1)$ ways, by the degree i Picard variety and Riemann–Roch. Put $A_0=1$, $A_i=c(1-q^i)/(1-q)$ for $i>0$. The successive differences $D_j-D_{j+1}$ give factors $A_{k_j-k_{j+1}}Y^{j(k_j-k_{j+1})}$. The primitive probability contributes $1-q^{d-k}=(1-q)A_{d-k}/c$. Including the possible initial layers of length d is precisely the factor $1/(1-Y^d)$: in an unrestricted sequence of differences of total degree d one can translate all indices by the first occupied index. This gives (1) by $\sum A_i z^i=(1-az+qz^2)/((1-z)(1-qz))$.

Set $N_d=(1-q^d)\bar J_d\prod_{j=1}^d(1-Y^j)$. Comparing (1) with its shift $z\mapsto Yz$ gives
$$ N_1=1-q,\qquad N_{j+1}=(1+q-aY^j)N_j-q(1-Y^j)(1-Y^{j-1})N_{j-1}\quad(j\ge1),$$
where $N_0$ drops out. In particular
$$ N_d(1)=(1-q)c^m.$$
For d=3,
$$N_3=(1-q)(1+q+q^2+(q-a(1+q))(Y+Y^2)+(a^2-q)Y^3).$$

## One global family and its split evaluation

Choose a rational basis giving the good integral lattices outside a finite set S containing the bad primes. At each place of S and at infinity restrict to distinct split divisors and use the map
$$
\alpha:E^m\longrightarrow\mathbf P(V),\quad (P_1,\ldots,P_m)\longmapsto
 [P_1]+\cdots+[P_m]+[-\textstyle\sum P_i].
$$
On this set the fibers have size $d!$. Use the absolute Jacobian $j_v$ with respect to the product of a rational minimal invariant differential and the projective coordinate form evaluated on a primitive representative (unit length in a chosen Euclidean norm at infinity). More explicitly on a chart this latter form is $|\sum_i(-1)^i y_i\,dy_0\wedge\cdots\widehat{dy_i}\cdots\wedge dy_m|_v$. Thus the projective primitive cone measure at p is $1-p^{-1}$ times this gauge, and radial integration of primitive vectors modulo sign at infinity gives this gauge at the logarithmic pole. Introduce continuous cutoffs $0\le b_v\le1$ compactly supported in this distinct split set, increasing to 1 there. Use $b_v/j_v$ on it, zero elsewhere.

For primitive integral representatives modulo sign, consider
$$
Z_d(t,u)=\sum_y \|y\|^{-d-u}\frac{b_\infty}{j_\infty}
\prod_{p\in S}\left(\frac{b_p}{j_p}\zeta_p(t)^d\right)
\frac{\prod_{p\notin S} J_{y,p}(t)}{\zeta(t)}.
$$
This expression is used with separate operations on the summands and on the residue. No common meromorphic continuation near $(0,0)$ is assumed. It converges absolutely for real $u>0$ and t sufficiently large: all ideals are sublattices of a rank d free module, giving a bound by $\prod_{i=0}^{d-1}\zeta(t-i)$.

Continue each **summand** to $t=0$. The finite Euler factors there are obtained by multiplying $\zeta_{K_y}(t)/\zeta(t)$ by a finite product of corrections, polynomial by Yun Theorem 2.5. At S we used split maximal factors apart from the metric. Since all fields in $K_y$ are totally real, the value vanishes unless $K_y=\mathbb Q^d$. For a split divisor at good p, the polynomial at $Y=1$ is $[\mathbb Z_p^d:R_y]$. To see this, Yun Theorem 2.5(2) counts stable lattices modulo coordinatewise valuation shifts. Split the order by the distinct points of the reduction; each part is monogenic using a smooth local parameter, with roots $a_i\in\mathbb Z_p$. After coordinate shifts a lattice has upper triangular basis with diagonal 1 and off-diagonal entries in representatives of $\mathbb Q_p/\mathbb Z_p$. Stability under the diagonal matrix of the roots requires its conjugate by the basis to be integral. In order of increasing diagonal distance, each new entry requires $(a_i-a_j)x_{ij}$ plus a known constant to be integral, with exactly $|a_i-a_j|_p^{-1}$ choices. Their product is the index by Vandermonde. The same product is $j_p^{-1}$: in symmetric product coordinates the Jacobian of the elementary symmetric functions is the Vandermonde, and passing to the fiber of addition loses a unit by smoothness, using the last point for the sum coordinate and the integral projective bundle over the Picard scheme. This also handles collisions modulo p and primes dividing $d!$.

For a rational split divisor $\prod_v j_v=\|y\|^{-d}$ by the product formula (scaling the real representative contributes the displayed power). Thus after removing cutoffs the termwise specialization is
$$
S_d(u)=\frac{(-1/2)^m}{d!}
\sum_{\substack{P_i\in E(\mathbb Q),\ \sum_{i=1}^d P_i=O\\ P_i\ {\rm pairwise\ distinct}}}
\|y(P)\|^{-u}.
$$
The height $\log\|y(P)\|$ differs by $O(1)$ from $\sum_i \hat h(P_i)$ since the hyperplane of divisors containing O pulls back to the sum of the coordinate O divisors. The sum is absolutely convergent for $u>0$, justifying cutoff removal **after** specialization. For positive algebraic rank r, torsion size T, and regulator in the twice-canonical convention, it follows that
$$
\lim_{u\downarrow0}u^{rm/2} S_d(u)
=\frac{(-1/2)^m}{d!}\left(\frac{T}{\sqrt{\mathrm{Reg}}}\right)^m
 d^{-r/2}(2\pi)^{rm/2}. \tag{2}
$$
The sum constraint gives the matrix $I_m+\mathbf 1\mathbf 1^t$ of determinant d and the equal-point diagonals have lower rank. On a locally soluble but nontrivial torsor with a rational linear system of degree d this split specialization is zero.

## The other order

First take $\lim_{u\downarrow0}u Z_d(t,u)$ at t sufficiently large. This is ordinary primitive lattice averaging: truncate the ideal indices, giving finite congruence conditions since an index n ideal contains n times the ring, use radial integration and then the uniform sublattice bound. For each finite truncated problem at a good prime, the ideal numbers depend on the divisor over a finite residue ring, including for nonsquarefree reduction. Remove the cutoffs here by local change of variables. The real factor is $\Omega^m/d!$, for $\Omega=\int_{E(\mathbb R)}|\omega|$. At $p\in S$ put $c=c_p(1-a_p/p+\epsilon_p/p)$ where $c_p$ is the Tamagawa number and $\epsilon_p$ is the good reduction indicator. This c is the local gauge volume. The replacement for $N_d$ at these primes is
$$N_d^S=(1-q)\frac{c^m}{d!}\prod_{j=1}^d\frac{1-Y^j}{1-Y},$$
again with value $(1-q)c^m$ at 1. The resulting mass is
$$M_d(t)=\frac{\Omega^m}{d!}\prod_{j=2}^d\zeta(jt)\prod_p N_{d,p}.$$

For the continuation, uniformly on $|Y|\le1$ at large good p, the recurrence gives
$$ N_d=\prod_{j=1}^m(1-aY^j+qY^{2j})
\left(1+q\left(\sum_{k=1}^{m-1}Y^k-\sum_{k=m+1}^{2m} Y^k\right)+O_d(q^{3/2})\right).$$
Indeed the discrepancy in the step $j\to j+1$ from just multiplying by the jth factor is $q(1-Y^j)(Y^j+Y^{j-1})+O_d(q^{3/2})$ using Hasse, and the initial term is $1-q$. Hence
$$M_d(t)=\frac{\Omega^m}{d!}
\frac{\prod_{j=2}^d\zeta(jt)}{\prod_{j=1}^m L(E,1+jt)}
\frac{\prod_{k=1}^{m-1}\zeta(1+kt)}{\prod_{k=m+1}^{2m}\zeta(1+kt)} U(t).$$
The remaining Euler product is normally convergent near t=0 by the same estimate with a sufficiently small loss in the exponent for $\Re t<0$ (fixed d). At $Y=1$ the zeta correction has local value $1-q$, so $U(0)=(\prod c_p)^m$. With analytic rank r and $C=L^{(r)}(E,1)/r!$ this gives
$$
\lim_{t\downarrow0}t^{rm-1} M_d(t)=
\frac{(-1/2)^m}{d!}\left(\frac{\Omega\prod c_p}{C}\right)^m
\frac{(2m)!}{m!(m-1)!(m!)^r}.\tag{3}
$$

Under positive rank equality let $B_d$ and $A_d$ be (2) and (3). Then
$$
\frac{B_d^2}{A_d}\frac{(-2)^m d! d^r}{(2\pi)^{rm}}
\frac{(2m)!}{m!(m-1)!(m!)^r}
=\left(\frac{C T^2}{\Omega\mathrm{Reg}\prod c_p}\right)^m.
$$
Proving this is $\#\mathrm{Sha}^m$ is the unsolved normalization problem. The use of actual orders is essential in (2). Replacing every unramified Euler factor by the maximal algebra factor without the collision index loses the cancellation of the height of degree d. The different t and u pole orders also preclude a direct interchange of evaluations.

## Checks

Flags.lean and Degree.lean check the lifting bijection and the algebra of the normalized recurrence. hilb15.py enumerates ideals by triangular bases over 92,700 projective line tests including 2 and mixed splitting, for 29 combinations of curves, primes and lengths. qflag15.py compares (1), the recurrence and the flag sum through degree 11 and checks the leading expansion symbolically through degree 15. yun15.py tests the split local value, including triple collisions, against ideal enumeration. mass15.gp tests the constants at degrees 2, 3, 6 with a finite correction product. It uses tentative bases and the analytic estimate of Sha. The rank-zero run only checks the analytic normalization and does not test (2).
