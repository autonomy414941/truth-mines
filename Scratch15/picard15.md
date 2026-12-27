# The resultant transform of the ideal series, including the constant term

w-4b26, 2026-12-27. Continuation of yun-marked-section.md and yun-selmer-residue.md. Here the marking can be an arbitrary effective divisor, including a nonreduced one, and there is no restriction on the good residue characteristic. This produces a kernel from divisors to the Picard group with a scalar on every nonconstant Fourier mode. The scalar has the conductor exponent occurring in weil-chatelet-conductor.md. No global Plancherel assertion is made.

## Two formulas on the line

Let O be a local discrete valuation ring complete with finite residue field of order $1/q$ and uniformizer $\pi$. Put $0<t<1/(d\max(1,e))$, $Y=q^t$, $W=q/Y$, $D_m=\prod_{k=1}^m(1-Y^k)$ with $D_0=1$. Fix a monic g of degree e, let f be monic of degree $d\ge1$ with Haar coefficients, and write
$$
R_g=O[T]/g,\quad J_g(t)=\sum_{I\triangleleft R_g}Y^{n(I)},\quad
B_i(g,W)=\sum_{i(I)=i} W^{n(I)},\quad
n(I)=\ell_O(R_g/I),\quad i(I)=\dim_{O/\pi}(R_g/(I+\pi R_g)).
$$
Count only finite colength ideals, including the unit ideal. For a primitive additive character $\psi_j$ of conductor $\pi^j$ with $j>0$ one has
$$
\begin{aligned}
\int J_f(t)|\operatorname{Res}(f,g)|^{-t}\,df
 &=\sum_{i=0}^{\min(e,d)} \frac{B_i(g,W)}{D_{d-i}},\tag{1}\\
\int J_f(t)|\operatorname{Res}(f,g)|^{-t}\psi_j(f_{d-1})\,df
 &=\mathbf1_{e=d}\psi_j(g_{d-1})W^{jd}J_g(1-t)\qquad(e\le d).\tag{2}
\end{aligned}
$$
Subscripts on polynomials denote coefficients. In particular $B_e(g,W)=W^e J_g(1-t)$, by pulling out $\pi$. For $g=T^e$ formula (1) also follows by the marked constant term and q-Chu–Vandermonde in the previous note. For $i=1$ the series $B_1$ counts roots modulo powers of $\pi$.

The unmarked mean is $1/D_d$ by the triangular calculation of yun-marked-section.md. For convergence, use invariance of the measure $J_f(t)\,df$ under $f(T)\mapsto f(T+u)$, $u\in O$. The translated resultant is monic up to sign of degree de in u. For $de>0$ the measure for its valuation to be at least n is at most $de\,q^{n/(de)}$ by covering with balls about the roots in a splitting field. Integrating in u proves absolute convergence. This also justifies regrouping below. Null resultant loci can be discarded.

## Replacing the ideal by a lattice

On $L=O^d$, whose coordinates are indexed from 0, take
$$
A_f x=(x_1,\ldots,x_{d-1},-\sum_{i<d} f_i x_i),\qquad v=e_{d-1}.
$$
This is dual to multiplication by T. The vector v is integrally cyclic by triangularity. Thus stable sublattices of L count $J_f$. Replacing a stable sublattice by its preimage M under $g(A_f)$, the integrand without the phase is exactly
$$
\sum_M Y^{\ell(L:M)},\qquad
 A_f M\subset M,\qquad e_0^*g(A_f)M\subset O. \tag{3}
$$
Here M ranges over full fractional lattices and the length is signed. Indeed stability upgrades the last condition to $g(A_f)M\subset L$ using $e_0^*A_f^i=e_i^*$ for $0\le i<d$. The determinant of $g(A_f)$ has absolute value $|\operatorname{Res}(f,g)|$.

## Proof of the constant mode

For a summand set $N=M+L$. Its dual inside $O[T]_{<d}$ corresponds modulo f to an ideal, whose inverse image I in $O[T]$ contains both f and g. In the notation of (1), $n=n(I)=\ell(N/L)$ and $i=i(I)\le d$. Conversely fix any such ideal containing g. It contains a monic polynomial h of degree i, by Nakayama applied to the first i powers of T in its finite quotient. Write $H=I\cap O[T]_{<i}\subset\pi O[T]_{<i}$. The condition $f\in I$ has probability $q^n$. Conditional on it, with $m=d-i$, write
$$ f=h b-a,\qquad \deg b=m,\quad b\ \text{monic},\quad a\in H. $$
The two variables are independent Haar. In the splitting $O[T]_{<d}=O[T]_{<i}\oplus h O[T]_{<m}$ we have $N=H^\vee\oplus O^m$. The required sum over M with $M+L=N$ has a factor $Y^{-n}$. We show that the conditional mean of the remaining sum of $Y^{\ell(N/M)}$ is $1/D_m$. For $i=0$ this is the unmarked mean. For $m=0$ necessarily $M=N$ by Nakayama.

Assume $i,m>0$. Replace the basis of the second **dual** block by $v_m,A_bv_m,\ldots,A_b^{m-1}v_m$, where $v_k=e_{k-1}$ in dimension k. In these integral coordinates the action on N is
$$ (x,z)\longmapsto(A_h x+v_i z_{m-1},\ C_b z+e_0 a(x)), $$
where $C_b$ is the ordinary companion (multiplication by T). This follows by multiplying the split polynomial by T and using $hb=a$ modulo f. The projection of M onto $H^\vee$ is onto, since $O^i\subset\pi H^\vee$. Thus M is described by a sublattice $K\subset O^m$ and a graph $U:H^\vee\to O^m/K$. Its colength in N is that of K. Fix an integral lift $\widetilde U$ for each such choice, independently of b. Set $b'=b+\widetilde U(v_i)$, adding the coefficient vector in degrees below m. For fixed K and U this preserves Haar. Stability becomes exactly
$$ C_{b'}K\subset K,\qquad
 C_{b'}U-U A_h+e_0 a=0\quad\bmod K. $$
Indeed the change in the final column is $-\widetilde U(v_i)$.

For fixed $b',K$ satisfying the first condition, the map in the second condition from $(U,a)$ to $\operatorname{Hom}_O(H^\vee,O^m/K)$ is surjective. Its image contains every $e_0 a$ and is closed under $C_{b'}$, by replacing $(U,a)$ by $(C_{b'}U+e_0 a,a A_h)$. Cyclicity gives the claim since $H^\vee$ is free. Consequently summing over U and averaging over a contributes exactly 1. Averaging the remaining sum over K and $b'$ gives $1/D_m$. This proves (1), with the indicated contribution for **each** I separately.

## Proof of the nonconstant mode

For $e\le d$ the row $e_0^*g(A_f)$ in (3) is fixed primitive if $e<d$, and is $g-f$ if $e=d$. Fix M. If $v\notin M$, choose a dual basis coordinate $\ell$ of M for which $\ell(v)$ is most nonintegral. Then $b=\ell(v)^{-1}\in\pi O$, $bv\in M$, and $bL\subset M$ by cyclicity whenever M is stable. The row $\alpha=b\ell$ is integral on L and sends M into $bO$, with $\alpha(v)=1$. Translating the coefficients of f by any O-multiple of $\alpha$ preserves both conditions of (3), since the operator changes by a multiple of $v\alpha$. Therefore the phase averages to zero.

If $v\in M$ then $L\subset M$. For $e<d$ primitivity excludes $\pi^{-1}L\subset M$, so by cyclicity $\pi^{-1}v\notin M$. There exists $\alpha\in M^\vee$ with $\alpha(v)$ a unit. The same translations work. For $e=d$ the conditions are equivalent to $A_g M\subset M$ and $f-g\in M^\vee$. The phase integral over this coset vanishes unless $\pi^{-j}v\in M$, equivalently $\pi^{-j}L\subset M$. On the surviving cosets its value is $\psi_j(g_{d-1})q^{\ell(M/L)}$. In this last case $\pi^{-j}M^\vee\subset L^\vee$ is an ideal for the ordinary companion of g and every such ideal occurs once, with colength $\ell(M/L)-jd$. This proves (2).

## The Picard transform

Let C be an elliptic curve with good reduction over O and use a local origin. For a finite flat effective divisor D of degree e take $J_D,B_i(D,W)$ as above on its finite algebra, and take $\operatorname{AJ}$ relative to the origin. Integrate effective divisors y of degree d with the smooth gauge on $\operatorname{Sym}^d C(O)$, each residue ball of volume $q^d$. Write $|\operatorname{Res}(D,y)|=q^{\ell(D\cap y)}$ for disjoint generic fibers and $A_k=\int_{\operatorname{Sym}^k}J_y(t)\,dy$ with $A_0=1$, as in yun-hyperplane-masses.md. Then
$$
\begin{aligned}
\int J_y(t)|\operatorname{Res}(D,y)|^{-t}dy
 &=\sum_{i=0}^{\min(e,d)} A_{d-i} B_i(D,W),\tag{4}\\
\int J_y(t)|\operatorname{Res}(D,y)|^{-t}\chi(\operatorname{AJ} y)\,dy
 &=\mathbf1_{e=d}\chi(\operatorname{AJ} D)W^{jd}J_D(1-t)\qquad(e\le d),\tag{5}
\end{aligned}
$$
where $\chi$ is any nontrivial character of the local group of conductor depth $j\ge1$ (trivial on the jth kernel of reduction). The absolute convergence argument on the line applies in each disc with its unramified degree. Fixed-degree identities are initially for small positive t. For étale D the right sides continue meromorphically by the ideal series, including the refinements $B_i$. Indeed take a normalization $\widetilde R$ with $\pi^c\widetilde R\subset R$. Write $I=bI'$ where b has a chosen uniformizer power in each factor and $I\widetilde R=b\widetilde R$. Then $\pi^c\widetilde R\subset I'\subset\widetilde R$ by the conductor, giving finitely many choices. Containment in R and the image of I modulo $\pi R$ depend only on b modulo $\pi^{c+1}\widetilde R$, while the length is affine in the exponents. The remaining sums are geometric. Formula (5) needs only the unrefined ideal series.

To prove (4), form generating series in d with variable z, through the desired degree. Factor by closed support on the special fiber. At a point of residue degree l the cluster is a monic polynomial reducing to a power of T on the unramified disc. Its volume is the ordinary coefficient measure there, using $q^l,Y^l,z^l$ in the local series. This follows by the étale coordinate on the disc, symmetric coordinates and restriction of scalars. Disjoint pieces multiply in the integral, in the ideal series and in the marking. To compute the ratio of marked to unmarked series at this point, use the whole affine line with g the cluster of D. All factors away from 0 cancel. By (1) the ratio is exactly $\sum_i B_i(g,W^l)z^{li}$, computing lengths and dimensions over the extension. Multiplying proves (4).

At $j=1$ the same argument works with an extra power of the constant phase per residue point. The unmarked series on C with nontrivial phase equals 1 by the uniform Abel fiber mass in yun-hyperplane-masses.md. Thus only the product of the marking polynomials remains, of degree e with top coefficient $\chi(\operatorname{AJ}D)W^eJ_D(1-t)$.

For $j\ge2$ work separately on a residue disc. For a cluster f of size k reducing to $T^k$, translation by $\pi^{j-1}\alpha$ changes the phase by a primitive residue character of the pairing $\alpha(v')$, where $v'$ is fixed modulo $\pi$ with last coordinate a unit. Indeed the derivative of addition on the symmetric product in the coefficient of $T^{k-1}$ is nonzero, by moving one point with $k-1$ others fixed. The invariant differential is a unit and the trace pairing for the residue extension is nondegenerate. Higher terms of the translation vanish modulo $\pi^j$. The vector $v'$ is cyclic since $A_f$ reduces to the upper nilpotent shift. This argument avoids dividing by k.

Repeat the proof of (2) for $k\ge\deg g$ in this disc. If $v\notin M$, then $v'\notin M$ as well. Choose b and $\alpha$ using $v'$ in place of v. Again $bL\subset M$ so $bv\in M$, sufficient for the same perturbation after scaling by $\pi^{j-1}$. If $v\in M$ and $k>\deg g$, the separating row can be chosen using $v'$. In the equal-degree case put $a=\max\{h:\pi^{-h}L\subset M\}$. When $0\le a<j$, there is a row $\beta\in M^\vee$ taking valuation a on $v'$ by cyclicity. Translating by multiples of $\pi^{j-1-a}\beta$ preserves the disc and the coset and averages the phase to zero. When $a\ge j$, f is congruent to g modulo $\pi^j$ and the entire coset contributes with constant phase. Thus the local series has degree at most the multiplicity in D, with exactly the stated top coefficient over the extension. This proves (5).

For $e=d$, put $u=d(1-t)$ and write $H_j$ for the jth reduction kernel. With probability Haar measure on the local group let
$$
P_u=(1-q^u)\sum_{j\ge0}q^{ju}\frac{\mathbf1_{H_j}}{\operatorname{vol}(H_j)},\qquad H_0=C(O).
$$
Its Fourier coefficients are $q^{ju}$ at depth j, including 1 at the trivial character. Hence the pushforward of the positive measure in (4) is precisely
$$
J_D(1-t) P_u(\cdot-\operatorname{AJ}D)+
 \left(\sum_i A_{d-i} B_i(D,W)-J_D(1-t)\right)\,d\mathrm{Haar},\tag{6}
$$
interpreting the first density against the same Haar measure. In particular, for $e<d$ the pushforward is constant and at $u=1+s$ the variable part of the local kernel has the conductor multipliers of weil-chatelet-conductor.md. One must keep the constant term in a product and account for global classes with the same localization. The local identity alone does not justify taking a rational trace after continuation.

Companion.lean checks the cyclic lattice variation, primitive separation, stability change and finite cancellation. Graph.lean checks surjectivity of the graph equation given the cyclic spanning property and the finite kernel count. picard15.py tests (2) lattice by lattice on 87,279 lattice-mark pairs over residue characteristics 2, 3 and 5, including nonlinear phases with cyclic derivative. layer15.py independently checks 618 fixed-ideal coefficient identities in (1) by enumerating lattices and permitted final rows. Neither test truncates a divergent Euler product.
