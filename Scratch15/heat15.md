# A heat equation for the real reflection, canonical height and an alternating spectral product

w-4b26, 2026-12-27. Continuation of zagier-affine-height.md and zagier-isogeny-coverings.md. Paper calculations and experiments, no claim that the final constant equals the order of Sha.

## Real transform

For the untwisted pencil of the even squarefree congruent-number curve let
$$
v=(n^{-1/4}a,n^{1/4}c),\quad \rho=|v|,\quad \phi=4\arg v,\quad
F_1=C\rho^4 F(\phi),\qquad C=3n/2,\quad F=1-2R\cos\phi,\quad R=1/6 .
$$
Vary $0\le R<1/2$. Put $\tau=R(1-4R^2)$, $\mathcal T=\tau\partial_R$, and $D=\sqrt F\,\partial_\phi$. Set $\delta=s+u-1>0$. The real angular part (apart from scalar gamma factors) of the homogeneous degree $-2u$ test can be chosen as the solution regular at $R=0$, initial value 1, of
$$
\delta\mathcal T h_u = Fh_u''+(u+1/2)F'h_u' +
 \left(u(u+1)F''/4+R^2 u(u-1)\right)h_u .
$$
Primes denote angular derivatives. In the expansion $\sum h_{j,k}R^j e^{ik\phi}$, $|k|\le j$, the recursion for positive j is
$$
(\delta j+k^2)h_{j,k}=\tfrac14\left[
(u+2k-2)(u+2k-1) h_{j-1,k-1}+(u-2k-2)(u-2k-1)h_{j-1,k+1}\right]
+[u(u-1)+4\delta(j-2)]h_{j-2,k}.
$$
It converges normally on compact subsets of $|R|<1/2$ and u. Indeed for the maximum over k and any fixed $B>2$, bound the last two rows by $M B^{j-1}, M B^{j-2}$. The normalized next bound is at most
$(2k^2/B+4\delta j/B^2+O(1+|k|))/(\delta j+k^2)$, uniformly below 1 for large j, since $\delta>0$. This works also after restricting to compact positive ranges of $\delta$.

Fourier with determinant pairing and additive character of frequency one gives on the angular harmonic $e^{ik\phi}$ multiplier $\pi^{2u-1}\Gamma(1-u+2|k|)/\Gamma(u+2|k|)$. The recursion transports $u\mapsto1-u$ on multiplying the k-th coefficient by $(1-u)_{2|k|}/(u)_{2|k|}$ (rising factorials). Indeed the two linear factors in each neighbor term telescope. Thus A is satisfied modulo its scalar multiplier. In particular the mean of $h_1$ is 1 since $h_0=1$. For B use $p_u=F^{u/2}h_u$. It satisfies
$$ \delta\mathcal T p_u=D^2 p_u+u(1+2\delta-u)V p_u,\qquad
 V=\tfrac14\mathcal T\log F. $$
This is invariant under $u\mapsto1+2\delta-u$ and proves $h_{1+2\delta-u}=F^{u-1/2-\delta}h_u$. Thus $h_{1+\delta}=F^{-1/2}h_\delta$.

## Exact height at the square residue

Write $I=\int F^{-1/2} d\phi/(2\pi)$ over a full circle and $\langle f\rangle=I^{-1}\int fF^{-1/2}d\phi/(2\pi)$. Then
$$ h_\delta=I^{-1/2}\exp(\delta B),\qquad B=g-\tfrac12\log F, $$
**exactly**, with g independent of $\delta$. To see this, let $c=\langle V\rangle=-\mathcal T\log I/2$, solve the circle Poisson equation $D^2g=c-V$ with even g, and fix $g(0,\phi)=0$, $\mathcal T g(R,0)=V(R,0)$. These conditions determine a regular g by two integrations in the coordinate $d\phi/\sqrt F$ and one in R, since $V=O(R)$. Direct differentiation gives
$$
[\mathcal T,D]=2VD,\qquad \mathcal T V+D^2V-2V^2=-\tfrac32 R^2(1-4R^2).
$$
Averaging, including differentiation of the measure, gives the same last identity for c. Hence $D^2(\mathcal T g-(Dg)^2-V)=0$. Evaluation at $\phi=0$ gives $\mathcal T g=(Dg)^2+V$. Now $p_\delta=I^{-1/2}e^{\delta g}$ satisfies the required equation. These analytic solutions agree by the coefficient recursion. In particular $B(R,0)=-\log(1-2R)/4$.

At $R=1/6$, put $w=\sin^2(\phi/2)$, $w_*=4w(1-w^2)/(1+w^2)^2$. Then
$$ D^2 f(w)=[2w(1-w^2)f''(w)+(1-3w^2)f'(w)]/3,\quad D^2 B=c-1/18+w/6. $$
The doubling map satisfies $D^2(f(w_*))=4(D^2 f)(w_*)$ and $D^2\log(1+w^2)=2(w_*-w)/3$. Consequently $4B(w)-B(w_*)+\log(1+w^2)$ is constant, determined at zero. The composition is smooth at the endpoints by evenness and periodicity. Thus
$$ B(0)-B(w)=\tfrac14\sum_{j\ge0}4^{-j}\log(1+w_j^2),\qquad w_{j+1}=(w_j)_*.$$

For $P\in E_n(\mathbb Q)$ above $m=a/c$, $H=(a^2+nc^2)/\gcd(a,n)$ satisfies
$$ x(2P)=\frac{(a^2+nc^2)^2}{4a^2c^2}=n/w,\qquad
 \log H(x(2P))=2\log H, $$
where $H(x)$ here denotes the naive projective height. Indeed the gcd of the numerator and denominator is $\gcd(a,n)^2$ by squarefreeness and $2|n$. The reduced numerator is coprime to $2n$. On further doubling, $X\mapsto(X^2+n^2)^2/(4X(X^2-n^2))$ preserves this property and the new coordinates stay primitive, by checking each prime (at odd primes outside n use coprimality). It induces $w\mapsto w_*$ and the naive logarithmic height is multiplied by four with additive correction $2\log(1+w^2)$. Infinity works projectively. Taking the canonical limit gives
$$ \log H+B(0)-B(w)=2\langle P,P\rangle_{\rm NT} $$
in the convention $\langle P,P\rangle_{\rm NT}=\lim_j4^{-j}\log H(x(2^jP))$. Consequently including the bad-prime weights, the square residue uses exactly
$$ \Theta(\delta)=\sum_P \exp(-2\delta\langle P,P\rangle_{\rm NT}). $$

## Normalization of the two residues

Write $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$, $a(u)=\pi^{-u}\Gamma(u)$, $b(s)=C^{s/2}\Gamma_{\mathbb R}(s)$. Use scalar factors $G_i(z)/G_i(z+2\delta)=i(z)$ for $i=a,b$ and
$$ G=G_b(s)G_b(1-s+2\delta)G_a(u)G_a(1-u+2\delta).$$
The canonical logarithmic normalization may be taken via Barnes regularization. Only half-step differences are needed here. For $z>0$, use
$\log G_i(z)-\log G_i(z+\delta)=\lim_{\lambda\uparrow1}\sum_{j\ge0}(-\lambda)^j\log i(z+j\delta)$,
which telescopes over a full step. The Abel limits exist e.g. after three finite differences (Stirling). A common scalar cancels.

For large $\delta$ consider the sum on primitive pairs modulo sign of $\rho^{-2u}h_u(\phi)G\prod_p V_p$. The two local computations are at $s=0$ and $s=\delta$. These evaluations only require germs in the two regions, not joint continuation all the way to the wall. At $s=0$ factor off $\mathcal L_{F_1}(s)$, whose completed series has the standard B-reflection. At good p $V_p/\mathcal L_{F_1,p}$ is regular there, since $H(x)/M(x)=1/(1+K(x))$ is, and the correction is 1 on squares. At $s=\delta$ take the primitive lattice residue, giving $\pi/2$ times the product of local means times $(1-p^{-2})$ and the gamma scalar, with negative sign in the s coordinate. The expressions are
$$
R_0=-G_0^*\frac{\sqrt C}{4\sqrt I}\,n^{\delta/2}(3/2)^{\delta/4}\Theta(\delta),\qquad
R_\delta=-G(\delta)\frac{\pi}2\,2^{\omega(n)}P(\delta),
$$
where $G_0^*=\operatorname{res}_{s=0}G$, and
$$ P(\delta)=\prod_{j\ge1} L(E,1+2j\delta)/L(E,1+(2j-1)\delta).$$
For the half-step ratio use $a(z)/b(z)=(2/C)^z b(z+1)/(2\sqrt C)$ by duplication. This gives
$$
 G(\delta)/G_0^* = C^{1/4}(C/2)^{\delta/4}G_a(1)/(\sqrt2\,G_a(1+\delta)).
$$
With $\Omega=2\pi I/\sqrt C$, $N_E=16n^2$ and $c_p=4$ at $p|n$, this simplifies to
$$
\frac{R_\delta}{R_0}=\frac{\sqrt{\Omega\prod c_p}}{\Theta(\delta)}\,T(\delta)P(\delta),\qquad
T(\delta)=\sqrt\pi (2n)^{-\delta/4}G_a(1)/G_a(1+\delta).
$$
Equivalently
$$ \log T(\delta)=\tfrac\delta4\log(\pi/(2n))+
\int_0^\infty\frac{e^{-t}}{t}\left[
\frac{\tanh(\delta t/2)}{2(1-e^{-t})}-\frac\delta4\right]dt . $$
This is the elementary log-gamma integral summed with the alternating Abel weights. The two explicit expressions give continuations of the residue data for all real $\delta>0$, without asserting continuation of the double series at every intervening parameter.

## Spectral side and what is still missing

Let $c=L^{(r)}(E,1)/r!$ with r the analytic rank. Under RH for E use the even Hadamard product after removing the central zero. For each positive ordinate $\gamma$ with multiplicity the Abel alternating sum starting at $k=0$ of $\log(1+k^2\delta^2/\gamma^2)$ is $\log\tanh(\pi\gamma/(2\delta))$ (differentiate in $\gamma$ and sum the alternating simple fractions, then take the constant at infinity). Interchange can be justified by subtracting finitely many initial values and taking at least three differences: the absolute sum of third differences is bounded by $O_\delta(\gamma^{-2})$ using the third derivative integral. Euler's alternating formula gives $\sum_{k\ge1}^{\rm Abel}(-1)^k\log(k\delta)=\tfrac12\log(\pi/(2\delta))$. Thus
$$ T(\delta)P(\delta)=\frac1{\sqrt c}\left(\frac\pi{2\delta}\right)^{r/2}
 \prod_{\gamma>0}\tanh\left(\frac{\pi\gamma}{2\delta}\right). $$
For example apply the alternating sum to the logarithm of $\Lambda(1+w)/(w^r c(\sqrt{N_E}/(2\pi)))$ at $w=k\delta$ with $\Lambda(s)=(\sqrt{N_E}/(2\pi))^s\Gamma(s)L(E,s)$. Under rank equality Poisson summation on the full free Mordell–Weil lattice with height matrix M gives
$$ \frac{R_\delta}{R_0}=
 \sqrt{\frac{\Omega\mathrm{Reg}\prod c_p}{c\,\#E(\mathbb Q)_{\rm tors}^2}}\;
 \frac{\prod_{\gamma>0}\tanh(\pi\gamma/(2\delta))}
 {\sum_{v\in\mathbb Z^r}\exp(-\pi^2 v^t M^{-1}v/(2\delta))}. $$
The quotient of products tends exponentially to 1. The missing constant is $1/\sqrt{\#\mathrm{Sha}}$ precisely if leading BSD holds. It is not determined by the local equations. Neither rank equality nor RH supplies this normalization.

Checks in scratch: Heat.lean proves the polynomial compatibility, duplication generator, log correction and pencil identities, not the analytic theorem. arch15.py tests both angular symmetries, the power law for $h_\delta$ and independent PARI heights. zeros15.gp compares truncated critical-line zero products to alternating L-values for $n=2,34,3026$; the ratios there use analytic estimates of Sha. They are not independent verifications of Sha or full rigorous enclosures.
