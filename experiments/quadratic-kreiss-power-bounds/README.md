# The sharp quadratic Kreiss power bound

For a complex Hilbert space let \(P_2(2,K)\) be the largest power norm of a two-dimensional operator with discrete-time Kreiss constant at most \(K\). For every \(1\le K<\infty\),
\[
                    P_2(2,K)=2(K+\sqrt{K^2-1}).
\]
A square-zero matrix attains the maximum at its first power for each \(K\). Consequently the sharp Euclidean Kreiss multiplier in dimension two is \(C_2(2)=4\), a supremum approached as \(K\to\infty\). The same fixed-\(K\) bound holds in arbitrary Hilbert dimension for every operator annihilated by a quadratic polynomial. With arbitrary induced complex norms we obtain \(4\le C(2)\le 5<2e\).

## Reusable core & next barrier

For a triangular matrix with eigenvalues \(a,c\), the singular-value constraint on its resolvent bounds the off-diagonal entry by a function affine in \(\sqrt{1-K^{-2}}\). The power constraint at the proposed sharp bound is affine in the same variable after cancellation. Two scalar inequalities therefore cover every \(K\), including \(K=1\). For a three-dimensional triangular matrix the top-right entry of a power already combines a first divided difference from the direct entry with a second divided difference from the product of the two adjacent entries. The exact degree-three multiplier and the exact arbitrary-norm degree-two multiplier remain outside the proof.

## Constants and prior bounds

Write \(M(A)=\sup_{k\ge0}\|A^k\|\) and
\[
                 \mathcal K(A)=\sup_{|z|>1} (|z|-1)\|(zI-A)^{-1}\|.
\]
We take \(\mathcal K(A)=\infty\) if the spectrum meets \(\{|z|>1\}\). The limit at infinity gives \(\mathcal K(A)\ge1\). Throughout the proof \(K\) is an **upper bound** for \(\mathcal K(A)\). Let \(C_2(N)\) be the supremum of \(M(A)/\mathcal K(A)\) over finite-Kreiss-constant \(N\times N\) matrices with Euclidean operator norm. For \(C(N)\) also take the supremum over induced complex norms. The fixed-\(K\) extremal problem is equation (1.3) of [Chalmoukis–Tsikalas–Yakubovich](https://arxiv.org/html/2512.10025v2).

The known bounds for \(N\ge2\) are
\[
   \frac{N^N}{(N-1)^{N-1}}\le C_2(N)\le C(N)\le eN.
\]
For the lower bound use the nilpotent Jordan block \(J\) of size \(N\), with ones on its superdiagonal. Here \(M(bJ)=b^{N-1}\) for \(b\ge1\). As \(b\to\infty\), the highest-degree term of the resolvent series gives the limit of the Kreiss constant divided by \(b^{N-1}\), namely \(\max_{r>1}(r-1)/r^N=(N-1)^{N-1}/N^N\). The remaining terms are uniformly \(O_N(1/b)\) after multiplication by \(r-1\). In dimension one both constants are one, and the displayed bounds give \(27/4\le C_2(3)\le C(3)\le 3e\) in dimension three. In particular both dimension-normalized constants already converge to \(e\). The scaled shift is the classical lower-bound example. At the other endpoint, \(K=1\), the Hilbert-space bound \(M(A)\le2\) is also classical in every dimension. The finite-dimensional upper bound proved below matches it at \(N=2\) for the Euclidean norm. [LeVeque–Trefethen](https://doi.org/10.1007/BF01934916) · [Spijker](https://doi.org/10.1007/BF01933268) · [Wegert–Trefethen](https://people.maths.ox.ac.uk/trefethen/publication/PDF/1994_59.pdf)

## The first power and its extremizer

Set \(\ell=\sqrt{1-K^{-2}}\) and \(P=2K(1+\ell)\). In every Hilbert dimension, \(\|A\|\le P\). To see this take \(0<r<1\), \(t=(1-r)/K\), and \(F(w)=t(I-rwA)^{-1}\). On the unit circle the Kreiss hypothesis gives \(\|F(w)\|\le1\), hence also in the disk by the scalar maximum principle applied to matrix elements. Since \(F(0)=tI\), the function
\[
                     (F(w)-tI)(I-tF(w))^{-1}
\]
is contractive and vanishes at zero. Contractivity follows by subtracting \((F-tI)^*(F-tI)\) from \((I-tF)^*(I-tF)\), obtaining \((1-t^2)(I-F^*F)\ge0\). Schwarz's lemma on scalar matrix elements bounds the norm of the derivative at zero by one. Thus \(tr\|A\|\le1-t^2\). For \(K>1\) take \(1-r=1/(1+\ell)\), which gives \(\|A\|\le P\). For \(K=1\) let \(r\downarrow0\).

The matrix \(J_b=\left(\begin{smallmatrix}0&b\\0&0\end{smallmatrix}\right)\), \(b\ge0\), has \(\mathcal K(J_b)\le K\) exactly when \(b\le P\). Indeed a triangular matrix \(\left(\begin{smallmatrix}u&v\\0&w\end{smallmatrix}\right)\) with \(|u|,|w|<L\) has norm at most \(L\) exactly when
\[
              |v|^2\le (L^2-|u|^2)(L^2-|w|^2)/L^2.                 \tag{1}
\]
This follows by taking the determinant and the first leading minor of \(L^2I-T^*T\). Apply (1) to the resolvent with diagonal \(1/z\), off-diagonal \(b/z^2\), and \(L=K/s,\ s=|z|-1>0\). The condition becomes \(b/K\le 2+1/s+\ell^2s\) for every \(s>0\), whose right-hand infimum is \(2+2\ell\). Equivalently \(\mathcal K(J_b)=1\) for \(0\le b\le2\) and \(\mathcal K(J_b)=(b^2+4)/(4b)\) for \(b>2\). Since \(J_b^2=0\), choosing \(b=P\) gives \(M(J_b)=P\).

## All higher powers in the Euclidean norm

It suffices to treat a triangular Schur form \(T=\left(\begin{smallmatrix}a&b\\0&c\end{smallmatrix}\right)\) ordered so that \(|c|\le|a|=\rho\). We may assume \(\rho<1\): for \(0<\eta<1\) one has \(\mathcal K(\eta T)\le\mathcal K(T)\) by resolvent scaling, and each fixed power converges as \(\eta\uparrow1\). When \(\rho=0\) the square vanishes. Put \(h=1-\rho>0\) and \(D=|a-c|\).

**Resolvent estimate.** Take \(z=(1+s)a/\rho\), with \(s>0\). Then \(|z-a|=s+h\), \(|z-c|\le s+h+D\). Apply (1) to the resolvent with diagonal \(1/(z-a),1/(z-c)\), off-diagonal \(b/((z-a)(z-c))\) and \(L=K/s\). This gives
\[
  |b|/K\ \le\ \frac{\sqrt{h^2+2hs+\ell^2s^2}
                 \sqrt{(h+D)^2+2(h+D)s+\ell^2s^2}}{s}.
\]
For \(\ell>0\) choose \(s=\sqrt{h(h+D)}/\ell\). Factoring \(h\) and \(h+D\) from the respective radicands leaves identical factors. For \(\ell=0\) let \(s\to\infty\). In both cases
\[
                   |b|/K\le G(D):=2\sqrt{h(h+D)}+\ell(2h+D).        \tag{2}
\]

**Divided difference.** For \(k\ge2\), the diagonal of \(T^k\) is \(a^k,c^k\) and its off-diagonal is \(bq_k\), where \(q_k=\sum_{j=0}^{k-1}a^{k-1-j}c^j\). The sum bound and \((a-c)q_k=a^k-c^k\) give
\[
                  |q_k|\le\min(k\rho^{k-1},\,2\rho^k/D),
\]
with only the first bound needed at \(D=0\). The function \(G(D)\) increases, and \(G(D)/D\) decreases on \(D>0\), as can be seen by dividing each summand of (2) by \(D\). Consequently the product of \(G\) and the displayed minimum is largest at their two-bound crossover \(D=2\rho/k\). With \(u=kh/\rho\), \(y=\rho^k\), this gives
\[
       |b q_k|/K\le 2y\,[\,\sqrt{u(u+2)}+\ell(1+u)\,].             \tag{3}
\]

**Endpoint inequalities.** By (1), to have \(\|T^k\|\le P\) it suffices that \(|bq_k|\le P-y^2/P\). After (3) the sufficient inequality is
\[
   y[\,\sqrt{u(u+2)}+\ell(1+u)\,]+\tfrac14 y^2(1-\ell)\le 1+\ell. \tag{4}
\]
Here \(1/[K^2(1+\ell)]=1-\ell\). Both sides are affine in \(\ell\). Also \(y=(1+u/k)^{-k}\le(1+u/2)^{-2}\), by the binomial expansion for integers \(k\ge2\). Set \(x=\sqrt{u/(u+2)}\). Then \(0\le x<1\) and \(y\le(1-x^2)^2\).

* At \(\ell=1\) the left side of (4) is at most \((1-x)(1+x)^3\le27/16<2\). The derivative is \(2(1+x)^2(1-2x)\).
* At \(\ell=0\) the left side is at most \(2x(1-x^2)+(1-x^2)^4/4\). On \([0,1/2]\), the first term increases to \(3/4\) and the second is at most \(1/4\). On \([1/2,1]\), the first term is at most \(4/(3\sqrt3)<4/5\) and the second at most \(81/1024<1/5\).

This proves (4), including the repeated-eigenvalue case of its divided-difference derivation. Together with the first power and \(P\ge2\), it proves the claimed fixed-\(K\) formula. Dividing by \(K\) and letting \(K\to\infty\) proves \(C_2(2)=4\); every finite \(K\) gives a strictly smaller ratio.

If \(A\) on a complex Hilbert space is annihilated by a polynomial of degree at most two, the invariant cyclic space spanned by \(v,Av\) has dimension at most two for every unit vector \(v\). Its restriction has Kreiss constant at most \(\mathcal K(A)\): its eigenvalues belong to the spectrum of \(A\), and the restricted resolvent on the cyclic space coincides with the ambient resolvent there. Taking the supremum over \(v\) proves the assertion in arbitrary Hilbert dimension.

## Arbitrary induced norms

For a bounded operator annihilated by a quadratic polynomial on a complex Banach space it again suffices to work on each cyclic space with its inherited norm. For a two-dimensional restriction, use the same eigenvalues, radial \(z\), scaling and \(q_k\) as above. The polynomial identity \((A-aI)(A-cI)=0\) yields
\[
    A-cI=(z-a)(z-c)(zI-A)^{-1}-(z-a)I,\qquad A^k=c^kI+q_k(A-cI).
\]
Since \(K\ge1\), the first identity gives \(\|A-cI\|/K\le(h+s)(h+D+s)/s+h+s\). Choosing \(s=\sqrt{h(h+D)/2}\) gives the bound \(G_B(D)=3h+D+2\sqrt{2h(h+D)}\). Again \(G_B\) increases and \(G_B(D)/D\) decreases. Evaluating at \(D=2\rho/k\) in the second identity gives
\[
   \|A^k\|/K\le y[3(1+u)+2\sqrt{2u(u+2)}]\quad(k\ge2).
\]
Put \(v=1+u+\sqrt{u(u+2)}\ge1\); then \(1+u/2=(v+1)^2/(4v)\). Using the preceding binomial estimate, the right side is at most
\[
   8\left[(3+2\sqrt2)\frac{v^3}{(1+v)^4}
                 +(3-2\sqrt2)\frac{v}{(1+v)^4}\right] <5.
\]
Indeed \(v^3/(1+v)^4\) increases up to \(v=3\) and then decreases, while \(v/(1+v)^4\) decreases on \([1,\infty)\). On \([1,2]\) use the respective bounds \(8/81,1/16\), and on \([2,\infty)\) use \(27/256,2/81\). In both cases \(3+2\sqrt2<35/6\) and \(3-2\sqrt2<1/5\) give the strict inequality. For \(k=1\), the resolvent Cauchy integral on \(|z|=2\) gives \(\|A\|\le4K\) in every induced norm. The two rational upper bounds are \(11443/2430\) and \(128599/25920\), respectively. Thus \(4\le C(2)\le128599/25920<5\), with the lower bound supplied by the Euclidean example.

Run the exact arithmetic controls with `python3 -E -B -O verify.py`. The estimates for continuous parameters and all power indices are proved above.
