# The optimal leading constant with one protected qubit per probe

For a protected quantum program of distance \(d\), suppose each common probe may inspect one protected qubit and an arbitrary workspace. A separate input term pins the logical phase. The bound on the resulting ground-energy change has optimal leading constant \(\pi^2/4\) in units of \(d^{-2}\). This holds even if all common probes are projections, their weights are equal, and the workspace has dimension just \(d+1\).

The [folded example](boundary.md) gives perfect completeness and rational checks. Here the YES energies are \(o(d^{-2})\). The construction uses a global input pin in both cases. We study what the local probes can do with a program supplied in this form.

## 1. A useful stronger upper bound

Use the subspaces \(W_F,W_+\) and terms from §1 of [the protected program bound](boundary.md), with \(q=d-1\). Write \(w\) for the total probability of probes. Then
\[
     |\lambda_{\min}(H_1)-\lambda_{\min}(H_0)|
       \le w\sin^2\!\left(\frac{\pi}{2d}\right).                    \tag{1}
\]
The same bound holds for the means of extremal eigenvalues. It holds with no restriction on the strength of the pin.

To see this, take \(S_j=\sum_{|F|\le j}W_F\) for \(0\le j<d\), with \(S_{-1}=0\), \(S_d\) the whole space. Split into the orthogonal layers \(S_j\ominus S_{j-1}\). Every common probe maps \(S_j\) into \(S_{j+1}\). Indeed a port can be added to \(F\) when \(j<d-1\), and the last inclusion is automatic. Hermiticity makes the matrix block tridiagonal. Empty-access terms are block diagonal. The two pieces of a pin are supported on the first and last layer.

Apply phases \(e^{\pm i\pi j/d}\) on layer \(j\). Each choice exchanges the pins exactly. Averaging the two conjugations leaves the diagonal blocks of any probe \(G\) fixed and multiplies the off-diagonal blocks by \(\cos(\pi/d)\). Their sum has norm at most \(1/2\), since it is \((G-ZGZ)/2\) for \(Z\) acting as \((-1)^j\) on layer \(j\), and both \(G,ZGZ\) lie between zero and identity. The variational argument for (1) is the same as for the earlier comparison. The more general [finite sign-change analysis](angle.md) includes a bound for finite pin strength.

This direct comparison is for pins acting on the endpoint spaces. The dressed Choi parent terms in [private outgoing programs](outgoing.md) have a different structure. There the replacement unitary for each probe is needed.

## 2. A family attaining (1) to leading order

Let \(d\ge2\), and set
\[
 M=d^3,\quad A=d^8,\quad N=2A+dM,\quad t=\lceil\sqrt d\rceil,
 \quad \tau=1/t,\quad w=(1+2\tau)^{-1}.
\]
Let \(D_v\) denote the normalized equal superposition of computational basis strings of Hamming weight \(v\) on \(N\) qubits. Use a shifted version of the permutation-invariant codes of [Ouyang](https://arxiv.org/abs/1302.3247). Put \(p_j=2^{-M}\binom Mj\) for \(0\le j\le M\) and zero otherwise. The two logical states are
\[
        |b_L\rangle=\sum_{0\le j\le M,\ j\equiv b\bmod 2}
                       \sqrt{2p_j}\,D_{A+dj}.                      \tag{2}
\]
Their norms equal one by the even and odd binomial sums.

**Distance.** Any operator on \(k<d\) qubits has zero matrix elements between different displayed weights. The expectation of a local matrix unit in \(D_v\) is zero if the two local strings have different weights. If both have weight \(a\), the expectation is
\[
                    \frac{(v)_a(N-v)_{k-a}}{(N)_k},
\]
using falling factorials. This is polynomial in \(v\) of degree at most \(k\). Its sum against \((-1)^j\binom Mj\) at \(v=A+dj\) vanishes by the \(M\)-th finite difference. Thus (2) has scalar compression for every such operator, including non-Hermitian ones. On \(d\) qubits the matrix unit \(|1^d\rangle\langle0^d|\) has a strictly positive matrix element from the even state to the odd one, proving that the distance is exactly \(d\).

The workspace has clock labels \(0,\ldots,d\). For every protected qubit \(i\) use the projector \(G_i\) onto the orthonormal list
\[
   \frac{|0_i,k\rangle-|1_i,k+1\rangle}{\sqrt2},
                        \quad 0\le k<d ,
\]
tensored with identity on the other qubits. Let \(F\) be identity on the two end clock sites and zero elsewhere, with unrestricted data. Define
\[
 \begin{split}
    W &= N^{-1}\sum_{i=1}^N G_i,\\
    u_b &= (|0_L,0\rangle+(-1)^b|1_L,d\rangle)/\sqrt2,\qquad
    P_b=F-|u_b\rangle\langle u_b|,\\
    H_b &= w(W+2\tau P_b).
 \end{split}                                                       \tag{3}
\]
The probabilities sum to one. Each \(P_b\) is a projector, and the pair is a pin as in (2) of [the protected program bound](boundary.md). Repetitions turn these rational probabilities into uniform sampling if desired.

Write
\[
  h=N^{-1},\qquad e=d^{-4},\qquad r=4/(M+1),\qquad
  g(n)=\frac{1-\cos(\pi/n)}2.
\]
We will prove the finite estimates
\[
 \begin{split}
   \lambda_{\min}(H_0)&\le w\left(2e+\frac{2r}{t(d+1)}\right),\\
   \lambda_{\min}(H_1)&\ge w\min\left\{
           g(d+t)-2e-\frac rt,\quad g(d+t)-\frac h2,\quad
           \frac{\tau^3}{2}\right\}.                              \tag{4}
 \end{split}
\]
Together with (1) these imply
\[
       \boxed{\displaystyle
       \lim_{d\to\infty} d^2(\lambda_{\min}(H_1)-\lambda_{\min}(H_0))
                             =\frac{\pi^2}{4}.}                   \tag{5}
\]
In fact \(d^2g(d+t)\to\pi^2/4\), \(d^2\tau^3\to\infty\), \(w\to1\), and the errors in (4) are \(o(d^{-2})\). The small pin probability and the split into different Hamming sectors both matter here.

## 3. Reducing to chains without restricting the minimizer

All matrices in (3) are real. Bounds for real vectors apply separately to the real and imaginary parts. The walk preserves the offset
\(\ell=\text{Hamming weight}-\text{clock time}\), with \(-d\le\ell\le N\). For an offset let \(u=\ell/N\) and \(\rho_i=u+ih\). At time \(i\) the data have weight \(\ell+i\). Use zero amplitude for unavailable layers. Define
\[
 \begin{split}
   Q_u(x)&=\frac12\sum_{i<d}
       \left(\sqrt{1-\rho_i}\,x_i-\sqrt{\rho_{i+1}}\,x_{i+1}\right)^2,\\
   M(x)&=\sum_{i=0}^d x_i^2,\qquad F(x)=x_0^2+x_d^2,\qquad
   D(x)=\tfrac14\sum_{i<d}(x_{i+1}-x_i)^2 .
 \end{split}                                                       \tag{6}
\]
A square root on an unavailable layer is set to zero if its argument is negative.

To verify (6), the transitions from weight \(v\) to \(v+1\) use the incidence matrix \(L_v\) between subsets and their one-element extensions. Its column and row sums are \(N-v\) and \(v+1\). Applying Cauchy–Schwarz to each row gives \(\|L_v\|\le\sqrt{(N-v)(v+1)}\), with equality on the normalized constant vectors. Thus the subspace spanned by the Dicke vectors at each time reduces the walk, and the walk there equals \(Q_u\). On its orthogonal complement in that offset the walk is at least \(Q_u\) applied to the list of norms at each time. Missing boundary edges are handled correctly because a nonexistent predecessor at weight zero, or successor at weight \(N\), has zero multiplicity. This comparison includes every nonsymmetric vector.

The pin couples only the symmetric chains with
\[
          \ell_j=A+dj,\qquad 0\le j\le M,\quad j\ \text{even}.
\]
Index these selected chains by \(j\), with starting and ending unit profiles
\[
                  a_j=\sqrt{2p_j},\qquad b_j=\sqrt{2p_{j+1}}.
\]
All other sectors pay their full boundary mass \(F(x)\) in the pin. For the selected chains the NO penalty is the minimum over \(c\in\mathbb R\) of
\[
        P(c)=\sum_j\left((x_{j,0}-ca_j)^2+(x_{j,d}+cb_j)^2\right).
                                                                    \tag{7}
\]
The YES penalty uses \(-b\) in place of \(b\). This is just squared distance to the allowed line of the two end profiles.

The mismatch satisfies
\[
 \begin{split}
 \|a-b\|^2
   &\le 2\sum_{j\ \mathrm{even}}\frac{(p_j-p_{j+1})^2}{p_j+p_{j+1}}\\
   &\le 2\sum_{j=-1}^M(p_j+p_{j+1})
                 \left(\frac{2j+1-M}{M+1}\right)^2
     =\frac4{M+1}=r .                                              \tag{8}
 \end{split}
\]
Indeed \(p_j+p_{j+1}\) is twice the probability of \(j+1\) in a fair binomial of length \(M+1\), and the second moment of its centered sign sum is \(M+1\). This is an approximate translation of the profiles. The code distance proved above is exact.

## 4. Proof of the estimates

### An endpoint inequality

For every real or complex vector-valued chain \(x\),
\[
        g(d+t)M(x)\le D(x)+\frac{\|x_0+x_d\|^2}{4t}.                \tag{9}
\]
Append \(t\) equal increments from \(x_d\) to \(-x_0\). Their energy is exactly the second term. The extended chain has at least the old mass if the last point is omitted. With \(n=d+t\) the shift \(S\) of the extended chain has \(S^n=-I\). Its orthogonal eigenmodes have entries \(e^{(2j+1)\pi i k/n}\) as functions of \(k\), so the minimum eigenvalue of \((I-S)^\dagger(I-S)/4\) is \(g(n)\). This proves (9).

A proof using only squares gives the same estimate. In a scalar real chain \(y_n=-y_0\), set \(\theta=\pi/n\), \(s_i=\sin(i\theta)\) and \(v_i=y_i-y_0\cos(i\theta)\). Then \(v_0=v_n=0\). In the sum of
\(\cos\theta(y_i^2+y_{i+1}^2)-2y_i y_{i+1}\)
the cosine mode and its cross terms telescope to zero by the addition laws. After subtraction, use
\[
        2v_iv_{i+1}\le\frac{s_{i+1}}{s_i}v_i^2+
                             \frac{s_i}{s_{i+1}}v_{i+1}^2
\]
on interior pairs, omitting the zero endpoint summands. Since \(s_{i-1}+s_{i+1}=2\cos\theta\,s_i\), the sum is nonnegative. Apply this separately in the real and imaginary coordinates.

### Selected chains

For all these offsets and times, \(|\rho_i-1/2|\le e\). This follows from \(dM/2+d\le N/d^4\). On each edge both diagonal coefficients of the quadratic form in (6) differ from \(1/4\) by at most \(e/2\), and the coefficient \(\sqrt{(1-\rho_i)\rho_{i+1}}\) of the cross product differs from \(1/2\) by at most \(e\). Using \(2|xy|\le x^2+y^2\) and summing gives
\[
                   |Q_u(x)-D(x)|\le 2e M(x).                      \tag{10}
\]
For YES take \(x_{j,i}=a_j\) at every time and use \(c=1\). The total mass is \(d+1\), the uniform gradient vanishes and the input penalty is at most \(r\). This proves the upper bound in (4).

For NO write \(\mathcal M=\sum_j M(x_j)\), and use vector notation \(x_i=(x_{j,i})_j\). Since \(\|a\|=1\), \(c^2\le2P(c)+2\mathcal M\). Equations (7) and (8) yield
\[
 \|x_0+x_d\|^2\le 4P(c)+2c^2r\le8P(c)+4r\mathcal M
\]
using \(r\le1\). Apply (9) and (10) and then minimize over \(c\). This gives the first lower bound in the minimum in (4).

### All other chains

In these sectors use the entire boundary penalty. The estimates hold even if a chain stops or starts at an interior clock time. The parameters satisfy \(dh\le\tau\), \(4h\le\tau^2\). For a number \(C\) bounding every \(\sqrt{1-\rho_i}\sqrt{\rho_{i+1}}\) with the zero convention above, expansion of (6) gives
\[
 Q_u(x)\ \ge\ \frac{M(x)-u x_0^2-(1-u-dh)x_d^2}{2}
             - C\sum_{i<d}|x_i|\,|x_{i+1}|.                         \tag{11}
\]
One may replace any negative diagonal radicand by zero before expanding, which increases its diagonal contribution. The product sum is \(M(x)-F(x)/2-2D(|x|)\).

If \(|u-1/2|\le2\tau\), take \(C=1/2+h/2\) by the arithmetic-geometric mean inequality. The diagonal losses at the ends in (11) then imply
\[
          Q_u(x)\ge D(|x|)-\tau F(x)-(h/2)M(x).
\]
The remaining \(\tau F(x)\) covers the endpoint term in (9), since \((|x_0|+|x_d|)^2\le2F(x)\). Thus \(Q_u+2\tau F\ge(g(d+t)-h/2)M\).

Otherwise \(|\rho_i+h/2-1/2|\ge\tau\) for \(i<d\). If the two radicands are nonnegative then
\[
 (1-\rho_i)\rho_{i+1}
       = (1+h)^2/4-(\rho_i+h/2-1/2)^2\le1/4-\tau^2/2 .
\]
In either case \(C=1/2-\tau^2/2\) is a valid bound. Since \(-dh\le u\le1\), (11) gives \(Q_u\ge(\tau^2/2)M-F/2\). Use also \(Q_u\ge0\) and \(0<\tau\le1\) to obtain
\[
          Q_u+2\tau F\ge\tau Q_u+2\tau F\ge(\tau^3/2)M .
\]
Taking the orthogonal sum of all sectors proves (4).

## 5. Checks and formal scope

The [exact checks](sharp_checks.py) verify the local matrix-unit calculation and profile bound at distances 2 through 9. At distances 2 and 3 they also check every offset, with all off-symmetric vectors controlled by the incidence estimate. The spectral brackets are as follows, in units of \(2^{-24}\).

| \(d\) | \(N\) | YES ground energy | NO ground energy |
|---:|---:|---:|---:|
| 2 | 528 | \((31171,31172]\) | \((1882343,1882344]\) |
| 3 | 13203 | \((5317,5318]\) | \((1171783,1171784]\) |

For a trial energy the diagonal and squared off-diagonal entries of each shifted base chain with the full endpoint penalty are rational. The program subtracts a rank-one operator only in the selected chains. Positive leading minors check the base, and the inverse quadratic form on that rank-one direction is computed from tridiagonal minors. Rational outward bounds on square roots certify which side of one the resulting Schur test lies on. The larger printed cases are analytic enclosures using (1) and (4), not diagonalizations. For example at \(d=10^6\) the script certifies \(2.457558<d^2(\lambda_{\min}(H_1)-\lambda_{\min}(H_0))<2.462477\).

The finite comparison in (9) is `Claim.twist`, proved by `twist_verified` using the square identity. The two estimates on the selected chains are `Claim.selected_bands`, proved by `selected_bands_verified` for arbitrary admissible profiles, offsets, times, and vectors. The lower bound for each remaining chain is `Claim.other_bands`, proved by `other_bands_verified` on the whole offset interval. These statements use the explicit edge coefficients (6). The permutation-invariant code, incidence decomposition, choice of profiles, elementary limit, and specialization of the upper comparison are mathematical arguments here. The choice \(N=2d^8+d^4\) is for simple estimates. No optimality in the number of data qubits is asserted.
