# Gaussian minima at high thresholds and high powers

Fix an integer \(n\ge3\). Among all real correlation matrices of size \(n\), the evenly spaced planar lines uniquely minimize both the upper tail of the smallest absolute Gaussian coordinate at every sufficiently large threshold and its moment at every sufficiently large real order. The two Gaussian cutoffs depend only on \(n\). The same lines maximize the area covered by equal spherical zones for widths in a left neighbourhood of the covering width.

## Theorem

Write \(h=\pi/n,\ a=\sin(h/2),\ c=\cos h\) and \(v_j=(\cos(jh),\sin(jh))\), \(0\le j<n\). For a list \(U=(u_j)\) of unit vectors set \(m_U(x)=\min_j|\langle u_j,x\rangle|\). The **regular orbit** consists of the configurations obtained from \(V=(v_j)\) by isometric embedding, permutation and independent sign changes. In the Gaussian statements one can always take \(U\subset\mathbb R^n\) and \(G\sim N(0,I_n)\). This realizes even singular correlation matrices.

1. There is a finite \(T_n\) such that for every \(t\ge T_n\),
   \(\Pr(m_U(G)>t)\ge\Pr(m_V(G)>t)\).
2. There is a finite \(P_n\) such that for every real \(p\ge P_n\),
   \(\mathbb E m_U(G)^p\ge\mathbb E m_V(G)^p\).
3. For each fixed \(d\ge3\) there is \(\epsilon_{n,d}>0\) such that, throughout \(h/2-\epsilon_{n,d}<\alpha<h/2\), the \(n\) zones \(\{x\in S^{d-1}:|\langle x,u_j\rangle|\le\sin\alpha\}\) cover the greatest surface measure for \(V\).

In each statement equality holds precisely on the regular orbit. The Gaussian minimum has no atoms, since a level set lies in the union of the level sets of the individual absolute coordinates. Thus the tail statement also holds with a non-strict threshold event. The third statement concerns an interval of *incomplete* coverage. On the circle even unequal gaps can attain the optimum below the covering width. The proof gives qualitative cutoffs and leaves the intermediate thresholds and powers open.

## The neighbouring pair in each regular sector

Extend any ordered list by \(u_{j+n}=-u_j\) for all integral \(j\). Among the \(2^n\) sign patterns consider the \(2n\) patterns that require
\(\langle u_{j+1},x\rangle,\ldots,\langle u_{j+n},x\rangle>t\), one for each \(j\bmod 2n\). They are distinct: on the extended circle the \(n\) positive entries form a single run whose beginning specifies \(j\). The corresponding events are disjoint for \(t\ge0\). Let \(A_j\) impose only the first and last inequalities of this run. Their correlation for isotropic Gaussian input is \(\rho_j=-\langle u_j,u_{j+1}\rangle\). Write \(\rho_*=-c\).

For \(2\le l\le n-1\) define
\[
 A_l^0=\frac{\sin((n-l)h)}{\sin h},\qquad
 B_l^0=\frac{\sin((l-1)h)}{\sin h},\qquad
 e_{jl}=u_{j+l}-A_l^0 u_{j+1}-B_l^0 u_{j+n}.
\]
Both coefficients are at least one. Interpolation between the two planar endpoint vectors gives \(e_{jl}=0\) for \(V\), and more generally for any vector sequence \(b\cos(jh)+b'\sin(jh)\). Hence a pair event for \(V\) implies the entire run. Conversely, any \(x\) with \(m_V(x)>t\) gives one of these runs: its positive inner products with the \(2n\) equally spaced vectors occupy an open semicircle. Thus the regular tail is exactly the sum of its \(2n\) pair probabilities.

Define
\[
 D=\sum_{j=0}^{n-1}(\rho_j-\rho_*),\qquad
 g=\cos h-\cos(3h)>0,\qquad
 K=\max_l(1+A_l^0+B_l^0)^2/g .
\]
Then
\[
 D\ge0,\qquad \|e_{jl}\|^2\le KD.                                      \tag{1}
\]
Indeed the symmetric part of the shift on antiperiodic \(n\)-sequences has eigenvalues \(\cos((2k+1)h)\), \(0\le k<n\), by the finite Fourier basis. The quadratic form \(cI-(S+S^*)/2\) on the vector-valued list equals \(D\), since \(\sum_j\|u_j\|^2=n\). Its kernel is the space of the two first harmonics above. The squared distance of the list to this kernel is at most \(D/g\). Apply the displayed three-term residual to the orthogonal remainder, bounding each entry by the norm of the full remainder. This proves (1). If \(D=0\), the list is a first harmonic. Its squared lengths are the values of a constant plus a linear combination of \(\cos(2jh)\) and \(\sin(2jh)\). These three sequences are independent for \(n\ge3\), so the unit lengths force \(b,b'\) to be orthonormal. In particular, \(D=0\) characterizes the regular arrangement in this cyclic ordering.

If \(A_j\) occurs and its run fails, some \(\langle e_{jl},x\rangle<-t\). This follows by subtracting the two endpoint contributions, whose sum is greater than \(2t\). For unit \(x\), every pair event therefore implies the full run whenever \(t>\sqrt{KD}\). For Gaussian \(x\) each such failure is bounded by a one-dimensional Gaussian tail with variance at most \(KD\). For \(t\ge0\), with \(L=2n(n-2)\), \(Z\sim N(0,1)\), and \(q_t(\rho)=\Pr(X>t,Y>t)\) for a standard Gaussian pair of correlation \(\rho\), disjointness gives, for \(D>0\),
\[
 \Pr(m_U(G)>t)\ \ge\ 2\sum_{j=0}^{n-1} q_t(\rho_j)
          -L\Pr(Z>t/\sqrt{KD}).                                         \tag{2}
\]
Other sign patterns can only increase the left side.

## Gaussian comparison near the regular orbit

For \(t\ge0\) and rotationally invariant input write \(R\) for the length of its projection into the two-dimensional plane of the pair, and \(\beta=\arccos(-\rho)\). Integrating angles in the wedge of aperture \(\beta\) gives the one-sector probability
\[
 q_t(\rho)=\frac1\pi\int_0^{\beta/2}\Pr(R\sin s>t)\,ds .                 \tag{3}
\]
For Gaussian input \(\Pr(R>r)=e^{-r^2/2}\). Differentiation at \(-1<\rho<1\) yields
\[
 q'_t(\rho)=\frac{e^{-t^2/(1+\rho)}}{2\pi\sqrt{1-\rho^2}}.
\]
It is positive and increasing for \(t\ge1\): the logarithmic derivative is \(t^2/(1+\rho)^2+\rho/(1-\rho^2)\), positive since for \(\rho<0\), \(-\rho(1+\rho)/(1-\rho)<1\). The tangent at \(\rho_*\) bounds \(q_t\) from below, also at the endpoints by continuity. Equation (2) gives a gain over \(V\) of at least
\[
 2D q'_t(\rho_*)-L e^{-t^2/(2KD)}.                                     \tag{4}
\]
It is strictly positive uniformly for \(0<D\le D_0\) once \(D_0>0\) is sufficiently small and \(t\) sufficiently large. Explicitly take \(1/(4KD_0)\ge1/(1-c)\); splitting the negative exponential into two equal factors reduces its ratio to \(D e^{-t^2/(1-c)}\) to at most \(4K/t^2\), since \(e^{-x}\le1/x\). For example, \(t\ge1\) and \(t^2>4\pi KL\sin h\) suffice in this neighbourhood. Here and below a list close to the orbit may first be ordered and signed to have small \(D\).

For moments put \(Q_p(\rho)=\mathbb E(\min(X,Y)_+)^p\), where \(x_+=\max(x,0)\). Integrating (3), or using the same angular wedge, gives
\[
 Q'_p(\rho)=\frac{\mathbb E R^p}{2\pi\sqrt{1-\rho^2}}
                   \left(\frac{1+\rho}{2}\right)^{p/2}.
\]
Its dependence on \(\rho\) is proportional to \((1+\rho)^{(p-1)/2}(1-\rho)^{-1/2}\), increasing for \(p\ge1\), so \(Q_p\) is convex and lies above its tangent at \(\rho_*\). Integrating (2) over **all** thresholds against \(p\,t^{p-1}dt\) is justified by finiteness of Gaussian moments and the layer-cake formula. It bounds the moment gain below by
\[
 2D Q'_p(\rho_*)-L(KD)^{p/2}\mathbb E(Z_+)^p .
\]
Coupling \(Z\) as one of the two Gaussian components gives \(\mathbb E(Z_+)^p\le\mathbb E R^p\). Shrink \(D_0\) until \(KD_0\le a^2/4\). For \(p\ge2\), \((KD)^{p/2}/(D a^p)\le (K/a^2)\,2^{-(p-2)}\). For \(p\ge2\) with \(2^{p-2}>\pi LK\sin h/a^2\), the gain is strictly positive at every \(0<D\le D_0\).

## Spherical comparison near the regular orbit

Let \(x\) be uniform on \(S^{d-1}\), \(d\ge3\), and \(s=\sin\alpha<a\). Order and sign a frame close to the regular orbit so that \(\sqrt{KD}<a/2\) and adjacent pairs are linearly independent. For \(a/2<s<a\), each pair event implies its run. For an adjacent angle \(\beta_j=\arccos\langle u_j,u_{j+1}\rangle\), write \(f_s(\beta)\) for the right side of (3) with \(t=s\), viewed as a function of the aperture. Since the projection radius \(R\) has positive probability in every open interval inside \((0,1)\), its derivative
\[
 f_s'(\beta)=\Pr(R\sin(\beta/2)>s)/(2\pi)
\]
is nondecreasing and strictly increasing on \(2\arcsin s<\beta<\pi\). The radius has no atoms in \((0,1]\) by spherical coordinates. The supporting line at \(h>2\arcsin s\) is strict at every \(\beta\ne h\), including the flat interval where \(f_s=0\). Its slope is positive. The path of adjacent arcs from \(u_0\) to \(u_n=-u_0\) has length \(\sum_j\beta_j\ge\pi=nh\). Therefore
\[
 \Pr(m_U(x)>s)\ge 2\sum_j f_s(\beta_j)\ge 2n f_s(h)=\Pr(m_V(x)>s).
\]
Equality requires \(\beta_j=h\) for every \(j\). Then \(D=0\) and (1) and its equality case give the regular orbit. In dimension two the projection radius is identically one and this strictness argument would fail.

## Uniform control away from the orbit

Fix the ambient dimension \(d\), using \(d=n\) for the Gaussian claims. Choose \(D_0\) as in the Gaussian estimates. Use the open set of lists admitting a signed order with \(D<D_0\) and \(|\rho_j-\rho_*|<(1-c)/2\) for every adjacent pair. This set contains the regular orbit. Its definition is independent of \(t,p,\alpha\). The pairs are linearly independent there, and \(\sqrt{KD}<a/2\). Thus the same neighbourhood works even when \(D\) tends to zero arbitrarily fast as the parameters change.

The complement is compact in \((S^{d-1})^n\). On it consider \(b(U)=\max_{\|x\|=1}m_U(x)\), continuous since \(m_U\) changes uniformly with \(U\). Theorem 1 of Jiang and Polyanskii applies on \(S^{d-1}\) in all the dimensions used here. If zones of half-widths \(\alpha_i\) cover, their full widths sum to at least \(\pi\). In the equality case their **normal lines lie in a common two-dimensional plane** and can be ordered cyclically there with successive gaps \(\alpha_i+\alpha_{i+1}\), including the closing gap. Apply this to the covering zones with common half-width \(\arcsin b(U)\). It follows that \(b(U)\ge a\). If \(b(U)=a\), their total width equals \(\pi\), so the cyclic gaps in that plane are all \(2\arcsin a=h\). This identifies the regular orbit up to signs, ordering and isometry. Conversely \(V\) attains \(a\) by planar geometry. Thus, if the complement is nonempty, \(b(U)\ge a+2\eta\) there for some \(\eta>0\). Each \(m_U\) is 1-Lipschitz in \(x\). The spherical cap of Euclidean radius \(\eta\) about a maximizer has a common positive measure \(b_0\) and \(m_U\ge a+\eta\) throughout it. [Jiang and Polyanskii, Theorem 1](https://arxiv.org/pdf/1703.10550)

For the spherical comparison these competitors have uncovered measure at least \(b_0\) at \(s<a\), whereas the regular uncovered measure \(2nf_s(h)\) tends to zero as \(s\uparrow a\) by (3). Choose the left endpoint with \(s_0=\sin(h/2-\epsilon_{n,d})>a/2\) and \(2nf_{s_0}(h)<b_0\), which gives strict comparison on the entire interval. For the moment comparison, radial independence cancels \(\mathbb E\|G\|^p\) on both sides. The directional moment for \(U\) is at least \(b_0(a+\eta)^p\), and the regular one at most \(a^p\).

Finally the Gaussian tail for \(U\) is at least \(b_0\Pr(\|G\|>t/(a+\eta))\). The regular tail is at most \(\exp(-t^2/(2a^2))\), since it needs a planar projection radius greater than \(t/a\). Using \(\|G\|\ge G_1\) gives \(\Pr(\|G\|>z)\ge\int_z^{z+1}e^{-v^2/2}\,dv/\sqrt{2\pi}\ge e^{-(z+1)^2/2}/\sqrt{2\pi}\). The bound with \(z=t/(a+\eta)\) strictly exceeds the regular bound after multiplication by \(b_0\) for all sufficiently large \(t\). Combining the compact-complement estimates with the local estimates proves the theorem.

## Literature and verification

Kunisky formulates the covariance comparison in Conjecture 3.1 and the spherical comparison in Conjecture 4.1. His example at \(n=4,p=2\) disproves the simplex form of Litvak's 2018 conjecture. The present moment theorem concerns the planar replacement. [Kunisky](https://arxiv.org/html/2605.02023v1)

The all-threshold comparison within rank two, local stability of moments for \(p>1\), and the signed-cycle operator already occur in the Evidence Press note. The November small-threshold manuscript treats arbitrary rank on a common interval at zero. The large-threshold and high-moment arguments here use the pair probabilities and the quantitative cost of a failed sector. The prior signed-cycle calculation is an antecedent of (1). The intrinsic-volume identity for the second moment is a further related result. [Local stability](https://doi.org/10.5281/zenodo.23453252) · [Small thresholds, proof and sources](https://github.com/mxym/math/pull/142) · [Intrinsic-volume manuscript](https://doi.org/10.5281/zenodo.22783390)

The exact checks exercise the interpolation identity, sectors, curvature and equality controls, including positive deficits smaller than \(2^{-4000}\). Run `python3 -E -B -O verify.py` from this directory. The accompanying literature notes document the operator attribution and the four completed ten-venue searches. [Sources and scope](sources.md)
