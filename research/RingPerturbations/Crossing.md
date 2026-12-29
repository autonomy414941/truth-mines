# From an approximate field to an exact crossing

Fix $h,I$ and a large allowed character as before. The operators $B_z$ act on the fixed complex $H^1$ space. The constants in this proof can be chosen uniformly on $I$.

## 1. A finite spectral interval

Choose $\epsilon>0$ so small that for the spectral subspace of $B_z$ on $[-2\epsilon,2\epsilon]$, (10) and (12) give
$$
            \|u\|_1\le C k\|\chi u\|_0,\qquad
               \langle u,B_z' u\rangle_1\le -c\|u\|_1^2             \tag{17}
$$
with $c>0$. This subspace has dimension at most $C_2 k^2$. Indeed, use the stationary coordinate frame on the compact principal support of $\chi$ and factor out the character. The remaining components of $\chi u$ have base $H^1$ norm bounded by $C_3\|u\|_1$ and may be extended by zero to a fixed two-dimensional flat torus. If their Fourier coefficients up to radius $M k$ all vanished, $\|\chi u\|_0\le C_4(Mk)^{-1}\|u\|_1$. Choose $M$ large in (17). Projection to those base coefficients is injective, giving the dimension bound. Thus this interval contains only finitely many eigenvalues, with multiplicity, and no continuous spectrum in its interior.

We detail elementary spectral consequences used below. The norm bound on $B_z'$ is some $L_0\ge1$. A finite cluster with a gap on each side can be followed on a short open interval by its spectral projection, which is $C^1$ by resolvent integration around the cluster. Use orthonormal bases varying by parallel transport of the projection, so that the basis derivatives are perpendicular to the moving subspace. For example solve the transport equation with generator $[P',P]$ for the orthogonal projection $P$. The derivative of the compressed matrix then has operator norm at most $L_0$, and is at most $-c$ times the identity while the cluster is in $[-2\epsilon,2\epsilon]$. By min-max the ordered eigenvalues have slopes between $-L_0$ and $-c$ in the sense of difference quotients. One may take small clusters at each distinct eigenvalue and use this statement through multiple eigenvalues too.

Consequently eigenvalues starting in $[-\epsilon,\epsilon]$ can be followed with multiplicity over distances at most $\epsilon/(2L_0)$, staying in the wider interval, limited only by the endpoints of $I$. To justify continuation, follow ordered values through a collision, always counting the full multiplicity of any cluster. At an accumulation of such neighborhoods the values have limits by the Lipschitz estimate. The limiting spectral projection around each distinct limit has room for all approaching values by norm continuity. The same cluster argument continues the ordered values. Equivalently, local lists of all eigenvalues in interior clusters glue by matching their order and retaining coincident entries, including additional neighboring entries when a cluster grows. This proves the continuation for any selected finite list and bounds the dimension used at a collision by the actual eigenspace dimension there.

In particular a spectral value of magnitude $\eta<\epsilon$ reaches zero within $\eta/c$ in the appropriate direction when this distance is allowed. All zero crossings are isolated since the cluster at a zero decreases strictly and there is an adjacent gap. On a subinterval of sufficiently small fixed length the total crossing multiplicity is $O(k^2)$. Indeed every branch through a zero there can be continued back to the left endpoint, staying in $[-\epsilon,\epsilon]$. Following the ordered lists backwards uses distinct entries there, since a branch cannot cross zero twice. The same conclusion follows by counting the decreases in the number of positive eigenvalues carried by those lists. Cover $I$ by finitely many such subintervals for the upper bound.

## 2. A local phase and a physical polarization

Fix a negative $z_0$ in the interior of $I$. In a small principal base rectangle with $U+W<0$ choose $d_0$ such that
$$
                    U(X)<d_0,\qquad W(v)<-d_0 .
$$
Define the smooth phase $\varphi=\phi-h\psi+\varphi_X(X)+\varphi_v(v)$ by
$$
             \varphi_X'=\sqrt{(d_0-U)/P},\qquad
             \varphi_v'=\sqrt{(-d_0-W)/Q}.
$$
Only $\exp(ik\varphi)$ needs to be single valued. By (14) the covector $d\varphi$ is null. The joint kernel of $E_2,D_1$ on that covector has constant complex dimension five. Take a smooth nowhere zero invariant polarization $a(X,v)$ on a smaller rectangle, by choosing a local frame of the kernel of this constant rank matrix. With a nonzero compactly supported smooth cutoff $\eta$ there, define
$$
                    u_k=e^{ik\varphi}\eta a .
$$
Use the fixed identification at $z_0$. When (4) is integrated by parts to a differential equation on this rectangle, the leading $k^2$ term vanishes. The residual in the order zero norm is $O(k)$ and $\|u_k\|_1\gtrsim k$. Taking the dual norm by (3) gives
$$
                      \|B_{z_0}u_k\|_1\le (C/k)\|u_k\|_1 .        \tag{18}
$$
By the spectral theorem some spectral value lies within $C/k$ of zero. By §1 it is an eigenvalue and reaches zero within $O(k^{-1})$. This proves the required crossing, with no tensor separability assumption.

## 3. A lower bound on the total dimension

Fix a subinterval with a negative point $z_0$ strictly inside it. In the same rectangle replace the cutoff by rescalings of one fixed smooth bump on pairwise disjoint discs of radius $M/k$, with $M$ a large constant. One can fit $\ge c_M k^2$ such discs. The strong residual in the order zero norm now costs at most
$$
            C\big(k+k^2/M+k^2/M^2\big)\|u_k\|_0 .
$$
Indeed up to two derivatives can hit the bump, while $a$ and the phase are fixed and $|a|$ has a positive lower bound. The same estimate holds on the entire span by disjointness before taking the dual norm. Hence on this span $\|B_{z_0}u\|_1\le C(1/k+1/M)\|u\|_1$. Fix $\delta<\epsilon$ with $\delta/c$ smaller than the distances to both ends of the subinterval and than $\epsilon/(2L_0)$. Choose $M$ and then $k$ large enough to make the last ratio strictly less than $\delta$. The spectral projection on $[-\delta,\delta]$ is injective on the span. All these eigenvalues cross zero on the subinterval, using the appropriate direction for each sign. Counting coincident crossings with their eigenspace dimension gives the asserted lower bound. The next step checks that the kernel consists of actual vacuum perturbations and that none of these dimensions is lost to gauge.
