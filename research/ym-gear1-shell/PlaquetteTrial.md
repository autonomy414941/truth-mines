# The signed replica estimate VI. A uniform upper bound on the physical transfer gap from a single spatial plaquette

This supplies a lower bound on an excited eigenvalue, uniform even at arbitrarily large Wilson coupling. In the next step it permits integer times in a relative spatial comparison. It is independent of the small replica trigger. As an **upper** bound on the gap it implies no mass gap.

## 1. Result

Use the ordinary isotropic SU(2) Wilson law with coupling \(b>0\), link Haar probability and face log weight \(b\,\mathrm{Re}(P)\) using unit quaternions. On a periodic spatial three-box with integer sides at least three let \(\lambda_0,\lambda_1\) be the highest and next physical eigenvalues, with no extra sector projection. Then
\[
 \boxed{\quad \frac{\lambda_1}{\lambda_0}\ \ge\
    \frac1{4877}\exp\!\left(-\frac{196}{3}\max(1,1/b)\right).
 \quad}                                                                          \tag{1}
\]
In particular for **all** \(b\ge1\), \(-\log(\lambda_1/\lambda_0)<74\). The same lower ratio holds for the top excitation in zero electric flux. No limit, area law, weak-field expansion or ultraviolet hypothesis is used.

The trial is the half trace f of one spatial plaquette, centered on the ground law. The useful point is to expose only its four links. For that fixed number of links we can bound a heat loss via the Dirichlet energy of a locally tilted wave function.

## 2. Positive separation on all other links

On the full Hilbert space with Haar measure write \(M\) for the spatial multiplier with half the face action in the exponent, \(K\) for the tensor product of probability convolution kernels \(k_b(u,v)\) proportional to \(e^{b u\cdot v}\) on \(S^3\). The unprojected positive operator \(MKM\) has a strictly positive simple top vector \(\psi\), which is gauge invariant by uniqueness. It is also invariant under the electric center symmetries. The physical transfer acts by this operator on invariant vectors, up to an irrelevant scalar.

Set \(g=f-a,\ a=\int\psi^2 f\) with \(\int\psi^2=1\), \(W=M\psi\). The trial \(g\psi\) is physical, in zero electric flux, nonzero and orthogonal to the vacuum. Its normalized quotient divided by the vacuum eigenvalue is
\[
            \frac{\langle gW,K(gW)\rangle}{\langle g^2W,KW\rangle}.               \tag{2}
\]
On every link outside the chosen four, factor the kernel as an integral of **nonnegative** rank-one kernels. For instance, for standard normal z in four real dimensions integrate \(e^{\sqrt b\,z\cdot u}e^{\sqrt b\,z\cdot v}\), adjusting the common positive constant. After integrating the external links, numerator and denominator of (2) are the corresponding integrals of
\[
                      \langle gw,K_4(gw)\rangle,\qquad
                      \langle g^2w,K_4w\rangle ,
\]
where \(K_4\) is the product on the four links and w the positive external average of W at those auxiliary variables.

In each one of the four link coordinates x, with the other three fixed, w is a positive mixture of \(e^{v\cdot x}\) with \(|v|\le5b\). Indeed \(W=M^2 K W/\lambda_0\) in these units. The four incident spatial plaquettes give fields of length b, and the incoming temporal kernel gives one more. Integration over the remaining variables preserves a positive mixture. Thus with \(\Delta\) the nonpositive Laplace operator on the unit three-sphere, \(\Delta\log w\ge-15b\), by differentiating and retaining the nonnegative variance. Also \(w^2\) is a mixture with lengths at most \(10b\).

## 3. Local Dirichlet bound

Put \(B=\max(b,1)\). In each link f is \(l\cdot x\) with \(|l|=1\), also for a reversed link. First use probability on \(S^3\) with density proportional to \(e^{\theta\cdot x}\), \(h=|\theta|\le10b\). Write \(V=\operatorname{Var} f,\ J=\mathbb E|\nabla f|^2\). We have
\[
       J\ge3/(4+h),\qquad J\le(3+2h)V,\qquad V\ge3/(322 B^2).                   \tag{3}
\]
For the first bound, \(3\mathbb E f^2\le(1+h)J\). Indeed integrate by parts using \(\Delta f=-3f\). The extra term is \(\mathbb E f\langle\nabla f,\nabla(\theta\cdot x)\rangle\), bounded above by \(hJ\). For l parallel to the field this follows from \(|f|\le1\). For perpendicular l one can use \(3\mathbb E f^2\le J\) directly, since \(\mathbb E f^2=(1-\mathbb E(\hat\theta\cdot x)^2)/3\le1/4\). The parallel square has mean at least its uniform mean by weighting the absolute coordinate by increasing cosh. Cross terms vanish by reflection. The zero field case is immediate.

Use the symmetric diffusion \(D=\Delta+\nabla(\theta\cdot x)\cdot\nabla\). The integrated Bochner identity on the sphere gives
\[
 \mathbb E(D f)^2
 =\mathbb E[3 f^2+(2+\theta\cdot x)|\nabla f|^2]\le(3+2h)J
\]
since the Hessian of a coordinate is minus the coordinate times the metric. Now \(J=-\mathbb E((f-\mathbb E f) D f)\) gives the second bound of (3). The last follows by multiplication.

Writing \(\delta=\mathbb E f-a\), we obtain
\[
 \mathbb E(|\nabla g|^2+3gf)
       \le 26 B V+\sqrt{966}\,B|\delta|\sqrt V
       \le34 B\mathbb E g^2.
\]
Use \(3|\mathbb E f|\le3\), (3), and \(966\le4\cdot8\cdot34\). These inequalities apply after mixing for \(w^2\), since the final comparison uses uncentered \(\mathbb E g^2\) with fixed a. Integration by parts gives exactly
\[
 \int|\nabla(gw)|^2
     =\tfrac12\int w^2 (|\nabla g|^2-g\Delta g-g^2\Delta\log w)
     \le \tfrac{49}2 B\int w^2g^2
\]
per link. Hence the four-coordinate Dirichlet ratio is at most \(98 B\).

## 4. Heat and denominator

On spherical harmonics of degree j the normalized Wilson kernel has multiplier \(I_{j+1}(b)/I_1(b)\) by integrating the SU(2) character, with Laplace cost \(j(j+2)\). For \(\nu\ge1\),
\[
     I_{\nu+1}/I_\nu\ge e^{-\mathrm{arsinh}((\nu+1)/b)}
                           \ge e^{-(\nu+1)/b}.
\]
Indeed the ratios decrease with the order, and \(I_\nu-I_{\nu+2}=2(\nu+1)I_{\nu+1}/b\) gives the positive quadratic root bound. For integer orders the needed log concavity follows also by convolving \((b/2)^j/j!\) on nonnegative integers with its reflection. Each has nonnegative order-two Toeplitz minors by the ratios and interval support, preserved by the two-row determinant formula and limits. Thus the multiplier is at least \(e^{-j(j+3)/(2b)}\ge e^{-2j(j+2)/(3b)}\). Apply Jensen to the product spectral measure of gw. The numerator in §2 is at least \(e^{-196B/(3b)}\|gw\|_2^2\).

For the denominator use symmetry and the positive kernel to bound it by
\[
      \|gw\|_2^2+\tfrac12\int w(x)^2 K_4(x,dy)(f(y)-f(x))^2\,dx .               \tag{4}
\]
Indeed symmetrize the excess over the numerator and apply \(2w(x)w(y)\le w(x)^2+w(y)^2\). Write \(q=I_2/I_1,\ r=I_3/I_1=1-4q/b\). Since \(f^2-1/4\) has degree two in each link,
\[
 K_4[(f(y)-f(x))^2](x)
   =\tfrac{1-r^4}4(1-f(x)^2)
       +\big(\tfrac54-2q^4+\tfrac34r^4\big) f(x)^2
   \le \tfrac4B (1-f(x)^2)+\tfrac{90}{B^2}.
\]
For \(b<1\) this is trivial. Otherwise \(1-q\le3/(2b)\), since the law of \(1-u_0\) for one step from identity is the gamma density of shape \(3/2\) and rate b tilted by the decreasing factor \((2-t)_+^{1/2}\). Expand the second coefficient with \(q^4\ge1-4(1-q)\) and \((1-4q/b)^4\le1-16q/b+96q^2/b^2\). The result is at most \(12(1-q)/b+72/b^2\).

Use \(1-f^2=|\nabla f|^2\) in just one link. By (3) its expectation under each component of the squared mixture is at most \(23B\,\mathbb E g^2\), and \(1\le(322 B^2/3)\mathbb E g^2\). Thus (4) is at most \([1+(4\cdot23+90\cdot322/3)/2]\|gw\|_2^2=4877\|gw\|_2^2\). Integrating over the auxiliary variables proves (1).

The short check is for the rational constants and final exponential only.
