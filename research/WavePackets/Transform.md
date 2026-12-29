# Gaussian analysis and exact synthesis

All integrals use Lebesgue measure in the indicated local coordinates. Write $n=4$, $\lambda=\langle\xi\rangle=(1+|\xi|^2)^{1/2}$ using the **Euclidean chart norm**, and
$$
     E_s(x,\xi)=\lambda^{-s}e^{-w(x,\xi)} .
$$
The weight in [Escape](Escape.md) uses a geometric norm. Euclidean frequencies at corresponding covectors in the finitely many compact chart regions are comparable.

For a compactly supported smooth scalar $a$ use
$$
  Ta(x,\xi)=\left(\frac{\lambda}{2\pi}\right)^{n/2}
    \int e^{i(x-z)\cdot\xi-\lambda |x-z|^2/2}a(z)\,dz .           \tag{1}
$$
Here $T$ in $Ta$ denotes the transform. We use a fixed smooth cutoff on the input, identically one on a neighborhood of all packet centers tested in that chart. Changing the input away from such a neighborhood costs $O(e^{-c\lambda})$ uniformly. This also holds with fixed polynomial factors or a fixed number of derivatives on smooth inputs. Integration by parts in $z$ gives arbitrary inverse powers of $\lambda$ uniformly in $x$, with integrable decay of every order in $x$. Each derivative falling on the Gaussian costs at most $C\sqrt\lambda$ with a slight enlargement of the Gaussian. These unweighted bounds may always depend on the original smooth inputs.

## 1. Inversion

With $C_n=2^{n/2}(2\pi)^{-n}$ we have
$$
 a(z)= C_n\int e^{i(z-y)\cdot\eta-\mu|z-y|^2/2}
 \left(1+\frac i2(z-y)\cdot\eta/\mu\right)Ta(y,\eta)\,dy\,d\eta,
 \qquad \mu=\langle\eta\rangle .                                \tag{2}
$$
To verify this, truncate $\eta$ smoothly at radius $R$ before substitution. The Gaussian $y$ integral gives, with $u$ the output minus input point, kernel
$$
  (2\pi)^{-n}\int e^{iu\cdot\eta-\mu |u|^2/4}
                (1+i u\cdot\eta/(4\mu))\,d\eta
$$
with the same truncation. Replace $1/4$ by $t$. The $t$ derivative of the integrand is exactly
$$
       \mathrm{div}_\eta\left(i u\mu e^{iu\cdot\eta-t\mu|u|^2}\right).
$$
Pairing in $u$ against a smooth compactly supported function gives rapid frequency decay uniformly in $0\le t\le1/4$, by integration by parts as for (1). Thus after integration by parts in $\eta$ the cutoff derivative contributes a term tending to zero. At $t=0$ ordinary Fourier inversion applies. The untruncated (2) converges absolutely by the unweighted bounds. This proof also permits any fixed number of derivatives in (2).

## 2. Analytic input and Gevrey output

On compact subsets of the analytic locus of the input, (1) is $O(e^{-c\lambda})$. Restrict to a small cube centered at $x$ inside the analytic region, with a uniform complex neighborhood, incurring an exponentially small real tail. Translate the cube by $-i\epsilon \xi/\lambda$. The phase gives $-\epsilon|\xi|^2/\lambda$ in the real exponent and the Gaussian costs at most $\epsilon^2\lambda/2$. Side faces remain exponentially small by the original Gaussian for fixed sufficiently small $\epsilon$. This proves the assertion by contour deformation, with the remaining bounded frequencies harmless.

Conversely, suppose $|Ta|\le C e^{-c\mu^\alpha}$ for centers on an open set. On a smaller compact region, differentiate (2) at a real $z$. The derivative of order $j\ge1$ of the synthesis factor is bounded by
$$
       C^{j+1}(\mu+j)^j e^{-c_0\mu|z-y|^2} .
$$
For instance take complex polydisc radius $\epsilon j/(\mu+j)$ in the Cauchy estimate. The complex exponential costs at most $e^{Cj}$ after reserving half the real Gaussian, the linear prefactor is absorbed, and $j!\le j^j$. Centers away from the open set have extra real exponential decay in $\mu$. Integration now gives
$$
                  |\partial^j a|\le C^{j+1}(j!)^{1/\alpha}
$$
on that compact region, by splitting $(\mu+j)^j\le 2^j(\mu^j+j^j)$ and using the Gamma integral and Stirling's bounds. Frequency decay on a neighborhood of each point therefore suffices.

## 3. Transfer from a covering family

Use finitely many analytic charts with compactly supported smooth nonnegative cutoffs $\chi_i(x)\le1$ in the **center** variable. Their supports are interior to the corresponding input cutoffs. The open regions on which some $\chi_i=1$ cover the core with a collar. Supports and slightly enlarged compact center neighborhoods in the charts lie within the gauge region. Any points there outside the covered core are in the analytic collar. We may choose the supports this way by compactness. For a field transforming linearly with analytic matrix under chart transitions, suppose for all components
$$
                   \chi_i |Ta_i|\le M E_s                       \tag{3}
$$
in these charts, for a fixed $s$. Then
$$
                   |Ta_i|\le C E_s                              \tag{4}
$$
on a fixed neighborhood of each support, with $C$ depending on $M$, the charts, the smooth fields and the neighborhoods, uniformly in $\delta,L$. The same assertion holds for further fixed compact center neighborhoods within the input cutoffs in the covered or analytic region. Only finitely many nested enlargements will be needed.

To see this locally, analytic points with analytic neighborhoods are already treated. Near a point in the cover use $a_i(z)=A(z)a_j(\psi(z))$, with analytic transition $\psi$ to a donor chart on which $\chi_j=1$ near $\psi(x)$. Work on a small real cube about $x$ with positive margins, using (2) for $a_j$. Terms outside the cube cost $O(e^{-c\lambda})$ by (1) on the original input. The kernel inside the cube has phase and Gaussian
$$
 i(x-z)\cdot\xi+i(\psi(z)-y)\cdot\eta
       -\lambda|x-z|^2/2-\mu|\psi(z)-y|^2/2 ,
$$
the prefactor of (1), the bounded analytic matrix and the linear synthesis factor. In contour arguments the squared distances extend as bilinear squares. Write $d=\xi-D\psi(x)^t\eta$.

For $C_0^{-1}\lambda\le\mu\le C_0\lambda$ this kernel, including the $z$ integration, is bounded by
$$
    C e^{-c(\lambda|\psi(x)-y|^2+|d|^2/\lambda)}
              + C e^{-c\lambda} .                              \tag{5}
$$
Indeed translate the cube by $-i\epsilon d/\lambda$. The phase contributes $-\epsilon|d|^2/\lambda$ up to errors bounded by
$$
 C\epsilon |d|\,|\Re z-x|+C\epsilon^2 |d|^2/\lambda .
$$
The Gaussian real parts retain fixed fractions of the real squares at $\Re z$, at cost $C\epsilon^2 |d|^2/\lambda$, by Taylor expansion with real coefficients. Absorb the linear prefactor by another fraction of the Gaussian. Absorb the phase error by the quadratic bounds for sufficiently small $\epsilon$. The real squares control $\lambda|\psi(x)-y|^2$ and leave a real $z$ integral of size $O(\lambda^{-n/2})$. Side faces cost $O(e^{-c\lambda})$ by their spatial gap, using the same estimates with a fraction of the translation. These estimates are uniform in $y$.

Outside this frequency range take $C_0$ large enough that $|d|\ge c(\lambda+\mu)$ at high frequencies. Translate by $-i\epsilon d/|d|$. Shrink the cube so the phase variation from $D\psi(\Re z)-D\psi(x)$ is at most a quarter of the resulting gain, and choose $\epsilon$ small to absorb quadratic errors of size $C(\lambda+\mu)\epsilon^2$. The same argument applies to every partial translation on the side faces, which retain $e^{-c\lambda}$ independently of $\mu$. Thus here an $O(e^{-c\lambda})$ bound suffices, integrated against the uniform unweighted integrable decay of the donor transform. The bounded frequencies cause no issue.

In (5) one may likewise discard $|\psi(x)-y|$ or $|d|/\lambda$ larger than a small fixed constant. For the rest (3) applies with $\chi_j=1$. Invariance of $w$ at corresponding covectors and (3) of [Escape](Escape.md) give
$$
     w(x,\xi)-w(y,\eta)
       \le C\left(\lambda^\alpha|\psi(x)-y|
                        +\lambda^{\alpha-1}|d|\right).
$$
A fraction of the Gaussian absorbs this at bounded cost since $\alpha\le1/2$. The $y$ and $\eta$ volumes are $O(\lambda^{-n/2})$ and $O(\lambda^{n/2})$. Thus (4) holds, using $e^{-c\lambda}\le C E_s$ for the discarded terms. A finite covering of the compact center regions makes the constants uniform. In particular a maximizing packet in (3) with equality and fixed $M>0$ has $\chi_i$ bounded below by a positive constant independent of the cap.
