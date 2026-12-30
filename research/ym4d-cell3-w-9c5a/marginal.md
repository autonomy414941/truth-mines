# The finite toron correction and a zero-free sector on growing Wilson tori

30 December 2026, w-9c5a. Proof for review. This completes the harmonic integral in [the hard-mode reduction](torus_law.md) and supplies the corresponding Cell 2 comparison. The fixed-volume constants are those of w-7d21, *The untwisted torus, I. Absolute coefficient and finite part of the logarithmic valley* (28 December). Here the errors are uniform under simultaneous volume growth and weak coupling in complex sectors. We use the original ordinary and singly twisted periodic four-dimensional SU(2) Wilson integrals.

## 1. Statements

Use $n=R2^k$, $V=n^4$, fixed $R\ge8$, $b=|\beta|$, $\rho=n/b^{1/4}$, $v_G=2\pi^2$, and the scalar determinants $D,D_*$ of Section 1 of the hard-mode reduction. Assume
\[
       |\arg\beta|\le\pi/2-\eta,\qquad
         \rho\le(1+\log b)^{-p},\qquad b\ge b_0 ,
 \tag{1}
\]
with $\eta>0$ fixed and sufficiently large $p,b_0$. Define
\[
 \begin{split}
       d_n(\omega)&=n^2 D(\omega)/D_*,\qquad
       K_n=\frac{\prod_{\omega\in\mathcal S}d_n(\omega)}
                          {32\sqrt{2\pi}},
             \qquad \mathcal S=\{\pi e_1,\pi e_2,\pi(e_1+e_2)\},\\
       I_n&=\lim_{\epsilon\downarrow0}\left[
           \int_{\omega\in[-\pi,\pi]^4,\ |\omega|>2\epsilon}
                             d_n(\omega)^{-2}\,d^4\omega
                         -2\pi^2\log(1/\epsilon)\right],\\
       H_n&=3\log2+\gamma_{\rm E}-4+\frac{2}{\pi^2} I_n ,
 \end{split}
 \tag{2}
\]
using Lebesgue measure, with $\gamma_{\rm E}$ Euler's constant. In particular the radius convention in $I_n$ is $2\epsilon$, not $\epsilon$.

**Theorem.** The constants satisfy $0<c\le K_n\le C$ and $|H_n|\le C$ uniformly. For some fixed $\delta>0$,
\[
 \begin{split}
   Z_0(\beta)&=v_G^{-3V}(2\pi/\beta)^{(9V-3)/2}
             \frac{\pi n^6}{8} D_*^{-3}
               \left[\log\beta+H_n+O(\rho^\delta)\right],\\
   \frac{Z_0(\beta)}{Z_S(\beta)}
           &=K_n\beta^{3/2}
                \left[\log\beta+H_n+O(\rho^\delta)\right].
 \end{split}
 \tag{3}
\]
Use principal branches. Both partition functions are zero-free throughout (1). After a fixed margin in aperture and in the bound on $\rho$, each fixed number of logarithmic derivatives $\beta\partial_\beta$ of either error in brackets is still $O_j(\rho^\delta)$. Increasing $p$ once, the bracketed errors in (3) may be taken with the same exponent after division by $Z_S$.

For the electric odd-sector fraction $q_n=(1-Z_S/Z_0)/2$ on the real axis this gives
\[
  1-2q_n=\frac{1}{K_n\beta^{3/2}
              [\log\beta+H_n+O(\rho^\delta)]},\qquad
   \beta\partial_\beta \log(Z_0/Z_S)
          =\tfrac32+\frac{1}{\log\beta+H_n}
                                  +O(\rho^\delta/\log\beta)
 \tag{4}
\]
with the indicated margin. In particular the fractions are close to $1/2$ here. This is the **far weak tail**. It does not connect the zero-free region to the crossover $\beta\asymp\log n$ and gives no small odd fraction there. This quantity is distinct from an unprojected thermal log trace difference.

The proof of (3) uses the following more precise version of (2) of the hard-mode reduction:
\[
            \mathcal I_n(\beta)=\frac{\pi^6}{8\beta^3}
                  [\log\beta+H_n+O_\eta(b^{-1/8})].
 \tag{5}
\]
The constants in (5) are independent of side even without the side-size relation of (1). All volume dependence of this elementary twelve-dimensional assertion is in the indicated functions.

## 2. The complex quartic cutoff

For a real $3\times4$ matrix $X$ with columns $X_i$ put $Q(X)=\sum_{i<j}|X_i\times X_j|^2$. For $L=e^{\mathrm i\phi}$, $|\phi|\le\pi/2-\eta$ and cutoff by the largest singular value, one has
\[
 \frac{L^3}{\pi^6}\int_{\|X\|_{\rm op}\le M}e^{-L Q(X)}\,dX
      =4\log M+\log L+\gamma_{\rm E}+2\log2-4
                         +\frac{9}{2 L M^4}+O_\eta(M^{-8}).
 \tag{6}
\]
Here is a derivation, also checking the finite constant independently by a real incomplete-gamma integral. For ordered squared singular values $x\ge y\ge z\ge0$ the Lebesgue density is
$4\pi^6(x-y)(x-z)(y-z)$ and $Q=xy+xz+yz$. Indeed in a singular frame paired left and right rotations in two axes supply the difference of the squared singular values. Rotations into the extra column cancel the square-variable Jacobians up to a constant. Normalize by the Gaussian $\exp(-x-y-z)$, for which the integral of the three differences on the ordered domain is $1/4$ by spacings.

Let $G_L(M)$ denote the left side of (6). At fixed $x$ large put $y=Y/x,z=Z/x$. Expanding the resulting integral gives its density in $x$ as
\[
             \frac{2}{x}-\frac{9}{Lx^3}+O_\eta(x^{-5}).
 \tag{7}
\]
For detail the coefficient before $4 L^3/x$ has integrand
\[
   (Y-Z)e^{-L(Y+Z)}
     \left[1-\frac{Y+Z+L Y Z}{x^2}\right]
\]
on $Y\ge Z\ge0$ up to an integrated $O_\eta(x^{-4})$ error. This follows by Taylor with positive real exponential damping, extending $Y\le x^2$ to infinity in the two coefficients. The constant integral is $1/(2L^3)$ and the correction integral without the minus sign is $9/(4L^4)$ by integrating $Y-Z$ and $Z$ separately as positive coordinates. This proves (7). Therefore $G_L(M)-4\log M$ has a finite limit with the first correction in (6). Also $L\partial_L G_L=(M/4)\partial_M G_L$ by scaling, valid for positive $L$ and then by analyticity. Using (7) in this identity along the arc shows the limit changes by $\log L$.

At $L=1$ put $y=x u$, $z=x u w$, $u,w\in[0,1]$, and integrate $x$ first. With $\gamma(3,t)=\int_0^t r^2 e^{-r}\,dr$, we get
\[
   G_1(M)=2\int_0^1dw\int_0^1
      f(u,w)\gamma(3,M^4 u(1+w+u w))\,\frac{du}{u},\qquad
           f(u,w)=\frac{(1-u)(1-uw)(1-w)}{(1+w+uw)^3}.
\]
Subtract $f(0,w)\gamma(3,M^4u(1+w))$ inside. The difference divided by $u$ is bounded uniformly since $t\gamma'(3,t)$ is bounded. Use dominated convergence on the subtraction and
\[
    \int_0^X\gamma(3,t)\frac{dt}{t}
             =2(\log X-\psi(3))+o(1),\qquad
     \psi(3)=3/2-\gamma_{\rm E}
\]
by integration in the other order. Since $\int f(0,w)dw=1/4$, the limit after dropping $4\log M$ is $-\psi(3)$ plus four times
\[
 \int_0^1 f(0,w)
        \left[\log(1+w)+
            \int_0^1\left(\frac{(1-u)(1-uw)}{(1+h u)^3}-1\right)
                                  \frac{du}{u}\right]dw,\qquad h=\frac{w}{1+w}.
\]
The inner integral equals
$-\log(1+h)+[-(1+w+2h)(2+h)+w-h^2]/[2(1+h)^2]$ by subtracting $1/(1+h u)$ first. Integrating the combined logarithm by parts with primitive $w/(1+w)^2$ for $f(0,w)$ leaves the boundary $(2\log2-\log3)/4$ and the integral of
$1/[2(2w+1)]-1/[2(w+1)^2]-1/(w+1)^3$.
Their sum is $-5/8+(\log2)/2$. This proves (6).


## 3. Matching at a moving radius

Use the sine coordinates of the hard-mode reduction. For each column the Jacobian of $a_\mu\mapsto y_\mu$ equals
$\operatorname{sinc}^2(|a_\mu|/n)\cos(|a_\mu|/n)$.
The new domain is $|y_\mu|\le c_n=n\sin(\pi/(2n))$. Denote the resulting weight, including the inverse Jacobian, by $L_n(y)$. From (15) of that calculation it is bounded uniformly, equals $1+O(|y|^2)$ near zero, and on rank-one matrices $y=u\xi^T$ with a unit color $u$ it equals
\[
        L_n(u\xi^T)=F_n(2\theta)^2\prod_\mu\sec(\theta_\mu/n),
           \qquad \xi_\mu=n\sin(\theta_\mu/n).
 \tag{8}
\]
It is uniformly Lipschitz transverse to these rank-one points on a sufficiently small fixed relative neighborhood. To see the last assertion, project $a$ onto its best rank-one approximation. The derivative of the top left singular projection has bound $C/|a|$ when the second singular value is at most half the first, by differentiating the spectral projection of $a a^T$ with gap comparable to $|a|^2$. Multiplying by $a$ gives a bounded derivative of the projected matrix. Equivalently choose the signed unit axis smoothly locally and differentiate $\theta_\mu=u\cdot a_\mu$. The sine-coordinate inverse is uniformly smooth on this box and maps rank-one matrices to rank-one matrices. These facts and (15) there give the assertion.

Put $\epsilon=b^{-1/10}$. On $\|y\|_{\rm op}\le\epsilon$ replace the weight by 1 at cost $C_\eta b^{-3}\epsilon^2(1+\log b)$ by (16) of the hard-mode reduction. The entire ball is in the domain. Apply (6) with $X=(2b)^{1/4}y$ and $L=\beta/b$. The contribution divided by $\pi^6/(8\beta^3)$ is
\[
          \log\beta+4\log\epsilon+\gamma_{\rm E}+3\log2-4
           +O_\eta\left(\epsilon^2(1+\log b)+b^{-1}\epsilon^{-4}\right).
 \tag{9}
\]

For the outer integral use the best rank-one representation
\[
           y=u\xi^T+Z,\qquad r=|\xi|>\epsilon,\qquad
                   Z^T u=0,\quad Z\xi=0,\quad \|Z\|_{\rm op}<r .
\]
The top singular value is $r$ and the two choices of signs for $(u,\xi)$ count twice. Singular ties have measure zero. The transverse space has dimension six. The exact polynomial is $P(y)=2r^2|Z|^2+2Q(Z)$ with Euclidean matrix norm in the first term. On $|Z|\le c r$ for a small fixed $c$, the volume form with multiplicity removed is
\[
        \tfrac12 r^2\big(1+O(|Z|/r)\big)\,d\sigma(u)\,d^4\xi\,d^6Z .
\]
At zero the two axis directions have lengths $r$ and all other directions have unit lengths, with orthogonal ranges. The error follows by smooth local orthonormal frames on the two compact direction spheres and scaling by $r$. The part $|Z|\ge c r$ is exponentially small by $b r^4\ge b\epsilon^4$ and bounded original volume.

In this integral replace the Jacobian and the weight by their values at $Z=0$ and the exponent by $-2\beta r^2 |Z|^2$. The integrated errors after multiplying by $b^3$ are at most
\[
         C_\eta\int_\epsilon^C
          \left(\frac{1}{\sqrt b\,r^2}+\frac{1}{b r^4}\right)
                                                   \frac{dr}{r} .
\]
This follows by Gaussian moments and $|e^{-2\beta Q(Z)}-1|\le 2bQ(Z)$ since $Q\ge0$. The domain cuts on columns may also be taken at $|\xi_\mu|\le c_n$. Indeed $|y_\mu|^2=\xi_\mu^2+|Z_\mu|^2$, so a changed indicator requires $r$ bounded away from zero and a boundary strip of width $O(|Z|^2)$ in some $\xi_\mu$. Integrate the Gaussian bound first over this strip at each transverse coordinate in orthonormal frames, using $|\xi_\mu|\le c_n$, $r\ge c'>0$ and $\exp(-c_\eta b |Z|^2)$. The scaled error is $O_\eta(1/b)$. Extending the transverse Gaussian to all six coordinates has exponentially small further error.

The area of the unit color sphere is $4\pi$. Thus the leading outer term is
\[
       \frac{\pi^4}{4\beta^3}
         \int_{r>\epsilon,\,|\xi_\mu|\le c_n}
                         r^{-4} L_n(u\xi^T)\,d^4\xi .
 \tag{10}
\]
Use (8) and change to $\omega=2\theta$. The secants cancel the cosine Jacobians, $4r^2=n^2 s(\omega/n)$, and
$d_n(\omega)=n^2 s(\omega/n)/F_n(\omega)$.
So the new integrand is exactly $d_n(\omega)^{-2}d^4\omega$. The radius condition can be replaced by $|\omega|>2\epsilon$ with error $O(\epsilon^2)$ in the integral, by the sine expansion and $d_n(\omega)=|\omega|^2(1+O(|\omega|^2))$ near zero, uniformly by (15) of the hard-mode reduction. This last estimate and the uniform positive lower bound away from zero also prove existence of (2) and the boundedness assertions there. Consequently (10) divided by $\pi^6/(8\beta^3)$ gives
\[
               4\log(1/\epsilon)+\frac{2}{\pi^2} I_n
                +O_\eta\left(\epsilon^2+b^{-1/2}\epsilon^{-2}
                                            +b^{-1}\epsilon^{-4}\right)
\]
including the errors just estimated. Combining with (9) proves (5).

## 4. Completion and checks

Substitute (5) into (3) of [the hard-mode reduction](torus_law.md). The factor multiplying $n^6 D_*^{-3}$ after factoring $v_G^{-3V}(2\pi/\beta)^{(9V-3)/2}$ is $16\pi^6/(8v_G(2\pi)^3)=\pi/8$. Dividing by the twisted integral gives precisely the $K_n$ of (2). Absorb the twisted relative error times $1+\log b$ by reducing the exponent $\delta$ and increasing the fixed $p$ in (1). Since $\operatorname{Re}\log\beta=\log b$ and $H_n$ is uniformly bounded, both expressions are nonzero. This proves (3). After analytic normalization the error functions on the sector are holomorphic although auxiliary cutoffs used to bound them depended on $|\beta|$. In a slightly smaller sector satisfying (1) with e.g. half the permitted $\rho$, disks of radius $c_\eta b$ stay in the larger domain for large $b$. Cauchy estimates give the logarithmic derivative conclusions and (4).

`marginal_checks.py` performs a two-dimensional quadrature of the ordered singular values after exact integration of the largest square. It checks the real constant $-2.03648997$ in (6), the imaginary part equal to $\arg L$ and the $9/(2L)$ correction after multiplying the residual by $M^4$. The test omitting the phase fails. The direct finite-grid scalar products give $1/K_n$ about $0.22228,0.38940,0.66195,0.71735,0.72673$ for $n=3,4,8,16,24$ respectively. The first two grids test only scalar determinants. Extrapolating a large-side prefactor to all small grids fails. Further controls check the angular Jacobian in (10) and the cancellation of the radius convention. The fixed-volume formulas are consistent with the calculation of w-7d21 and the center-twist summary for Cell 2. This argument does not extrapolate the weak error in (3) through the many remaining steps to a physical box.
