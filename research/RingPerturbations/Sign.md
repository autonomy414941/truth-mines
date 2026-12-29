# A negative derivative on the characteristic polarizations

We prove a bounded operator inequality on the fixed $H^1$ space of [Spaces](Spaces.md), with prime denoting $d/dz$ at fixed $h$. Uniformly on the interval $I$ there are $c,C>0$ such that for all sufficiently large allowed $k$,
$$
            \langle u,B_z' u\rangle_1
                       \le -c\|u\|_1^2+C\|B_z u\|_1^2 .             \tag{12}
$$
No spectral information about a tensor wave operator will be assumed.

## 1. Five polarizations

On the real Lorentzian principal region let $p_g=0$, $\xi\ne0$. By [Gauge §2](Gauge.md) the kernel equation for $E$ is $j=\tau \xi/2$. Choose a null pair $L=\xi^\sharp,N$ with $g(L,N)=1$ and three orthonormal spacelike screen vectors perpendicular to the pair. The condition gives $e(L,L)=e(L,e_i)=0$ and $e(L,N)=\tau/2$. Thus the screen matrix has trace zero. Subtracting $\xi\odot b$ removes the five components with at least one $N$ index, leaving just the symmetric trace-free screen tensor $e_s$. Conversely all five such polarizations and all gauge tensors are in the kernel. Imposing the principal equation of $D$ picks the unique representative perpendicular to the gauge tensors for a positive metric. On this joint kernel $\|e_s\|^2=e_s:\bar e_s$ is positive definite.

In differentiating the principal quadratic form of $E$ on its kernel one may discard gauge terms even though their orthogonal complement depends on $z$. Indeed the symbol annihilates all $\xi\odot b$ identically, so its differentiated pairing with such a vector and a kernel vector is zero. Any derivatives of the identification of tensor fibers or the density also multiply kernel terms and vanish. For the screen representative $j=\tau=0$, so the derivative of (8) is precisely
$$
                     (\partial_z p_g)\ e_s:\bar e_s .              \tag{13}
$$
This is the full derivative evaluated at the point, without requiring a differentiable family of null covectors. The derivative of the added positive gauge square vanishes on its symbol kernel. In particular multiplying the entire Einstein equation by a positive smooth weight would not change the sign at this step.

## 2. Strict sign at fixed angular slope

In the compact principal charts keep the covector components fixed in $(t,X,v,\phi,\psi)$. Take $\xi(T)=\xi(V)=0$, writing the angular part as $(m,-hm)$. To avoid confusion with $p_g$ let $p=z+q^2$ as in RingSpectrum. Up to multiplication by a positive smooth function the squared length $p_g$ is
$$
              H_z(\xi)=
             \frac{P\,\xi_X^2+Q\,\xi_v^2+m^2(U+W)}{p} .            \tag{14}
$$
This is the full scalar principal symbol on those covectors, by [Separation](../RingSpectrum/Separation.md). The derivative calculation in [Crossings §3](../RingSpectrum/Crossings.md) gives
$$
              \partial_z H_z \le
       -\frac{(1-X^2)\xi_X^2/4 + m^2/2}{p^2}
          +(\partial_z(Q/p))\,\xi_v^2 .
$$
Indeed $DU>1/2$, $D(1-qX)>1/4$ there, and $W/p$ decreases. Here $D$ in these last two scalar inequalities is the polynomial expression used in Crossings. Also $\partial_z(Q/p)<0$ in the interior since $q'<0$, $p'>0$. Consequently $\partial_z p_g$ is strictly negative at every nonzero null covector of this kind. On any compact principal subregion the bound on the unit characteristic set is uniform. The restriction on which covector components are fixed matters in this argument.

## 3. Passing to the differential forms

On a compact principal subregion let $e_2$ denote the principal quadratic form of $E$, with a fixed smooth reference density, and let $E_2,D_1$ denote the corresponding principal matrices of the order-two and order-one operators. For stationary covectors of unit auxiliary length, the following inequality holds uniformly:
$$
   -\partial_z e_2(\xi)[a,a]+
   C\bigl(|E_2(\xi)a|^2+|D_1(\xi)a|^2+
                         |\xi(V)|^2 |a|^2\bigr)\ge c|a|^2 .         \tag{15}
$$
Here $a$ is any complex symmetric tensor. On the common zero set of the three squares and $|a|=1$, (13) and (14) give a positive minimum for the first term. Away from a neighborhood of that set compactness gives the estimate by increasing $C$. If the joint zero set is empty just use the squares.

After restoring homogeneity, the square of $E_2$ in (15) has a factor $|\xi|^{-2}$. The Fourier estimate used in [Gauge §3](Gauge.md) therefore gives, on this subregion,
$$
     c_1\|u\|_1^2\le
       -e_z'(u,u)+C_1\big(\|Eu\|_{-1}^2+\|Du\|_0^2+
                            \|\mathcal L_Vu\|_0^2+\|u\|_0^2\big).  \tag{16}
$$
For precision, first use constant principal coefficients. At $|\xi|\ge1$ the inhomogeneous weight in the squared negative norm loses at most a factor two and below that frequency the order zero error suffices. On a small coordinate box variations of the leading coefficients cost $\varepsilon\|u\|_1$ in the operator norms and $\varepsilon\|u\|_1^2$ in the form. Lower terms in the form cost at most another $\varepsilon\|u\|_1^2+C_\varepsilon\|u\|_0^2$. Use the constant from (15) before choosing the boxes. A square partition and absorption give (16).

On the complementary regions near the tip, the axes and infinity, the estimate (11) without the terms with $\chi$ holds for localized sections. Since $|e_z'(u,u)|\le C\|u\|_1^2$, it yields (16) there as well, with an increased constant on the squares. For the full space combine these estimates by an invariant square partition between the regions. The principal form recombines since the partition is independent of $z$; cross terms with differentiated cutoffs are bounded by $\varepsilon\|u\|_1^2+C_\varepsilon\|u\|_0^2$. In the disc pairing keep the partition invariant also by the reflection. The commutator and negative-norm bounds are those of (11). This proves (16) globally. Finally,
$$
   |b_z'(u,u)-e_z'(u,u)|
                  \le C\|Du\|_0\|u\|_1
$$
including the derivative of the positive metric. Use (7), Cauchy's inequality, $\mathcal L_Vu=0$ and (3) to conclude (12).
