# Removing the gauge directions and controlling the ends

Throughout, $k$ is sufficiently large, uniformly on the compact interval $I$. Use [Spaces](Spaces.md), including the fixed $H^1$ norm and the positive adjoint $D_z$. Drop the parameter when there is no ambiguity.

## 1. A uniform right inverse

The operator $\mathcal K$ on covectors satisfies
$$
       \|b\|_1\le C\|\mathcal K b\|_0,\qquad
       D\mathcal K:H^2\longrightarrow L^2
            \text{ is bijective with inverse norm at most } C .  \tag{6}
$$
Off the polar disc the principal symbol of $\mathcal K$ is $i\xi\odot b$, with $\xi_t=0$, where $\odot$ denotes the sum of both orders without a factor $1/2$. It is injective at every nonzero spatial covector. In the end coordinates this statement is uniform for unit cylindrical covectors by the rescaling in Spaces. On the disc use the full covector symbol in the smooth complex problem, which is likewise injective. Thus localization gives $\|b\|_1\le C(\|\mathcal K b\|_0+\|b\|_0)$. One can freeze the symbol on small boxes, use Plancherel and absorb the variation there. Partitions of bounded overlap with uniform derivatives are available on the cylindrical end. The last term is absorbed by (3). The positive form $(\mathcal K b,\mathcal K c)_{0,z}$ now gives existence and uniqueness for the weak equation $D\mathcal K b=f$ by Lax–Milgram. The local $H^2$ estimate for this strongly elliptic system has uniform constants. Indeed its leading part is the positive symbol square, and the same freezing argument, or interior difference quotients, gives the estimate on smaller boxes by the $L^2$ right side and local $H^1$ norm. On the disc one tests the full equation by averaging tests over the polar circle and projecting to the character. Similarly use the two original rotations elsewhere. This justifies full local elliptic regularity including the axes without any frequency loss. Summation proves (6).

For any $u\in H^1$ take $c=(D\mathcal K)^{-1}Du$ and use $\mathcal K c$ as test in (4). By (5) the value is $\|Du\|_{0,z}^2$. Since $\|\mathcal K c\|_1\le C\|Du\|_0$, this proves
$$
       \|Du\|_0+\|Eu\|_{-1}\le C\|B u\|_1.                         \tag{7}
$$
In particular the extra positive term in the Hermitian form cannot give spurious zero modes. This uses the full stationary gauge operator, with a time component in its covector input.

## 2. The joint symbol

At any nonzero real spacetime covector $\xi$ put $p_g=g^{-1}(\xi,\xi)$, $j=e(\xi^\sharp,\cdot)$ and $\tau=\operatorname{tr}_g e$ for a symmetric tensor $e$. The principal pairing of $2D\mathsf G$ is the polarization of
$$
  p_g(e:\bar e-|\tau|^2)-2j\cdot\bar j+
                     2\operatorname{Re}(\bar\tau j(\xi^\sharp)).   \tag{8}
$$
Products here use $g$. This follows from the usual principal linearized Ricci formula
$$
       2\sigma(D\operatorname{Ric})e
          =p_g e-\xi\odot j+\tau\,\xi\otimes\xi
$$
by trace reversal. The trace reversal is invertible in dimension five. In particular if $p_g\ne0$ the kernel consists exactly of tensors $\xi\odot b$. The same algebra holds for a complex metric with nonzero complex squared covector length, using the linear equation before pairing. At the symbol level $D$ is the adjoint of $i\xi\odot$ for positive metrics. Thus the pair $(E,D)$ has injective symbol wherever $p_g\ne0$. On the disc use the complex operator before reflecting the test, and use the adjoint for the positive smooth structures there. Since the continued inverse is real positive at the center, its real part stays positive for a uniformly small disc. The full complex joint symbol on the disc is injective at every nonzero real covector.

## 3. A compact remainder on the principal orbits

There is a smooth invariant cutoff $\chi$ with compact support in the principal exterior rectangle such that
$$
              \|u\|_1\le C\big(\|Bu\|_1+\|\chi u\|_0\big)             \tag{9}
$$
for each fixed large character. In this formula $C$ in front of the last norm **can grow with** $k$. More precisely we will use the uniform estimate
$$
              \|u\|_1\le C\big(\|Bu\|_1+k\|\chi u\|_0\big).          \tag{10}
$$
We give the details since the fiber of tensors and the full space are noncompact or indefinite in different parts of the problem.

Where the span of $T,V$ contains a timelike vector, a stationary covector annihilating $V$ and nonzero has $p_g>0$. Thus on regular stationary charts the system $(E,D,\mathcal L_V)$ has injective principal symbol at all nonzero spatial covectors. This holds on a neighborhood of all axes off the horizon. On a single axis the surviving rotation coefficient in $V$ is nonzero and the two-dimensional orbit span is Lorentzian, see [Rings §1](../TimelikeTubes/Rings.md). At the corner with both angles collapsed $T$ is timelike. Near infinity $T$ is uniformly timelike in the indicated frames. Near the tip instead use the full complex disc system. By compactness and the uniform limits in the end, all these regions have uniform symbol estimates after taking smaller neighborhoods as necessary.

On the remaining compact principal rectangle add both angular Lie derivatives in the joint system. On their common annihilator the base inverse metric is positive definite, giving injectivity again. Hence with $\chi$ equal to one there, the local estimates give
$$
 \|u\|_1\le C\left(\|Eu\|_{-1}+\|Du\|_0+
            \|\mathcal L_V u\|_0+
            \sum_{\alpha=\phi,\psi}\|\chi\mathcal L_{\partial_\alpha}u\|_0
            +\|u\|_0\right).                                    \tag{11}
$$
One may omit the Lie terms on the disc. To see the estimates, use the symbol inequalities on the unit sphere, with a factor $(1+|\xi|^2)^{-1/2}$ on the order-two operator in Fourier space. Freeze coefficients on small boxes. Variation of the principal divergence form on a box costs arbitrarily little times the local $H^1$ norm in $H^{-1}$, and smooth first-order terms cost the $L^2$ norm by integration by parts. The same applies to commutators with the partition. For the disc first use reflection and multiplication of the test as in Spaces to measure the complex equation in $H^{-1}$, localizing to a rotation-invariant disc. Negative norms on the character can be measured against unrestricted local tests after extension by a cutoff and projection, since the operators are equivariant. For summation, a family of localized tests of square-summable $H^1$ norms gives a bounded global test by bounded overlap, with projection taken after summation. This gives the requisite square-sum bound for the localized negative norms. These arguments apply also to the order-one terms in the system. Now use (3), (7), $\mathcal L_V u=0$ and $|l|=hk$ to obtain (10).

The same argument omits the angular terms with $\chi$ wherever the entire span condition holds. In particular if the angular covector in the theorem has strictly positive inverse squared length everywhere in the principal region, the condition holds there by Lorentzian linear algebra on the three-dimensional orbit block. The estimate has no compact error then, proving exclusion on a compact parameter interval of such signs.
