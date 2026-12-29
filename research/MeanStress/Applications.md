# Escape tests, angular periods and two base dimensions

Use (1)–(4) of [the theorem](README.md) including the domain, topology and collar assumptions. These applications only use conservation of a symmetric tensor. We write $S^{ab}$ for both indices raised by the reference.

## 1. Separation

For any stationary smooth vector field $Z$ on the closure, conservation gives
$$
                     \int S^{ab}(\mathcal L_Z g_0)_{ab}\,dV_0=0 . \tag{9}
$$
The support stays in the interior. At each point an ordinary positive semidefinite tensor with the algebraic conditions of (3) is a sum of squares of real stationary null covectors. Indeed write it as $BB^t$ in a basis. Its columns annihilate $T$ and $B^t g_0^{-1}B$ has trace zero. There is an orthonormal basis giving zero diagonal for this last matrix. Take a unit vector with zero quadratic form by the extreme eigenvalue signs and restrict to its orthogonal complement, then induct. Apply this argument to the Radon–Nikodym density relative to a positive trace measure. Only pointwise inequalities are needed.

Thus for any torus generator $X$ and stationary $Z$, suppose
$$
   2N_0^{-1}\xi(n_0)\xi(X)
                  +(\mathcal L_Z g_0)(\xi^\sharp,\xi^\sharp)>0     \tag{10}
$$
for every nonzero null $\xi$ with $\xi(T)=0$ over $\overline D$. Here $N_0$ is the lapse of $t$. Then every sufficiently $C^{0,\beta}$-close stationary vacuum metric satisfying the collar assumption and $F_X\le0$ has the torus extension. Otherwise (4), (9) and the decomposition contradict the existence of a nonzero $S$. The inequalities are uniform on unit null covectors. The case $X=0$ needs **no flux input**. Taking $Z=0$ gives the sign case of [boundary spin](../BoundarySpin/README.md). One can use other charges below with their corresponding symbols.

There is also a converse for the separation problem without charge terms. If no $Z$ makes (10) hold for $X=0$, the linear space of these deformation functions on the compact space of unit stationary null covectors over $\overline D$ misses the open positive cone. Separation in continuous functions gives a nonzero positive measure annihilating them all. Push forward its $\xi\otimes\xi$ moment to get a tensor satisfying (3), with support allowed on the boundary in this converse, and average under the torus. Thus the method of (3) alone cannot universally improve on the vector field test in regions supporting such moments. This is not a converse about vacuum metrics.

## 2. A matrix of periods

Now suppose $\overline D$ is a product of a smooth closed two-dimensional disc and a principal two-torus. Use base coordinates $x^i$ and orbit coordinates $y^A=(t,\phi,\psi)$ with $2\pi$ angular periods. Assume the reference is block diagonal
$$
                 g_0=\sigma_{ij} dx^i dx^j+G_{AB}dy^A dy^B ,
                 \qquad \sigma>0,\quad \det G<0.
$$
No block assumption on $g$ inside $K$. Write $Y_A=\partial_{y^A}$. For $g$ on the symmetric boundary set
$$
         C^B{}_A=\int_{\partial D}
               \sqrt{|\det g|}\,(dY_A^\flat)^{iB}\,dS_i          \tag{11}
$$
using coordinate surface density outward in the base, including integration in both angles. Flat and raised indices here use $g$. For each $A$, the Killing identity is
$\partial_\mu(\sqrt{|g|}\,(dY_A^\flat)^{\mu\nu})
=-2\sqrt{|g|}\operatorname{Ric}^\nu{}_A$ where $Y_A$ is Killing. Thus (11) is unchanged on moving the boundary through the vacuum collar. The column of $T$ is zero exactly by applying that identity to the actual metric throughout. All entries are insensitive to the preliminary symmetric change of coordinates, since it is trivial near the original boundary and its pullback leaves the collar symmetric. Compute instead on $\partial D_*$ for the compact average $b$, which agrees there with the changed metric. It is invariant in the interior. Hence
$$
      C^B{}_A=-2\int_{D_*} \operatorname{Ric}(b)^B{}_A\,dV_b ,
        \qquad
      \lim_j E_j^{-2} C^B{}_A(g_j)=-2\int S^B{}_A\,dV_0 .         \tag{12}
$$
The limit uses the algebraic test version of (5), since the integrand includes the inverse mean metric and its density. In particular $C^t{}_A=F_{Y_A}$ for a rotation, since $g^{-1}(dt)=-n/N$ on a time slice. Taking the trace gives
$$
             \lim_j E_j^{-2}\operatorname{tr} C(g_j)
                    = 2\int \sigma^{ij}S_{ij}\,dV_0\ge0 .        \tag{13}
$$
This is a statement at the normalized scale. It does not assert exact nonnegativity when the limit is zero.

For a block diagonal changed metric on the collar only, let $\widehat G,\widehat\sigma$ be its orbit and base blocks and $\rho=\sqrt{-\det\widehat G}$. In (11) the trace of the integrand is $2\sqrt{\det\widehat\sigma}\,\widehat\sigma^{ij}\partial_j\rho$. Consequently
$$
               \operatorname{tr} C
           =2(2\pi)^2 \oint_{\partial\text{disc}} *_{\widehat\sigma}d\rho
                                                                    \tag{14}
$$
for the positive boundary orientation. The integral is the period of the local harmonic conjugate of $\rho$. The same formula holds for a flat orbit connection on the collar. Indeed in a local block chart $dy'^A=dy^A+d\lambda^A(x)$, the changes of the raised $B$ index in (11) pair with $(dY_A^\flat)^{ij}=0$, so the integrand agrees. A single-valued conjugate on the collar gives zero trace. No conjugate on the disc is presumed. In particular the hole in the known symmetric region matters here.

## 3. What a vanishing period implies

If $\limsup_j E_j^{-2}\operatorname{tr} C(g_j)\le0$, for example if (14) vanishes for every $j$, (13) forces all base rows and columns of $S$ to vanish by positivity. The remaining components $S_{AB}$ are angular with zero $T$ row and column. Where $T$ is strictly spacelike the angular part of $G^{-1}$ is Lorentzian. Locally denote its two null covector lines by representatives $p_\pm$ with $p_\pm(T)=0$. The positive trace-free tensor is there of the form
$$
                       S=\omega_+ p_+^2+\omega_- p_-^2,\qquad
                                      \omega_\pm\ge0 .
$$
Here use pointwise densities relative to a common positive measure. Where $T$ is null use just the single null line annihilating $T$. Where $T$ is timelike the tensor vanishes.

Take horizontal tests $Z=Z^i(x)\partial_i$ in (9). Because the base rows are zero the derivatives of $Z$ no longer enter. It follows as an equality of measures that
$$
       \sum_{\pm} \omega_\pm\,d_x Q(x,p_\pm)=0,\qquad
             Q(x,p)=G^{AB}(x)p_Ap_B,                            \tag{15}
$$
where the derivative holds $p$ fixed. Indeed $S^{AB}dG_{AB}=-S_{AB}dG^{AB}$. Consequently, under $\operatorname{tr} C\le0$ one has extension for all sufficiently close metrics if at every base point the nonzero stationary vertical null covectors admit **no** nontrivial nonnegative combination of these gradients giving zero. It suffices that a horizontal direction makes both derivatives strictly positive at each point, with just one test if there is one line. If one line alone has mass at a point, its gradient must vanish, the constant-base null geodesic condition. With two lines this conclusion for each separately does not follow from (3).

The explicit [ring rectangle](../TurningPocket/Region.md#2-levels-reaching-the-interior) contains a stationary vertical null orbit at $(z_*,a_*)$. There $q=dq=0$ in base directions for $p=d\phi-a_*d\psi$ by the exact convexity and sign checks, so $Q=d_xQ=0$ too. Haar measure on the orbit with constant stress $p\otimes p$ satisfies (3) and has zero base contribution in (13). For example (9) follows after averaging $Z$ over the torus from $d_x Q=0$. Hence removing a nonzero orbit-volume period does **not** by itself rule out the limiting obstruction even in this concrete trapped region. This stress is a limiting test, not an example of a family of nonsymmetric vacuum metrics.
