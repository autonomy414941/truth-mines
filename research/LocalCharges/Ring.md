# The pocket, comparisons and checks

## 1. A uniformly timelike Killing field on the rectangle

Use [the polynomials and coordinates](../TimelikeTubes/Rings.md) of [Durkee (1)–(4)](https://arxiv.org/abs/0812.0235), with scale one. On the closed rectangle of the [statement](README.md) the product is principal, $G(x)>0$, $G(y)<0$, $H=H(x,y)>0$ and $\theta=H(y,x)<0$ by [Region §1](../TurningPocket/Region.md). Thus $T$ is spacelike. The coordinate $t$ is temporal by [Chruściel–Szybka](https://arxiv.org/abs/1010.0213). The stationary shift is entirely angular, with angle-independent coefficients, so its spatial divergence is zero and the time slices are maximal. We can take $s=x$ on a slightly enlarged open rectangle times both circles, with spacelike $dx$ by the base metric. All reference coefficients are analytic there.

Take
$$
  a=\frac{8}{15},\quad b=\frac{5}{12},\quad
  c_*=\lambda\sqrt{2((1+\nu)^2-\lambda^2)},\qquad
  Y=T+c_*(a\partial_\phi+b\partial_\psi).
$$
In the notation of [the orbit calculation](../BlockConstraints/Rings.md) put
$$
  v=\frac{a}{3}y(1-x^2)+
     b\,\frac{1+y}{1-\lambda+\nu}
     \left(1+\lambda-\nu+x^2 y\nu(1-\lambda-\nu)+2x\nu(1-y)\right),
$$
using $\sqrt\nu=1/3$. At $d=1-\nu$, $r=x-y$ the exact norm has denominator $D=d^2r^2\theta H$ and numerator
$$
          A=-d^2r^2(\theta-c_*^2 v)^2+
                     c_*^2 H(F_s a^2-2\sqrt\nu J ab-F b^2).
$$
Both $-D$ and $A+D/500$ have strictly positive tensor Bernstein coefficients on the entire closed rectangle. Thus
$$
                      g_0(Y,Y)<-1/500.
$$
The field is future since $dt(Y)=1$. The inequalities persist in an open neighborhood. Take a smooth bounded disc containing the rectangle inside that neighborhood times the two circles as $D$ of the theorem, now denoting the spatial domain. Its boundary is connected. The theorem applies with $\alpha=0$ to the full preimage of the rectangle on the time slice. All other regions of the spacetime, including the axes and horizons, are unchanged. The same argument works under small changes of the reference ring parameters, by openness.

## 2. Relation to earlier arguments

The use of the constraint pairing with a Killing field belongs to the linearization stability and canonical energy theory. Compare [Fischer–Marsden](https://doi.org/10.1090/S0002-9904-1973-13299-9), [Arms–Marsden](https://doi.org/10.1512/iumj.1979.28.28008) and [Hollands–Wald, §§2.2–2.4](https://arxiv.org/abs/1201.0463). The integral here has compactly supported data inside an open exterior. Its first variation vanishes for the **reference** Killing field. We do not use positivity of canonical energy for arbitrary rotating black holes. In particular the Killing field generating time translations of the solution has zero evolution on stationary data. A different reference Killing field supplies the strictly positive lapse-shift estimate.

The removal of lower terms uses classical Holmgren uniqueness at noncharacteristic faces for the analytic linearized operator on distributions. See for example the overview in [Métivier §1](https://www.numdam.org/item/SEDP_1992-1993____A10_0/) for the distinction from nonlinear Cauchy problems. For the analytic Killing continuation used in [Extensions §2](Extensions.md), see [Chruściel, Theorem 2.1](https://arxiv.org/abs/gr-qc/9610011). The divergence-form elliptic estimates in Gauge are the first-derivative Schauder bounds for strongly elliptic smooth systems with Dirichlet data. Only the fixed linearized operators need those bounds in the implicit function theorem. The support assumption provides a collar where fixed-coefficient-system estimates with a small perturbation of the principal coefficients suffice in $H^2$.

In contrast to wave estimates, even small residual of a **linearized** equation need not control the stationary field on this compact. The integrated second-order constraints enter for the exact changed metric. The argument does not require a spectral gap for stationary waves or that the changed metric has any initially given rotational symmetry on the support. It does require that all perturbation data be localized, or additional control of their boundary contributions. In particular an invariant change in the exterior can carry flux from the interior and cannot simply be projected out.

## 3. Checks

[check.py](check.py) uses Python and SymPy. It computes full spacetime and spatial Ricci tensors independently for 21 stationary metric jets in spatial dimensions two, three and four. It compares the Hamiltonian, momentum and normal Ricci formulas, the temporal linearization symbol and the reference adjoint cancellation. For the latter it uses 21 sets of algebraic data satisfying the scalar and Killing identities and tests the spatial-metric coefficient on a symmetric basis. The quadratic scalar-curvature symbol is checked with symbolic entries. The final test uses [the rational Bernstein routine](../TurningPocket/certify.py) for both polynomials of §1, with 49 coefficients each.

[Charges.lean](Charges.lean) proves the extrinsic sign change, the lapse-shift inequality, the pencil estimate, the normalized compactness inequalities, the cyclic transport identity and the sign computation with the negative denominator. These tests verify parts of the proof. Gauge construction, estimates, distributional uniqueness and application are paper arguments.
