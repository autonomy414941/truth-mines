# A stationary Hermitian form

Work on a compact $z$ interval $I\subset(3/4,1)$ of one fixed $h>1$ curve. All constants may depend on these data. The labels are $k>0,l=-hk\in\mathbb Z$. We use $k$ only when integral. A tensor of this character is stationary, annihilated by $\mathcal L_V$, and has angular Lie derivatives as in (1). Integrals are per unit stationary time. Write $d\mu_g$ for the positive spacetime density with this time factor removed.

## 1. The domain at the horizon

Use $X,v,F$ as in [Separation §1](../RingSpectrum/Separation.md). The horizon has $v=0$. Write $\alpha=(\phi,\psi)$, $\Omega=(\Omega_\phi,\Omega_\psi)$ and
$$
       \beta=\alpha-\Omega t,\qquad u_0=\kappa t,\qquad r=\sqrt v
$$
with $\kappa>0$ the surface gravity. In this frame all tensors being considered are independent of $u_0$, since $k\Omega_\phi+l\Omega_\psi=0$. The combination of $t$ and angles in the change of coframe must still be made for covariant indices.

Near $r=0$ use the polar plane, replacing $du_0$ by $i\,d\theta$ with period $2\pi$ for $\theta$. Call this change on covariant tensors $J$. It takes the metric to a smooth complex metric $g_E$ on the disc times the horizon section, analytic in regular charts, real positive definite at the center. Indeed the normal leading block before substitution is $A(X)(dr^2-r^2du_0^2)$ with $A>0$, the radial correction is $O(r^2)dr^2$, the time correction $O(r^4)du_0^2$, the mixed time terms $O(r^2)du_0\,d\beta$, and their coefficients after these factors are analytic in $r^2$ and the cut coordinates. The cut block is positive at $r=0$. These facts follow from the block metric in [Rings](../TimelikeTubes/Rings.md) and the regular exponential coordinates in [Chruściel, Cortier and García-Parrado Gómez-Lobo §4](https://arxiv.org/abs/0911.0802). In more detail, the two exponential coordinates are, up to signs and common smooth nonzero radial factor, $r e^{\pm u_0}$. The mixed angular pairings of the generator vanish at $v=0$. The leading equality of the two normal coefficients with opposite signs is exactly regularity in the exponential coordinates, since the original radial-angular and radial-time cross terms vanish. Changing from $y+1/a$ to $v$ preserves it. The expressions $r\,dr$ and $r^2d\theta$ are regular Cartesian one-forms. At the $\phi$ poles the usual regular rotation coordinates on the section give the same assertions. In particular this construction uses both the vanishing of the angular shift in the adapted coordinates and the actual surface gravity.

We use rotation-invariant fields on the polar plane, with $Ju$ measured in smooth positive bundle norms there. The invariant measure is smooth and positive after inserting $d\theta$ and a constant factor. Concretely $\sqrt{|\det g|}\,dt$ in the density changes in the normal coordinates to the positive polar density times $du_0$ and a scale factor, and $d\mu_g$ corresponds to averaging the polar density over $\theta$ with the constant chosen for unit $t$. Work with the stationary integral itself, so this constant is fixed by change of variables. Integrals use $r\,dr$ through the tip.

Here are two details concerning the differential operators.

1. On these invariant tensors, the symmetrized covariant derivative and the linearized Einstein operator transform by the substitution just made. This can be seen on $r>0$ by the constant complex change in the time variable in the tensor formulas, where no component depends on that variable. The resulting operators on the disc are the restrictions of the ordinary smooth operators for $g_E$. In particular they include the connection terms of polar tensor frames.
2. Complex conjugation of a physical tensor transforms as
$$
             J\overline u=\mathcal R^*\,\overline{Ju},
                  \qquad\mathcal R(r,\theta)=(r,-\theta)
$$
on invariant tensors. This is a reflection by a smooth diffeomorphism of the disc. It is bounded on the Sobolev spaces in use. For a functional with Einstein tensor on one side and a conjugate test on the other, the test is therefore reflected. After reflection, the density and the two inverse metric factors in the pairing give a smooth invertible matrix on the disc. This identifies the norm of that functional with the dual norm of the ordinary complex linearized Einstein operator there, up to bounded factors. For invariant distributions it suffices to use invariant tests by averaging. We do not assume positive definiteness of the Einstein pairing.

## 2. A pair of positive metrics and the end

Put $\omega=\sqrt F$. It is comparable to $1/\rho$ on the end and locally bounded above and below away from the omitted corner. In the spacetime let
$$
     m=g+2N^2 dt^2,\qquad N=(-g^{-1}(dt,dt))^{-1/2}.
$$
This is a positive metric because the stationary slices are spacelike, see [Chruściel–Szybka §2](https://arxiv.org/abs/1010.0213). Use its induced positive Hermitian metrics for the norms
$$
   \|u\|_{0,z}^2=\int\omega^2 |u|_m^2\,d\mu_g,\qquad
   \|b\|_{0,z}^2=\int\omega^4 |b|_m^2\,d\mu_g                         \tag{2}
$$
on symmetric covariant two-tensors and covectors, respectively.

These define smooth positive Hermitian metrics after $J$ at the disc. Indeed write the original ADM expression in the adapted time as
$$
       -N_0^2du_0^2+\gamma_{ij}(dx^i+W^i du_0)(dx^j+W^j du_0)
$$
where $N_0^2=A r^2+O(r^4)$, $\gamma_{rr}=A+O(r^2)$, $W=O(r^2)$ is tangent to the rotations, and $\gamma_{ri}=0$ for tangential indices. The positive inverse norm on a covector has the time square $N_0^{-2}|-i b_\theta-W^i b_i|^2$ in addition to the spatial squares. Its leading angular inverse and radial inverse combine to the Euclidean inverse divided by $A$. The corrections are smooth, using $\partial_\theta$ and $r\partial_r$ as smooth vector fields. This applies to the tensor products and gives analytic coefficients locally at the disc. This Hermitian metric differs from simply substituting $du_0=i\,d\theta$ in the real positive metric.

Near infinity use the cylinder with coordinate $\log\rho$, measuring tensor components in scaled spatial frames, for example $d\rho,\rho\,d\omega_{S^3}$ together with $dt$, with local regular sphere coframes. Use unknowns $\rho u$ and $b$ in these frames. Here $\omega_{S^3}$ denotes sphere coordinates. The norms (2) have uniformly bounded positive densities and matrices in cylindrical coordinates. The angular action is by the ordinary two rotations. A fixed end chart can be made from
$$
      X+1=\rho^{-2}\cos^2\vartheta,\qquad 1-v=\rho^{-2}\sin^2\vartheta .
$$
By the fractional linear changes and [the end expansion, §5.3](https://arxiv.org/abs/0911.0802), the physical spatial metric in these frames is a positive constant times the Euclidean one up to $O(\rho^{-2})$. Indeed the derivatives of the two fractional linear changes at the two infinity endpoints agree, and the two squared polar radii are rescaled by the same factor to leading order. Corrections are smooth in $\rho^{-2}$ and smooth on the sphere, including in the ordinary two polar charts. The shift tends to zero and $g_{tt}\to-1$. All bounds hold with scaled derivatives and with derivatives in the parameter on $I$.

Use ordinary Sobolev norms in these weighted cylinder variables, in smooth disc variables near the tip, and in regular stationary charts between them. These choices define norms $\|\cdot\|_j$, $j=0,1,2$, and dual norms with respect to the order zero spaces. For the disc, use the full Sobolev norm including angular derivatives in regular frames, restricted to invariant sections. Complete smooth sections compactly supported away from infinity, smooth in the disc, in these norms. The usual partitions of unity give equivalent norms. At order one, sections supported off the disc center are dense, by a logarithmic cutoff in $r$ of arbitrarily small Dirichlet cost on each smooth bounded test, followed by density. No such cutoff at order two is used.

The spaces can be fixed as $z$ varies. Keep $X,v,\alpha$ at stationary time zero, use the same polar components near the tip and original components far from it. On an annulus the required coframe identifications between two parameters consist of a positive rescaling of $dt$ and addition of a multiple of $dt$ to the angular forms in the direction of $V$. Interpolate the rescaling and shift smoothly with a fixed radial cutoff, with rescaling kept positive. This is smooth also at the $\phi$ poles since one uses the action of the smooth vector field $V$ in changing the splitting. It is a bundle identification only. In particular no differentiation of label phases in the parameter occurs. Use fixed smooth invariant positive inner products defining the Sobolev norms, with uniform control of the charts, connections and their derivatives. The choices (2) are uniformly equivalent at order zero. Smooth multipliers relating these inner products, and their inverses, are uniformly bounded on the Sobolev spaces.

In either tensor degree one has
$$
                k\|u\|_0\le C\|u\|_1,\qquad
                k\|u\|_1\le C\|u\|_2 .                            \tag{3}
$$
Indeed $\mathcal L_{\partial_\phi}$ is a first-order operator with uniformly bounded coefficients and derivatives in these charts, including on the disc and the cylinder. Duality also gives $\|u\|_{-1}\le C k^{-1}\|u\|_0$. These are fixed Sobolev norms restricted to a character.

## 3. The two forms

Write $\mathsf G$ for the Einstein tensor. Define the Hermitian form, conjugate linear in the first variable, by
$$
       e_z(u,w)=\int \overline u^{ab}\,2(D\mathsf G)_g[w]_{ab}\,d\mu_g .
$$
Indices here are raised with the Lorentzian metric. It is formally Hermitian by the second variation of the Einstein–Hilbert action at a vacuum metric, or by integration by parts in the linearized Einstein formula. Time divergences are zero on stationary products. Boundary-free integration for tests first supported off the tip suffices by the order-one density above. Write $E_z$ for its operator to the dual of $H^1$. Also put
$$
       \mathcal K_z b=\nabla_a b_b+\nabla_b b_a,\qquad
       D_z=\mathcal K_z^\dagger,
$$
where this adjoint uses the **positive** pairings (2). Use the form
$$
       b_z(u,w)=e_z(u,w)+(D_z u,D_z w)_{0,z},
       \qquad \langle u,B_z w\rangle_1=b_z(u,w).                   \tag{4}
$$
Here $B_z$ is bounded self-adjoint on the fixed $H^1$ space.

Indeed, $E_z$ has order two in the pairing, $\mathcal K_z,D_z$ have order one in the indicated variables, and the coefficients are uniformly smooth with bounded derivatives. At infinity each physical derivative costs $\rho^{-1}$ times a cylindrical derivative or a bounded zero-order term with the same factor. The two factors of $u,w$ cost $\rho^{-2}$ together, the derivatives supply another $\rho^{-2}$ and the density contributes $\rho^4$. For $\mathcal K_z$ the input is unscaled and the output has the factor $\rho$, canceling the derivative weight. On the disc the adjoint is the usual adjoint for the smooth positive Hermitian structures described above, by equivariance. The Einstein pairing is bounded by §1, including the reflection. All estimates persist after one or two parameter derivatives. Consequently the family (4) is $C^1$ in bounded operator norm with uniform derivative bound, independent of the character. Finally
$$
                       E_z\mathcal K_z b=0 \quad (b\in H^2)          \tag{5}
$$
by diffeomorphism covariance. At the disc this also follows directly from the smooth complex formula for $g_E$ and polar-invariant tests, with curvature identities continuing by smoothness. This avoids extending (5) by an order-two puncture cutoff.
