# Two angular quadratic forms

Use $\rho=e^{-s}$ and the operators of [Radial §4](Radial.md#4-symmetric-form). A prime on a family of operators in this file means $\partial_s$. The subscript $1$ on a coefficient means its first $\rho$ derivative at zero, so that $a=a_*+\rho a_1+O(\rho^2)$, $z=z_*+\rho z_1+O(\rho^2)$. All expansions hold in smooth norms, also under any fixed number of $D$ derivatives. The Taylor coefficients are invariant under $S,K$. Write
$$
      C=[R,\mathcal Q],\qquad q_*=a_*-z_*^2,\qquad
      q_1=a_1-2z_*\odot z_1,
$$
where squares and symmetric products here denote symmetric contravariant tensors. Inner products and norms below are on one full cut, with its fixed metric, taking real parts in the complex case.

## 1. Signs and projection onto the annihilator

On $\xi(S)=0$ with $q_*(\xi,\xi)=0$, we have
$$
                   (\mathcal L_{z_1}a_*)(\xi,\xi)=0 . \tag{1}
$$
Indeed $z_1$ commutes with $S$ and $K$. Its flow preserves the annihilator of $S$ and $z_*^2$. Evaluating the pulled back $q_*$ on $\xi$ gives a nonnegative function of flow time with value zero initially. Differentiate there. Thus on this set both of the following have strictly positive value at every nonzero covector:
$$
 B_1=2q_1-\mathcal L_{z_1} a_*,
 \qquad B_2=q_1-\mathcal L_{z_1} a_* .
$$
By compactness of the unit cosphere, for some $\delta>0$ and $M>0$, for all sufficiently small $\rho>0$,
$$
  q_*+\rho B_1\ge 2\delta\rho\,\gamma_*^{-1},
       \qquad M q_*+B_2\ge 2\delta\,\gamma_*^{-1} \tag{2}
$$
on the annihilator. For the latter take $M$ sufficiently large. The annihilating unit pairs form a compact set even at fixed points.

On **all** covectors the right sides in (2) may be decreased by $C_0|\xi(S)|\,|\xi|$ and the factors $2\delta$ replaced by $\delta$. For the first assertion away from zeros this follows by orthogonal projection. At zeros use the positive form $a_*$ for projection. If $Z_0=z_*$, then
$$
        |a_*^{-1}(Z_0,S)|\le C_0 |S|^2.
$$
Indeed at a fixed point the invariant $Z_0$ is tangent to the fixed set and the differential of $S$ is skew for $a_*^{-1}$, vanishing on that set's tangent space. Hence this smooth pairing has zero value and differential there. The fixed set is a smooth submanifold locally, with tangent space the fixed linear subspace, by the exponential map. The norm of $S$ bounds distance to it from below up to a positive factor near the set, by the invertible skew differential on normal spaces and compactness. Split $\xi=\eta+\nu$ orthogonally for $a_*$ with $\eta(S)=0$ and $\nu$ a multiple of $a_*^{-1}S$. Then $|\nu|\le C|\xi(S)|/|S|$, $|\nu(z_*)|\le C|\xi(S)|$. The positive vertical term $a_*(\nu,\nu)$ absorbs the $O(\rho)|\nu||\xi|$ error from $\rho B_1$, leaving $O(\rho^2)|\xi|^2$. The terms involving $\nu(z_*)$ cost $C|\xi(S)||\xi|$. This proves the first assertion, including the fixed set itself. For the second assertion at fixed points, $M q_*+B_2$ is already strictly positive in all directions and remains so in a neighborhood, needing no projection there. These arguments apply to the periodic case and the $S=0$ case. In the dense case the closure torus cannot have a fixed point on the three-dimensional cut, since the isotropy representation at a fixed point is faithful and the rank of $O(3)$ is one. A zero of $S$ would be a fixed point of the closure.

## 2. Periodic case

For fields $v$ with circle average zero, there is $b_0>0$ independent of $s$ such that
$$
      \langle(\mathcal Q-C)v,v\rangle
       \ \ge\ b_0\big(\|H v\|^2+\rho\|\nabla v\|^2\big) . \tag{3}
$$
The assumption here is periodicity of $S$ with a common period on the cut. In particular
$$
                \|v\|\le C_0\rho\|H v\| \tag{4}
$$
by the ordinary circle inequality applied to the time-dependent pullback of $v$ and the invariance of the fixed norm. No lower bound on pointwise orbit length occurs.

To compute, use
$$
 C=\mathcal A'+[Y,\mathcal A]+Y'Y+Y Y'.
$$
The $Y^2$ part of $\mathcal Q-C$ contributes $-\|Yv\|^2+2\langle Yv,Y'v\rangle$. With $V_1=\nabla_{z_1}+\tfrac12\operatorname{div}_*z_1$,
$$
      Y=H+Z+\rho V_1+\text{error},\qquad
      Y'=H-\rho V_1+\text{error}.
$$
Each indicated error on $v$ costs
$C(\rho^2\|\nabla v\|+\rho^2\|v\|+\rho\|Hv\|)$ using flatness of $\mathcal L_S d$. Consequently the displayed pairing equals
$$
       \|H v\|^2-\|Z v\|^2-4\rho\langle Z v,V_1v\rangle+\text{error}, \tag{5}
$$
where hereafter errors are bounded by a constant times
$$
 \rho^2\|\nabla v\|^2+\rho\|H v\|(\|\nabla v\|+\|H v\|)
                  +\|v\|(\|\nabla v\|+\|v\|). \tag{6}
$$
By (4) and Cauchy–Schwarz this is little-oh of $\rho\|\nabla v\|^2+\|H v\|^2$, uniformly as $\rho\downarrow0$.

The form of $\mathcal A-\mathcal A'$ has principal coefficient $a_*+2\rho a_1+O(\rho^2)$. The commutator $[Y,\mathcal A]$ has leading contribution $\rho\mathcal L_{z_1}a_*$, up to (6). Here are details of the singular terms. The fixed operator commutes with both Lie derivatives by invariance. The commutators with $Z$ on the perturbation have coefficients flat at zero, as do those with $H$ after multiplication by $e^s$, by the joint jet invariance. This uses naturality of $\nabla$ and its adjoint under the two fixed isometry flows. For $p=d^{-1}-1$ use
$$
 [pH,\mathcal A]=p[H,\mathcal A]+[p,\mathcal A]H .
$$
The last commutator before $H$ has order one and coefficients $O(\rho)$. Move that derivative to the other factor. The scalar term $H(p)/2$ in $Y$ is flat. Finally the first-order $V$ has scalar leading coefficient. Its commutator has order at most two, with principal coefficient $\mathcal L_{z-z_*}a$ by differentiating the two highest-order terms. Integrating once in each order-two error gives (6) because the coefficient bounds persist with their first angular derivatives.

Combine (5) and these computations, replacing the Lie derivatives in the principal terms by their covariant principal parts at a cost bounded by (6). The resulting form is
$$
        \|Hv\|^2+\int_M (q_*+\rho B_1)(\nabla v,\nabla v)
$$
up to (6), using the fixed fiber pairing. Apply (2) with the projection error. That error costs at most $C(\rho\|H v\|+\|v\|)\|\nabla v\|$ since $\nabla_S-\mathcal L_S$ has order zero. This proves (3).

## 3. Invariant comparison

Now set $H=0$ in the operators and assume $\mathcal L_S v=0$. With $M$ from (2), for all large $s$ we have
$$
 \langle(M\rho\,\mathcal Q-C)v,v\rangle
          \ge b_1 \rho\|\nabla v\|^2-C_1\rho\|v\|^2,\qquad b_1>0 . \tag{7}
$$
Indeed $Y=Z+\rho V_1+O(\rho^2)$ with remainder of order one. Since $Z$ commutes with $\mathcal A_*$ and the first Taylor term of $\mathcal A$, the leading coefficient of $-C$ is $\rho(q_1-\mathcal L_{z_1}a_*)+O(\rho^2)$ and all its lower terms are $O(\rho)$. Thus the principal form on the left of (7) is $\rho(M q_*+B_2)+O(\rho^2)$. The second part of (2), with projection error using $\|\nabla_S v\|\le C\|v\|$, gives (7) by Cauchy–Schwarz. In this comparison the small multiplier $M\rho$ matters, since first derivatives in $\mathcal Q$ itself need not be small.
