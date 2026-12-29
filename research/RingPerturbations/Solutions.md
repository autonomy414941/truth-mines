# Spacetime regularity and exclusion of pure gauge

Let $u$ be a kernel element at a crossing, normalized by $\|u\|_1=1$. By (7),
$$
                         Eu=0,\qquad Du=0.                       \tag{19}
$$
On ordinary stationary charts this is the full linearized Einstein equation together with the indicated gauge. Indeed arbitrary component tests can be projected to the character. Since the background is Ricci flat, trace reversal gives the full linearized vacuum equation.

## 1. Interior and horizon

For a fixed character (19) is elliptic as a system with the two angular Lie equations added, by the joint symbol calculation of Gauge. On the disc take the complex equations before reflection, with the ordinary smooth positive adjoint there. These are elliptic as a joint system without any extra derivatives. To spell out the smoothness assertion for a joint system of mixed orders, compose the order-two system with its local positive formal adjoint, and for each order-one equation use the composition of its adjoint, an auxiliary positive Laplacian plus one, and the equation. The sum has positive definite fourth-order principal symbol. This also works for the angular equations with the fixed characters as zeroth-order terms. Interior elliptic regularity applies to the distributional solution. The fields on the disc are real analytic in the regular Cartesian variables by analytic elliptic regularity, since the coefficients of the continued metric and (2) are analytic there. Use local analytic charts and analytic auxiliary adjoints in this composition. The angular projection does not restrict the distributional equation, by the test argument of Gauge.

The analytic polar tensor returns to an analytic tensor through the bifurcation surface. In the two Cartesian coordinates $r\cos\theta,r\sin\theta$ substitute $r\cosh u_0,-i r\sinh u_0$ and take the corresponding differentials. This is the inverse change to $du_0=i\,d\theta$, and the convergent series is regular in $r e^{\pm u_0}$, the two smooth null coordinates up to analytic factors. The angular coefficients in the adapted chart are independent of $u_0$. Restriction to the exterior agrees with the original field by rotation invariance and continuation, first for bounded small $u_0$ and then by the boost symmetry. The equation and invariance extend by analyticity, and finite translations by the generator cover both branches of the horizon. This procedure uses an analytic **linear** system near the tip at fixed horizon frequency zero. Smoothness at a future horizon alone was not used to infer an analytic continuation of unknown stationary metrics.

## 2. Infinity

On the end the proof of (11), with the last norm absorbed by (3), gives for tensors supported there
$$
             \|f\|_1\le C(\|Ef\|_{-1}+\|Df\|_0).
$$
Here $T$ alone is timelike. Given $N>0$, multiply $u$ by a cutoff in $\log\rho$ vanishing at the inner edge of this region and by a weight equal to $\rho^N$ up to $\log\rho=M$, smoothly capped at a constant above $M+1$. The first two derivatives of the weight relative to itself are uniformly bounded by constants depending on $N$. Call the product $f$. The commutator of $D$ with this multiplication costs at most $C_N\|f\|_0$ plus a fixed-band error controlled by $C_N\|u\|_1$. For $E$ the commutator has order one, and its order zero norm is at most $C_N(\|f\|_1+\|u\|_1)$. All measurements are in the scaled frames, and the multipliers are rotation invariant. By (3), for $k$ sufficiently large the terms involving $f$ can be absorbed, uniformly in $M$. Passing to the limit gives $\rho^N u$ in the end space. Ordinary interior estimates on uniformly sized cylinder boxes applied to (19) control every fixed number of derivatives on smaller boxes by the local $H^1$ norm. Returning to physical components, which have the additional factor $\rho^{-1}$, and using Sobolev embedding proves the decay in the statement.

## 3. A gauge vector cannot account for the mode

We include an argument allowing an arbitrary vector field as a hypothetical gauge, without integrability, decay or symmetry conditions on it. Suppose $u=\mathcal K b$ on the exterior. First project $b$ to angular character $(k,l)$ by averaging. The projected covector still gives $u$, but might depend on time. Then $\mathcal L_T b$ is a Killing covector in that character. On a fixed compact principal region containing the support of $\chi$ in (10), all curvature and connection coefficients in the stationary coordinate frame are uniformly bounded. For any covector with $\mathcal K b=u$, differentiation and commutation give
$$
                   |\nabla^2 b|\le C(|\nabla u|+|b|).
$$
This is the differentiated Killing equation, obtained by adding two differentiated symmetrized derivatives and subtracting the third, with curvature terms from commutation. In components we can therefore bound
$$
           k(|b|+|\partial b|)
                    \le C(|\partial u|+|u|+|\partial b|+|b|)        \tag{20}
$$
using $\partial_\phi b=ik b$ and taking one differentiating index to be $\phi$. Here the coordinate derivatives include time. In the homogeneous case, large $k$ forces $b=0$ in that region, hence everywhere by Killing transport. Apply this to $\mathcal L_T b$. We can thus assume $b$ is stationary. Applying (20) and again using $\partial_\phi b=ikb$ now gives
$$
                   \|b\|_{L^2(K)}\le C_K k^{-2}
$$
on the compact principal region $K$ of interest, by $\|u\|_1=1$. In particular no horizon or end bounds on $b$ were needed.

Take the real cutoff $\chi$ of (10). By $Du=0$ and compact support, the positive pairing of $\mathcal K(\chi^2 b)$ with $u$ is zero. Expanding it gives
$$
                 \|\chi u\|_{0,z}^2\le C\|\chi u\|_{0,z}\|b\|_{L^2(K)} .
$$
But (10) requires $\|\chi u\|_0\ge c/k$. This contradiction removes all pure gauge elements for sufficiently large $k$. For any nonzero real combination of real and imaginary parts, projection to the original character is a nonzero multiple of $u$. The argument therefore works for the real perturbations as well. Finally for a background rotation $Y$ independent of $V$, the character derivative $\mathcal L_Y u$ is a nonzero multiple of $u$. The first-order Killing equation for a correction to $Y$ would express this derivative as pure gauge, which has just been excluded.
