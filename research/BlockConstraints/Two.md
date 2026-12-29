# Two-dimensional fibers

Assume (1), allowing a general smooth two-dimensional Lorentzian fiber in place of the cylinder and arbitrary dependence of $\Lambda$ on both fiber variables. Assume $R_{ij}=0$ and the **fiber-trace-free** part of $R_{ab}$ vanishes. Then any two fiber points, with their tangent spaces identified by any fixed linear isomorphism, have identical matrices $\Lambda$ on the connected base if they do on a nonempty base open set. This implies the one-angle result by taking translations and their differentials. More generally a fixed diffeomorphism of the fiber which is an isometry over a nonempty base open set remains one everywhere.

Put
$$
          S_i=\Lambda^{-1}\partial_i\Lambda,\qquad
          u=\log\sqrt{|\det\Lambda|}.
$$
Compute in fixed fiber coordinates. The nonzero connection coefficients apart from the two internal connections are
$$
       \Gamma^a_{ib}=\tfrac12(S_i)^a{}_b,\qquad
       \Gamma^i_{ab}=-\tfrac12 h^{ij}\partial_j\Lambda_{ab}.
$$
In particular, in any fiber dimension,
$$
\begin{aligned}
 R_{ij}&=R^h_{ij}-\nabla^h_i\partial_j u-\tfrac14\operatorname{tr}(S_iS_j),\\
 2R_{ia}&=(\nabla^\Lambda)_b(S_i)^b{}_a-\partial_a\operatorname{tr}S_i,\\
 2R_{ab}&=2R^\Lambda_{ab}-(\Delta_h\Lambda)_{ab}
       -(\partial^i u)\partial_i\Lambda_{ab}
       +(\partial^i\Lambda\,\Lambda^{-1}\partial_i\Lambda)_{ab}.
\end{aligned}                                                     \tag{2}
$$
The divergence on the right in the mixed equation uses the fiber connection at fixed $x$. For example the fiber Christoffel trace derivative in $R_{ia}$ is $-\partial_a\partial_i u$. In the last equation the base derivative of $\Gamma^i_{ab}$ and its base Christoffel trace give $-\tfrac12\Delta_h\Lambda$. The two mixed products give the last term after doubling. The curvature $R^\Lambda$ is **intrinsic** to the fiber.

In fiber dimension two, $R^\Lambda$ is proportional to $\Lambda$, including for indefinite signature. Thus, with $P_\Lambda A=A-\tfrac12\operatorname{tr}(\Lambda^{-1}A)\Lambda$,
$$
 P_\Lambda\Delta_h\Lambda
   =P_\Lambda\big(\partial^i\Lambda\,\Lambda^{-1}\partial_i\Lambda
                           -(\partial^i u)\partial_i\Lambda\big).
$$
The missing trace is given by the base equations and the determinant derivative,
$$
  \operatorname{tr}(\Lambda^{-1}\Delta_h\Lambda)
   =2\Delta_h u+\operatorname{tr}(S_iS^i)
   =2\operatorname{Scal}(h)+\tfrac12\operatorname{tr}(S_iS^i).       \tag{3}
$$
Together these determine the full $\Delta_h\Lambda$ by smooth expressions in $x,\Lambda,\partial_x\Lambda$ alone. The additive constant in $u$ from a constant change of fiber frame has no effect. No equation for the unknown intrinsic fiber scalar curvature is required.

At any limit point of agreement on open sets both matrices and first derivatives agree and their common value is nondegenerate. In a neighborhood their difference $b$ therefore satisfies
$$
              |\Delta_h b|\le C(|b|+|\nabla_x b|).
$$
The principal operator acts on the components separately. Elliptic unique continuation for the scalar principal part, summed over the finitely many components to absorb the right side, gives agreement on a neighborhood. Equivalently use strong unique continuation there since every derivative of $b$ vanishes at the point. In base dimension one use ODE uniqueness. This proves the claim by connectedness.

The same proof works with a fixed Einstein constant in the full equations, since the base trace then changes by a prescribed constant. In (1) no causality property of the *individual* coordinate lines in the fiber is used.
