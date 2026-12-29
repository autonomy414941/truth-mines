# A conserved stress at small Hölder distance

This is a necessary condition for a compact failure of continuation of a torus action, and a set of sufficient conditions for continuation. It uses only smallness in a fixed positive Hölder exponent. It allows the timelike combination of the reference symmetries to change with position.

Use the setting, topology, $T$, torus, $K\subset D$, $g_0$ and smooth stationary vacuum metrics $g$ of [boundary spin](../BoundarySpin/README.md), **replacing** its (1) by
$$
     \operatorname{span}\{T,\text{torus generators}\}
          \text{ contains a timelike direction at every point of }\overline D .
                                                                  \tag{1}
$$
The changed metrics are invariant on the specified collar. None of their derivatives are required to be small. Let $n_0$ be the reference normal to the $t$ slice.

**Theorem.** For a sequence $g_j\to g_0$ in $C^{0,\beta}$, $0<\beta<1$, suppose the collar torus does not extend through $D$ by stationary isometries. Pass to a subsequence. There are stationary maps $\Psi_j$ equal to the identity off a compact subset of $D$ and tending to the identity in $C^1$, numbers $E_j>0$ tending to zero, and a nonzero symmetric covariant two-tensor measure $S$ supported over a compact subset of $D$, such that

1. $E_j$ is comparable to $\|(1-P)\Psi_j^*g_j\|_{H^1}$ where $P$ is the torus average.
2. With $b_j=P\Psi_j^*g_j$, in distributions on $\mathbb R\times D$
$$
      E_j^{-2}\operatorname{Ric}(b_j)\rightharpoonup S,\quad
      E_j^{-2}\operatorname{Ein}(b_j)\rightharpoonup S .           \tag{2}
$$
3. $S$ is stationary and invariant under the torus, positive semidefinite as an ordinary bilinear tensor measure, and
$$
       S(T,\cdot)=0,\qquad \operatorname{tr}_{g_0}S=0,\qquad
                    \operatorname{div}_{g_0} S=0.                \tag{3}
$$
4. For each torus generator $X$, the flux (2) of boundary spin satisfies
$$
        \lim_j E_j^{-2}F_X(g_j)=2\int S(n_0,X)\,d\mu_0 ,          \tag{4}
$$
with reference spatial density. This holds simultaneously for the whole torus algebra.

We view tensor distributions as acting on tensor densities, with the convention that integrals against a reference density use measure coefficients relative to that density. Time integrals of stationary densities are per unit $t$. In particular if $dV_0=N_0\,dt\,d\mu_0$ is reference spacetime volume, using it per unit $t$ introduces a factor $N_0$.

The difficulty in (3) is conservation. Directly differentiating the average metric in the Bianchi identity could multiply its Ricci tensor by an unbounded coefficient. [Comparison](Comparison.md) gives a smooth elliptic comparison, not required to be vacuum, for which the difference from the actual average is small in **two** norms. It proves (2)–(3) by using Bianchi at this smooth comparison.

[Applications](Applications.md) gives multiplier and charge criteria and the two-dimensional orbit-volume period. [Tests](Tests.md) covers limitations, references and algebra. This is a paper argument. Conservation of the tensor is weaker than transport of a measure in the cotangent bundle.
