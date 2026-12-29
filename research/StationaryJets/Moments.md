# Real null directions from covariant tensors

Let $k\to\infty$ be the failing orders of [Bounds](Bounds.md) and use its integrals and metrics. Keep only the first $l$ derivative slots of each copy of $D_k$ uncontracted in the positive square. This defines a covariant $2l$-tensor measure
$$
 M_l^{(k)}{}_{I J}=
     U_k^{-2}\langle (D_k)_{I\,\cdot},(D_k)_{J\,\cdot}
           \rangle_{h_\theta}\, dV\,d\theta,\qquad |I|=|J|=l .
$$
The dot indicates the remaining $k-l$ derivatives and all curvature indices. Work with real tensors. In particular $M_0^{(k)}$ is the probability of Bounds. $M_l^{(k)}$ is positive semidefinite as a matrix with row and column indices $I,J$ and has trace $M_0^{(k)}$ for $h_\theta^{\otimes l}$. For each fixed $l$ use boundedness on the compact base and a diagonal subsequence to obtain weak limits $M_l$. These are measures on $B\times\Delta$. All are supported over the nonanalytic locus $\mathcal F$ and hence away from the spatial boundary.

## 1. Exchanging slots

In the limit one may put any specified $l$ derivative slots in the free positions, provided the contracted ones are matched between the copies after the same rearrangement. One may also permute the free positions within either copy. Indeed the errors tend to zero by [Bounds (6)](Bounds.md#3-commutations) and Cauchy–Schwarz, uniformly in the selected positions for fixed $l$. In particular $M_l$ is separately symmetric in $I$ and $J$.

To exchange the first free index of the two copies, test by any smooth stationary tensor compactly supported in the spatial interior and antisymmetric in those two slots. The integral up to normalization has the form
$$
    \int L^{aI bJ}\langle \nabla_a (D_{k-1})_{I\,\cdot},
                            \nabla_b (D_{k-1})_{J\,\cdot}\rangle_{h_\theta},
               \qquad |I|=|J|=l-1 .
$$
Covariant derivatives act on all slots including the free ones. Integrate $\nabla_a$ by parts. The spacetime integral can be taken on $[0,1]\times B$, since the two time faces cancel for every stationary divergence. Derivatives of the smooth test and the tensor metric terms cost $C_l k U_{k-1}U_k$. The second derivative remaining on the other copy is antisymmetrized in $a,b$, hence costs at most $C_l k U_{k-1}^2$ by the Ricci identity. Both are $o(U_k^2)$ by (3) of Bounds. This proves the extra symmetry, and hence full symmetry of all $2l$ slots. No bound on $U_{k+1}$ is necessary.

## 2. Representing measures on real covectors

Contracting one pair between blocks with $h_\theta$ gives $M_{l-1}$ exactly. Write $\mu=M_0$. By the trace and positivity, $M_l$ has density $m_l$ with respect to $\mu$. For almost every base and parameter pair, all the following hold simultaneously:
* $m_0=1$, and $m_l$ is fully symmetric and is a positive semidefinite matrix on order $l$.
* Contracting any two indices via $h_\theta$ gives $m_{l-1}$.

These conclusions follow in countably many local frames with rational tests for positivity. They imply a unique symmetric probability on the **real** unit sphere $h_\theta(p,p)=1$ with moments $m_l$ of degree $2l$. Here are details to address the positivity issue for polynomials of mixed degrees. At the fixed base pair use an orthonormal frame for $h_\theta$. Define a linear functional $L$ on polynomials of the real covector components by the given even moments and zero odd moments. We have $L(1)=1$ and $L((|p|^2-1)P)=0$ for every polynomial. In $L(P^2)$ treat even and odd parts separately. In each part homogenize all terms to the highest degree of that part with powers of $|p|^2$. The value on the square is unchanged, and positivity of the corresponding matrix gives $L(P^2)\ge0$.

For completeness, multiplication by $p_i$ gives commuting symmetric contractions on the Hilbert completion of polynomials for $L(PQ)$ modulo its null vectors. Indeed $\sum_i L(p_i^2P^2)=L(P^2)$, so the maps descend and extend by continuity. The joint spectral theorem with cyclic vector $1$ gives the required probability, supported on the sphere by the sum of squares identity. Uniqueness follows by polynomial approximation. This is an ordinary finite system of commuting bounded self-adjoint operators. Measurability of the fiber integrals follows from measurability on polynomials and uniform approximation on the unit spheres in local orthonormal frames. Integrating against $\mu$ gives a probability $\nu$ on the stationary unit covectors with the parameter retained.

## 3. The two characteristic constraints

For $M_1$ contract with $T\otimes T$ and use [Bounds (7)](Bounds.md#3-commutations). The limit integral of $p(T)^2$ is zero. In $M_2$ contract in both copies with $g^{-1}$ and use the trace estimate there. The integral of $g^{-1}(p,p)^2$ vanishes. Thus $\nu$ is supported on the set (1) of the [theorem](README.md), normalized by $h_\theta(p,p)=1$.

In particular taking traces just within one high-order tensor would not have sufficed to infer a probability on real null lines. The mixed exchange by integration by parts is what allows positivity after homogenizing arbitrary polynomial squares.
