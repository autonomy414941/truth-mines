# What a trapped ray with no conjugate pair would require

Use spacetime Jacobi fields and the screen index form with the curvature convention of [Focusing](Focusing.md). No quotient Ricci sign is assumed.

## 1. Complete geodesics

On an affinely complete two-sided null geodesic in a Ricci-flat spacetime, if there are no conjugate points, the entire screen curvature
$$
 R_k\colon [E]\longmapsto [R(E,k)k]
$$
vanishes, where $k$ is the affine tangent and brackets mean classes in $k^\perp/\mathbb R k$. For a proof use a parallel orthonormal screen frame $E_i$. The index is nonnegative on compactly supported screen variations by the Jacobi identity at the end of [Focusing](Focusing.md). Let $f_R$ equal one on $[-R,R]$ in affine parameter, vanish outside $[-2R,2R]$, with derivative bounded by $C/R$. Then
$$
 \sum_i I(f_RE_i,f_RE_i)=(\dim D-2)\int |f_R'|^2\longrightarrow 0
$$
by zero Ricci curvature. Each term is nonnegative. The Cauchy–Schwarz inequality for a positive semidefinite form now gives $I(f_RE_i,V)\to0$ for every compactly supported smooth screen field $V$. On its support the pairing for large $R$ is just $-\int\langle R_k E_i,V\rangle$. This proves the claim. It is the vacuum focusing argument for a complete null geodesic violating the null generic condition.

Every Killing field $Z$ orthogonal to the geodesic gives a screen Jacobi field. If $g(Z,Z)$ stays bounded, this Jacobi field is parallel, since in a parallel frame it is affine in the parameter. In particular on a spatially trapped zero-energy geodesic with these hypotheses,
$$
 g(T,T)=\text{constant},\qquad \nabla_k T\in\mathbb R k. \tag{1}
$$
For any finite family of commuting Killing fields containing $T$, their inner products are stationary and hence bounded along the trapped geodesic. All constant linear combinations orthogonal to $k$ have **constant mutual Gram matrix** there.

If the constant in (1) is zero and $T$ never vanishes, $k$ is proportional to $T$ and the entire ray lies on a stationary null orbit. An affinely complete obstruction then requires vanishing tidal tensor on that orbit too.

## 2. When affine completeness follows

If finitely many stationary commuting Killing fields have timelike span on the compact spatial orbit closure of the ray, the geodesic is automatically affinely complete. At each point one constant combination is timelike on a neighborhood. Use finitely many such choices covering the compact closure. The inner products of the affine velocity with each chosen combination are constants of motion. On the compactly contained patches where the combination is timelike, the absolute value of its inner product with a null vector bounds a fixed positive multiple of the auxiliary norm of that vector, taking a stationary auxiliary norm. Thus the affine velocity stays bounded throughout the compact spatial region. A finite affine endpoint would have bounded splitting time there and hence the geodesic equation would extend. For the same reason zero values of all these constants of motion are impossible.

## 3. Openness on a fixed spatial compact set

Suppose a stationary metric has a temporal stationary splitting on a neighborhood of a spatial compact set $C$ and has no two-sided unparametrized zero-energy null geodesic trapped in $C$ without a conjugate pair. This property persists for sufficiently small stationary $C^2$ perturbations on that neighborhood, with the same stationary field and set $C$. In particular it is unnecessary that the perturbed metrics retain other Killing fields, or that one first prove completeness for their trapped affine geodesics.

Otherwise take counterexamples in a converging sequence. Normalize by splitting time, translating the parameter origins and initial points to time zero. Null velocities of time component one are uniformly bounded by temporality and compactness. Thus the geodesics exist for all splitting times by continuation of the normalized equation. Subsequences of the initial data converge. Continuous dependence on compact intervals gives a two-sided trapped zero-energy null geodesic of the limit metric. A conjugate pair on it gives a strictly negative compactly supported screen index on a larger interval by [Focusing §1](Focusing.md#1-finite-subarcs). This persists by $C^2$ convergence, normalizing affine parameters on that fixed interval by their initial derivatives. This contradicts nonnegativity of the index in the sequence.

The result is local in metric space and on a fixed compact set. No uniform perturbation size over a family of parameters, or on sets exhausting a degenerate end, follows from this compactness argument.
