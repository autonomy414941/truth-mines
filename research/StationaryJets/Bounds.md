# High-order curvature bounds at a failing order

Use $D_j=\nabla^j\mathrm{Rm}$ for the spacetime connection, newest index first. For the finite family in the [statement](README.md) form
$$
      h_\theta=\sum_{i=1}^m \theta_i h_i,\qquad
      \theta\in\Delta=\{\theta_i\ge0,\ \sum\theta_i=1\}.
$$
Use normalized affine Lebesgue measure on this simplex, a point mass if $m=1$. Use $h_\theta$ in **every** covariant slot, including the four curvature slots. Write
$$
     U_j^2=\int_\Delta\int_B |D_j|_{h_\theta}^2\,dV\,d\theta .
$$
Throughout use $dV$ from spacetime per unit time. All contractions with $g$, permutations, traces of a fixed number of slots and fixed-rank coefficients cost uniform constants. The number of untouched slots does not affect these constants. One must not replace $h_\theta$ by a uniformly equivalent metric separately on each of the $j$ slots at an intermediate step.

## 1. Uniformity over the simplex and the base

Put $d=m-1$. For a tensor independent of $\theta$ of rank $j+O(1)$,
$$
    \sup_\theta \|W\|_{L^2(B,h_\theta)}
               \le C(j+1)^{d/2}\|W\|_{L^2(B\times\Delta,h_\theta)} . \tag{1}
$$
Indeed around a maximizing point use its homothety of the full simplex with ratio $1/(j+2)$. Throughout that subsimplex the forms dominate the maximizing form times $1-1/(j+2)$ in the quadratic-form order, and hence the tensor product dominates by a fixed factor. Its parameter volume is $(j+2)^{-d}$.

On this spatial dimension four,
$$
    \sup_{B,\theta}|D_j|_{h_\theta}
         \le C(j+1)^{d/2}\sum_{a=0}^3 (j+1)^{3-a} U_{j+a}. \tag{2}
$$
At fixed $\theta$ use the scalar norm function. Its weak spatial gradient is bounded by $C(|D_{j+1}|+(j+1)|D_j|)$ in the same norm by differentiation of the tensor product, or first regularizing the norm at zero. The spatial lifts are bounded in the dual of $h_\theta$. Apply the first-order Sobolev inequalities successively from $L^2$ to $L^4$, from $W^{1,4}$ to $L^8$, and from $W^{1,8}$ to $L^\infty$, to the necessary orders. Only the fixed scalar Sobolev constants on a smooth compact domain enter. Then use (1).

If $U_j$ satisfies $C^{j+1}j!$ bounds, so does the pointwise norm in one fixed metric after increasing $C$, by (2). This gives analytic charts as in [Derivatives §3](../Interfaces/Derivatives.md#3-analytic-coordinates-and-application) using the Jacobi equation in normal coordinates. Conversely on compact subsets of the analytic locus there are pointwise $C^{j+1} j!$ bounds uniform for all $h_\theta$. For example, take bounded analytic coordinate extensions of curvature and the connection on complex polydisks. For order $j$ use $j$ equal decreases of a fixed radius. Each derivative and connection action costs $C(j+1)$ in the maximum of the components since there are at most $j+4$ slots. The resulting bound is factorial after increasing $C$, as is the conversion from component to tensor norms. A finite cover suffices.

## 2. The sequence and the nonlinear estimate

If there is a nonanalytic point, take real $A\to\infty$, $A\ge1$. Fix an integer $r> d/2+6$, and set
$$
        M_j=M A^{(j-4)_+}\,\frac{j!}{(j+1)^r}.
$$
Take fixed $M$ large enough for $U_j\le M_j$ through $j=4$. Let $k=k(A)$ be the first order with $U_k>M_k$. It exists by §1 and goes to infinity. At each fixed distance below $k$,
$$
                 U_{k-a}\le C_a(A k)^{-a} U_k\qquad(a\ge1). \tag{3}
$$
The normalized density $|D_k|^2/U_k^2$ has total mass one, and mass tending to zero on compact subsets of the analytic locus by the converse bound in §1.

For $N=k-1$ or $k-2$, all fixed uniformly bounded contractions satisfy
$$
       \sum_{i=0}^{N} \binom Ni
           \big\| |D_i|_{h_\theta}|D_{N-i}|_{h_\theta}\big\|_{L^2(B\times\Delta)}
            \le C M_N . \tag{4}
$$
For $i\le N/2$, put the smaller order in (2), with $i+3<k$ for large $k$. It is bounded by
$$
     C M A^{(i-1)_+} i!\,(i+1)^{3+d/2-r}.
$$
In the other factor take $U_{N-i}\le M_{N-i}$. The sum of the exponents of $A$ is at most $N-4$ and $(N-i+1)^{-r}\le 2^r (N+1)^{-r}$. This proves the estimate by summing a convergent series, with the same argument for $i>N/2$. The constant may depend on $M$. The shift by four in the growth majorant pays for taking a supremum of the low orders.

## 3. Commutations

From the vacuum wave equation for curvature and the Ricci commutation law,
$$
       \|\Box D_N\|_2\le C k^2 M_N\qquad (N=k-1,k-2). \tag{5}
$$
Indeed the undifferentiated equation is a sum of contractions of two curvature tensors. The commutator with one further covariant derivative of a rank $j+4$ tensor $D_j$ has at most $C(j+1)$ terms $\mathrm{Rm}*D_{j+1}$, since the divergence of curvature vanishes. Applying the remaining derivatives by Leibniz and summing over commutation positions costs at most $C k^2\binom Ni$ per split. This is also the coarse bound from [Derivatives (2)](../Interfaces/Derivatives.md#1-differential-inequalities).

For a transposition $\tau$ of **adjacent derivative slots** of $D_k$, we have
$$
             \|D_k-\tau D_k\|_2\le C k M_{k-2}. \tag{6}
$$
In fact for slots $a+1,a+2$ the commutator is $\nabla^a$ applied to at most $C k$ contractions of $\mathrm{Rm}$ with $D_{k-2-a}$. For the split with $i$ derivatives on the first factor, $\binom ai\le\binom{k-2}i$, so (4) applies. Permutations are isometries in the chosen tensor norm. Moving any **fixed number** of specified derivative slots to the front in any given order uses $O(k)$ adjacent transpositions and costs $O(A^{-2})U_k$, by (6) and the majorants. There is no use of a comparable bound on full symmetrization.

In particular,
$$
\begin{aligned}
 \|\Box D_{k-1}\|_2 &\le C (k/A) U_k,\\
 \|\operatorname{tr}_{g,12}D_k\|_2 &\le C A^{-2} U_k,\qquad
 \|D_k(T,\cdot)\|_2\le C A^{-1} U_k . \tag{7}
\end{aligned}
$$
For the trace use $\Box D_{k-2}$. The last estimate follows since $\mathcal L_T D_{k-1}=0$ by stationarity. Replacing the Lie derivative by $\nabla_T$ costs $\nabla T$ acting on $k+3$ slots and we use (3). All norms of differentiated tensors here use the same $h_\theta$ on the slots left after the indicated operations.
