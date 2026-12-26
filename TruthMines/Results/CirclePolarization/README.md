# Weighted circle polarization in concave order

The Results entry points in `TruthMines.Results.CirclePolarization` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Fix positive real masses $w_0,\ldots,w_{n-1}$ in a prescribed cyclic order,
$n\ge 1$. Write $C=\sum_j w_j$. Place the poles at
$a_0<\cdots<a_{n-1}<a_0+\pi$ and set

$$
P_a(x)=\sum_j\frac{w_j^2}{\sin^2(x-a_j)}.
$$

This is the weighted strong polarization sum for planar unit vectors with
normal directions $a_j+\pi/2$. Equivalently, on the ordinary unit circle
$P_a(x)/4$ is the inverse-square chord potential of the charges $w_j^2$
at $e^{2ia_j}$, evaluated at $e^{2ix}$. The distinctness assumption is
modulo $\pi$. Pointwise assertions exclude poles. Their values in Lean's
totalized division convention have no effect on the integrals.

## Sharp simultaneous comparison

For **every** $\phi:(0,\infty)\to\mathbb R$ concave with
$\phi(C^2/\sin^2 x)$ absolutely integrable on $(0,\pi)$, the left integrand
below is also absolutely integrable, and

$$
\int_{a_0}^{a_0+\pi}\phi(P_a(x))\,dx
\ \le\ \int_0^\pi\phi\!\left(\frac{C^2}{\sin^2 x}\right)\,dx.
$$

The same configuration attains equality for **all** these tests. It is
unique up to rotation in the prescribed order, and is characterized by

$$
F_j=\sum_{k\ne j} w_k\cot(a_j-a_k)=0 \quad\text{for every }j.
$$

Equality for **one** admissible strictly concave test already forces all
these equations. The same equations characterize extremality in the
worst-direction problem, $P_a(x)\ge C^2$ at every regular direction.
Thus the optimizer for the minimum simultaneously optimizes averages such
as those for $\min(s,L)$ for every cutoff $L$, $\log s$, and $-1/s$.
The unrestricted first moment of $P_a$ is infinite. The comparison uses
only the stated integrability condition on the model test.

| Statement | Lean declaration |
| --- | --- |
| Integrability and upper bound | [`Cyclic.integrable`](Integrability.lean), [`Cyclic.concave_order`](ConcaveOrder.lean) |
| Attainment and strict rigidity | [`Cyclic.balanced_eq`, `Cyclic.eq_iff_balanced`](ConcaveOrder.lean) |
| Existence and uniqueness modulo rotation | [`exists_balanced`, `balanced_unique`](Equilibrium.lean) |
| Equivalence with extremality in weighted strong polarization | [`polarization`](Solution.lean) |
| Unique simultaneous optimizer with $a_0=0$ | [`simultaneousCirclePolarization_proved`](Solution.lean) |

## Conditional variance and quantitative stability

Let $U(x)=-\sum_jw_j\cot(x-a_j)$, $W(x)=U'(x)=\sum_jw_j/\sin^2(x-a_j)$,
and $E=\sum_jw_jF_j^2$. For **each** real $t$, there is one solution $x_i$
of $U(x_i)=t$ in each open gap, including the last gap up to $a_0+\pi$.
Put $M=C^2+t^2$, $P_i=P_a(x_i)$, $W_i=W(x_i)$. Then

$$
\sum_i\frac1{W_i}=\frac C M,\qquad
\sum_i\frac{P_i-M}{W_i}=0,\qquad
\sum_i\frac{(P_i-M)^2}{W_i}=4E.
$$

In particular the probabilities $M/(C W_i)$ give the potential mean $M$
and variance $4ME/C$. The last identity measures failure of equilibrium
at every level, including the level $t=0$ used in the minimum problem.

For any $0<m\le\min_i w_i$, define

$$
z=\frac{E}{m C^2},\quad R=1+2z+2\sqrt{z+z^2},\quad
A=\frac{3\pi E}{2C^5}.
$$

[`Cyclic.reciprocal_stability`](Stability.lean) proves the two-sided estimate

$$
\frac{A}{R}\ \le\
\int_{a_0}^{a_0+\pi}\frac{dx}{P_a(x)}-\frac{\pi}{2C^2}
\ \le\ RA.
$$

In particular the bounds give the same leading coefficient as $E\to 0$
with the masses fixed. The formula is global, with no smallness hypothesis.

## Proof

1. [Expansion](Potential.lean). The cotangent difference identity gives
   $P_a-C^2-U^2=-2\sum_jw_jF_j\cot(x-a_j)$ and $\sum_jw_jF_j=0$.
2. [Quadrature](Quadrature.lean). Adjoin one row and column to
   $(\cot(x_i-a_j))_{ij}$, putting ones on the new border and $t/C$ in
   the corner. With column weights $w_j$ and extra weight $C$, the rows
   are orthogonal with squared norms $W_i$ and $M/C$. Invert this square
   matrix and use Parseval on the extra coordinate and the force vector.
   Their three pairings give the displayed density, mean and variance.
3. [Conditional Jensen](FiberJensen.lean) and [change of variables](Transport.lean).
   The [gap inverses](Gaps.lean) have the Jacobian weights $1/W_i$.
   Jensen applies separately at each level, strictly at every level for
   strictly concave tests when $E>0$. The one-pole substitution produces
   the right integral. A negative secant slope would force at least linear
   growth of the negative tail, contradicting model integrability. This
   gives monotonicity and a common lower bound on the test values, allowing
   conditional Jensen to control absolute integrability on each branch.
4. [Attainment](Equilibrium.lean). Maximize
   $\prod_{i\ne j}|\sin(a_i-a_j)|^{w_iw_j}$ on the closed ordered simplex.
   The maximum is positive. Translation invariance permits a variation
   along the force vector, with log derivative $2E$. Hence $E=0$ there.
   In two balanced configurations, the force at a pole of maximal relative
   displacement would decrease strictly unless all displacements agreed.
5. [Stability](Stability.lean). Each variance summand is at most $4E$ and
   $mW_i\le P_i$, giving $(P_i-M)^2\le 4zP_i M$ and $1/R\le P_i/M\le R$.
   The reciprocal Jensen deficit at level $t$ equals
   $\sum_i (P_i-M)^2/(W_i M^2 P_i)$. Bound $P_i/M$ and integrate
   $4E/(C^2+t^2)^3$ to obtain $A$.

## Relation to previous results

- [Ambrus, Ball and Erdélyi](https://arxiv.org/abs/1006.5153) solved
  inverse-square minimum polarization for equally weighted points on the
  circle. [Hardin, Kendall and Saff](https://arxiv.org/abs/1208.5261)
  treated general convex decreasing kernels with equal weights.
  [Farkas, Nagy and Révész](https://arxiv.org/abs/1512.09169), Theorems 1.3
  and 11.1, study minimax and equioscillation of sums of translated
  concave kernels, allowing different kernels.
- [Martínez and Ortega-Moreno](https://arxiv.org/abs/2605.28744) proved
  strong polarization. [Galicer, Ortega-Moreno and Pinasco](https://arxiv.org/abs/2606.02567),
  Theorem 1, give the weighted existence of a direction with $P_a\le C^2$
  in every real Hilbert space. [Martínez and Ortega-Moreno](https://arxiv.org/abs/2607.24566),
  Theorem B and its consequences, classify unweighted extremizers by
  Coxeter systems and develop chamber interpolation identities.
- The Cauchy marginal for $U$ is classical. See
  [Pillai and Meng](https://arxiv.org/abs/1505.01957), Lemma 3.1 and its
  references. [Ouimet and Greaves](https://arxiv.org/abs/2609.20234),
  Section 2, also use inverse branches and Jensen in a Gaussian
  reciprocal-square Laplace transform comparison. That comparison
  integrates over the Gaussian radius and tests exponentials.

The claim here concerns the uniform angular measure in two dimensions.
The new content is the simultaneous concave-order comparison with its
weighted rigidity and the exact levelwise variance giving quantitative
stability. No novelty is claimed for the Cauchy marginal, the existence
of one good direction, or the unweighted minimum problem.

## Verification

From the repository root, run

```sh
lake build TruthMines.Results.CirclePolarization.Solution
python3 -B tools/verify_lean.py --compiled TruthMines/Results/CirclePolarization/*.lean
python3 -E -B -O tools/check_submission.py TruthMines/Results/CirclePolarization --run-verifiers
```
