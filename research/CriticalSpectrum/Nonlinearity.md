# The nonlinear source and removal of the cap

Use (25), with $U$ the triple minus its full torus mean.
It is flat by the joint jet result of
[Dense](../Dense/README.md). Set
$$
   \mathcal X_{B,\alpha}^2=
      \sum_{j\ne0}\int_{s_r}^\infty
            e^{2\Phi_{j,B,\alpha}-4s}\|U_j(s)\|_M^2\,ds .
$$
For each finite cap this is finite. The upper bound on the
phase is common and at most linear in $s$ by (10), (15), (16)
for fixed $B$. For fixed $s_r$ and $\alpha$ the norm is continuous
in finite $B\ge s_r$ by dominated convergence on compact
parameter intervals, using the same bound locally uniformly.

## 1. Products

Take a known finite norm $X$ with phases $\Psi_i$ on this
same half cylinder. Use target phases $\Phi_j$ for which
$$
    \Phi_{i_1+\cdots+i_k}(s)\le
             (1-\kappa)\sum_{\mu=1}^k\Psi_{i_\mu}(s),
                     \qquad k\ge2,                               \tag{26}
$$
as in (17). The known phases are positive and increasing
on this domain. We allow the target and known weights to
coincide. Write $\theta=1-\kappa/2$. For any fixed derivative
order $r$ and $N$, with a uniform constant,
$$
 \|\mathcal D^{\le r} U_i(s)\|_{L^\infty(M)}
     \le C_{N,r} e^{-N s}(1+|i|)^{-N}
                         e^{-\theta\Psi_i(s)} X^\theta .           \tag{27}
$$
Here $|i|$ is length in fixed lattice coordinates. In fact,
the $L^2$ norm on $[s,s+1]\times M$ is bounded by
$e^{2s+2-\Psi_i(s)}X$. Every fixed high Sobolev norm there is
bounded by $C_Q e^{-Q s}(1+|i|)^{-Q}$ for any $Q$, by smooth
flatness and integration by parts in the torus variables.
Interpolate with exponents $\theta,1-\theta$ and use Sobolev
embedding up to the boundary of this fixed cylinder. Choose
the high order and $Q$ sufficiently large in terms of
$r,N,\kappa$. All bounds are independent of the weight,
and no weighted derivative has been assumed.

Use the Ricci remainder in [Projection §1](../Dense/Projection.md)
with its fixed finite derivative cost in §2 there. For the
separate character weights it is useful to expand the inverse
cut metric by its convergent Neumann series about the mean.
In fact the four Ricci blocks in
[Radial](../Critical/Radial.md) are finite contractions of cut
metrics, their inverses, the remaining fields and derivatives,
times radial powers and smooth fixed background coefficients.
The inverse of the full Gaussian null metric introduces only
the cut inverse and polynomial factors. Use invariant covariant
derivatives throughout, also in the representation of the
$u$ derivatives by the stationary action.
Derivative formulas for an inverse give the same description
with a fixed finite increase in orders and factors. All
coefficients after the expansion at the mean are invariant.
The constant and linear terms have been subtracted. At degree
$k\ge2$ the sum in the estimate for $F_j$ costs at most
$$
   C^k e^{C_2 s}
       \sum_{\substack{i_1+\cdots+i_k=j\\ i_\mu\ne0}}
        \prod_{\mu=1}^k
                    \|\mathcal D^{\le r} U_{i_\mu}(s)\|_\infty
                                                                    \tag{28}
$$
for fixed $r,C,C_2$. Here the fixed powers from Projection are
included. A fixed finite number of inverse expansions gives
at most polynomially many distributions of a given total
degree, with bounded tensor contractions at each factor.
This proves the exponential bound in $k$. Absolute convergence
of the original unweighted series through all required fixed
derivatives on this tail follows already by the rapid unweighted
bounds just used.

Multiply (28) by $e^{\Phi_j}$ and sum in $\ell^1$ over the
characters. By (26) and (27), for $N>C_2+4$ the result at
each $s$ is bounded, after summing the degrees, by
$$
              e^{C_2 s}\sum_{k\ge2}
                           (C_N e^{-Ns} X^\theta)^k .             \tag{29}
$$
This also bounds the required $\ell^2$ norm at $s$.
Whenever $C_N e^{-N s_r} X^\theta\le 1/2$ the $L^2(ds)$
source in (25), summed in squared norm and square rooted,
is thus bounded by $C' e^{-s_r}X^{2\theta}$.
For a given finite $X$ one can always increase $s_r$ in
this argument since restricting the norm does not increase it.

## 2. Starting at small amplitude

Take $\alpha_0=e^{-s_r/2}$. On the strip in (25)
$\alpha_0 H X_B(s)$ and its contribution to the slope are
bounded by a constant depending on $H$ and the fixed strip
length alone. Thus the strip cost in (25), summed in squared
norm and square rooted, tends to zero uniformly in $B\ge s_r$
as $s_r\to\infty$. The common and extra terms in (16) cost
at most $e^{C_J(1+s_r)}$ there, and the strip norms are flat.
For $B=s_r$ the slope is bounded on the entire half cylinder
by a constant independent of $s_r$ because the integral of
$g_B$ after $B$ is uniformly bounded. The phase is therefore
bounded above there by $C(1+s)$, so
$\mathcal X_{s_r,\alpha_0}\to0$ as well.

For finite caps apply (26) with both weights those of this
same norm $X=\mathcal X_{B,\alpha_0}$. When $X\le1$, (25)
and (29) imply
$$
                        X\le o(1)+C e^{-s_r}X^{2\theta}.
$$
Fix $s_r$ large so both coefficients are less than $1/4$
and the starting norm below one. By continuity $X$ cannot
reach one. Letting $B\to\infty$, Fatou's lemma gives
$\mathcal X_{\infty,\alpha_0}\le1$ with a fixed $\alpha_0>0$.

## 3. Raising the amplitude

Suppose $\mathcal X_{\infty,\alpha}<\infty$ for a fixed
$\alpha\in(0,1)$. Take $\alpha'=\min(1,(1+\nu/8)\alpha)$.
Use these uncapped known phases and targets with $\alpha'$
and arbitrary finite caps. Then (17) implies (26). Increase
$s_r$ if necessary so (29) gives a uniform finite bound for
the target source, using $X=\mathcal X_{\infty,\alpha}$.
The target strip term in (25) is now bounded by a finite
constant independent of $B$ because $X_B\le x$ on the fixed
strip. No smallness of this constant is required. Thus (25)
and Fatou give $\mathcal X_{\infty,\alpha'}<\infty$ on the
resulting half cylinder. A finite number of steps gives
$\mathcal X_{\infty,1}<\infty$.

On $d\le y\le M$, (9)–(10) and (15) give the lower bound
$\Phi_{j,\infty,1}\ge(1-\nu/100)L\sqrt{v}$.
Use (27) once more to obtain
$$
       \|b_j(s)\|_M\le C\exp[-(L/2)\sqrt{v}]
              \qquad (d\le y\le M).
$$
We chose $L$ in advance large enough to meet the first
line of [One-sided (3)](../OneSided/README.md).
The second line is vacuous for large $v$ by (1).
The conclusion there now gives the exact collar symmetries.
This finishes the proof of the implication from (2).
