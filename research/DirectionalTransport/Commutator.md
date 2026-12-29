# A first-order test of the vacuum equation

Work in relatively compact spatial charts in the full gauge with (2)–(5) of [First derivatives](First.md). Denote the comparison by $l=m_*$ in this section. We use compactly supported localizations, taking a slightly larger fixed compact set for norms involving cutoffs. All pairings in the chart are coordinate pairings, with the density in $\mathcal E$.

## 1. A multiplier bound

Use a first-order real skew-adjoint operator $B$ acting by the same operator on every component. It suffices initially to take the skew part of
$$
               \chi\, R_{i_1 j_1}\cdots R_{i_m j_m}\partial_k\,\psi,
       \qquad R_{ij}=\partial_i\partial_j\Delta^{-1} ,           \tag{6}
$$
where $\chi,\psi$ are smooth real compactly supported multipliers. These operators have principal symbol $\mathrm i b$ for real odd degree-one symbols $b$. The multiplier at the origin can be regularized with an immaterial smoothing error on the compact chart. Products of Riesz transforms are bounded on each $L^s$, $1<s<\infty$. In particular $B$ and its commutators with fixed first derivatives map $W^{1,s}$ to $L^s$.

For the uncut multiplier $B_0$ between the cutoffs in (6) and a compactly supported smooth scalar $H$ we have
$$
          \|[B_0,H]f\|_{3/2}\le C\|\partial H\|_3\|f\|_3 .      \tag{7}
$$
Here is a proof to make precise the derivative count. By the product rule for commutators it suffices besides the ordinary derivative to bound $[R_{ij},H]\partial_k$. Let $R$ be the matrix projection to gradients and $Q=I-R$. Then
$$
          [R,H]\partial_k f
             =R(HQ\partial_k f)-Q(HR\partial_k f)
$$
for vector inputs. Write $R\partial_k f=\nabla u$, with $\|u\|_3\le C\|f\|_3$. Thus $Q(HR\partial_k f)=-Q(u\nabla H)$. Also $V=Q\partial_k f$ has divergence zero, so $V_j=\partial_i W_{ji}$, where
$$
               W_{ji}=\partial_i\Delta^{-1}V_j
                                      -\partial_j\Delta^{-1}V_i
$$
has $L^3$ norm at most $C\|f\|_3$. By skew symmetry
$$
            \operatorname{div}(H V)
                =\partial_i((\partial_j H)W_{ji}).
$$
Applying $\nabla\Delta^{-1}$ proves the required bound for the first term too. This proof works by smooth approximation in the indicated spaces and the Fourier multiplier identities. For products of $R_{ij}$ commute the derivative through all multipliers to the right of the commuted factor. This proves (7). The cutoffs commute with $H$ and the same estimate holds for $B$. It applies entry by entry to multiplication by a matrix.

## 2. Symmetric nonlinear principal term

Put $P_l=\mathcal E'(l)$. This operator is formally self-adjoint, including when $\mathcal E(l)\ne0$. In stationary product coordinates $\mathcal E$ is minus the variation of the Einstein–Hilbert action in the covariant components per unit time. After removing a divergence, that action has a smooth quadratic density in first derivatives, with coefficients depending algebraically and smoothly on the metric in the Lorentzian chart. One can use the usual Christoffel product expression. Temporal derivatives vanish. Use independent component coordinates for symmetric tensors with the dual pairing including the off-diagonal factors, or an orthonormal basis for the Euclidean matrix inner product. The divergence term of $\mathcal E(g)$ is then $\partial_i(A^{ij}(g)\partial_j g)$ with
$$
                           (A^{ij})^t=A^{ji}.
$$
This symmetry follows by taking the Hessian in the derivative variables. The other terms are quadratic in first derivatives with smooth coefficients.

Subtract the constant and linear terms at $l$ to get
$$
       0=\mathcal E(l)+P_l v+\partial_i(H^{ij}\partial_j v)+R,
      \quad
       H^{ij}=A^{ij}(l+v)-A^{ij}(l),\qquad
       |R|\le C(|v|+|\partial v|)^2 .                            \tag{8}
$$
Indeed the remaining flux has the Taylor remainder $O(|v|^2)$ times $\partial l$ and can be differentiated into the displayed $R$. All needed derivatives of $l$ are uniformly bounded. On fixed interiors
$$
             \|H\|_\infty=o(1),\qquad
             \|H\|_{W^{1,3}}+\|v\|_{W^{1,3}}=o(E^{2/3}).
$$
It follows already that $P_l v=o(E)$ in $H^{-1}_{\rm loc}$ by (2), (3), (5) and $L^{3/2}\subset H^{-1}$ on bounded spatial sets in dimension four.

Pair (8) with $Bv$. The smooth term costs $o(E^2)$ by (5) and $\|Bv\|_2=O(E)$. The undifferentiated remainder has the same bound by
$$
               \|R\|_{3/2}\|Bv\|_3\le C\|v\|_{W^{1,3}}^3=o(E^2).
$$
For the divergence integrate by parts. The cost of commuting $\partial_i$ past $B$ is at most $C\|H\|_\infty\|v\|_{H^1}^2=o(E^2)$. For the remaining term set $U=\partial v$, with a fixed cutoff equal to one near both supports in (6), and apply the same cutoff to $H$ outside that region. Its contribution up to sign is
$$
           \langle H U, B U\rangle
              =\tfrac12\langle U,[H,B]U\rangle
              =o(E^2)
$$
by the combined symmetry of $H$, skew adjointness of $B$, and (7) with the cubic estimates. Thus
$$
                   \langle v,[P_l,B]v\rangle=o(E^2).             \tag{9}
$$
The factor two identity here is $\langle v,[P_l,B]v\rangle=2\langle P_l v,B v\rangle$ with real pairings.

## 3. Replacement by a fixed operator

Since $l\to g_0$ smoothly,
$$
       E^{-1}P_{g_0}v\to0\ \text{in }H^{-1}_{\rm loc},\qquad
              E^{-2}\langle v,[P_{g_0},B]v\rangle\to0 .         \tag{10}
$$
For the second conclusion use that $B$ has scalar leading symbol and acts componentwise, so $[P_l-P_{g_0},B]$ has order at most two, with local $H^1\to H^{-1}$ norm tending to zero. This follows also by commuting the divergence terms as above with smooth coefficients, using ordinary order-zero boundedness for the coefficient commutators. One cannot make this smooth replacement with $l$ chosen as the actual angular average without justifying the derivative estimates. The comparison in (2) ensures that $v$ still has the right leading energy.
