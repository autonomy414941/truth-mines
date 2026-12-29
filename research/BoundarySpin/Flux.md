# From curvature to the sign of the period

Use (1)–(18) in [the statement](README.md), [Gauge](Gauge.md), [Collar](Collar.md) and [Average](Average.md). In the compact gauge the metric $b+h$ is vacuum, $b$ invariant and $h$ compactly supported in the interior. Let $d\mu_0$ be reference spatial volume. We first show in a weak integrated sense
$$
       \operatorname{Ric}(b)_{ab}
             =\tfrac14 (D_a q):(D_b q) + o(E^2).                 \tag{19}
$$
Here indices on $q$ are purely spatial in the splitting by $U_0$, not the original $t$ slice. The indices $a,b$ on (19) range over all directions. The equality means testing against any fixed smooth invariant contravariant tensor times $d\mu_0$. One can also use tensors depending smoothly and algebraically on $b$, with stationary invariant background coefficients, evaluating the leading term against their reference values. Integrations by parts with this density are valid because all fields are stationary and $h$ has compact spatial support. Fixed changes of connection, frame and density cost at most $O(LE)$ in quadratic first-derivative calculations.

## 1. Curvature expansion

Upon testing, $\operatorname{Ric}'_b h$ vanishes by averaging. In $\operatorname{Ric}(b+h)-\operatorname{Ric}(b)-\operatorname{Ric}'_b h$ retain only the products
$$
           C^c{}_{cd} C^d{}_{ab}- C^c{}_{bd} C^d{}_{ac},
       \quad
        C^c{}_{ab}=\tfrac12 g_0^{ce}
             (D_a h_{eb}+D_b h_{ea}-D_e h_{ab}).                \tag{20}
$$
To justify this directly, use the Ricci difference formula with any **fixed torsion-free** reference connection and the connection differences $A(m)=\nabla^m-\nabla^{g_0}$, first for $m=b+h$ and then for $m=b$. The connection difference linear in $h$ is $C$ up to a term of size $O((|b-g_0|)|Dh|+|h|(1+|D a_c|))$, which is $o(E)$ in $L^2$ by (13), (15) and (16). Here replacing the fixed derivative by the split derivative costs order zero. The remainder in the connection is bounded by
$$
                 C_1 |h|\big(|Dh|+|h|(1+|D a_c|)\big).
$$
Its derivative in Ricci can be integrated by parts onto the coefficient, costing a factor $O(1+|Da_c|)$ there. Its product with $A(b)$ has the same bound. Both integrals are $o(E^2)$ using (15), (16). The remainder itself is $o(E)$ in $L^2$, sufficient for products with the linear change or with itself. This proves the reduction to (20), with the reference inverse in $C$. In (20) changing a smooth algebraic test from $b$ to $g_0$ costs $o(E^2)$ by uniform smallness.

By (18) the full Lorentzian trace derivative and divergence of $h$ are $o(E)$ in $L^2$. The first product in (20) is negligible since $C^c{}_{cd}=\frac12 D_d\operatorname{tr}_{g_0}h$. With indices raised by $g_0$ one has
$$
 4 C^c{}_{bd} C^d{}_{ac}
   =(D_b h_{cd})(D_a h^{cd})
          +2(D_d h_b{}^c)(D_c h_a{}^d)
          -2(D_d h_{bc})(D^d h_a{}^c).
$$
The second term on the right integrates to $o(E^2)$ by two integrations by parts swapping $D_c,D_d$, since both resulting divergences are small. A derivative on the fixed test or a derivative commutator costs $O(LE)$. The third term integrates to $o(E^2)$ by (18), and in the first term $h$ can be replaced by $q$ by the same estimates. Since $\operatorname{Ric}(b+h)=0$, this proves (19).

## 2. Timelike positivity

The momentum constraint for $b$ and the fact that $X$ is a spatial Killing field of $b$ give exactly
$$
                  F_X=2\int_{D_*}\operatorname{Ric}(b)(n_b,X)
                                                           d\mu_b .
$$
Here $n_b$ is the normal to the $t$ slice in $b$ and $d\mu_b$ its spatial volume. The trace term disappears since $X$ lies in the slice. The boundary agreement needed for this formula was verified in Collar §3. Using (19) gives
$$
          F_X=\tfrac12\int (D_{n_0}q):(D_X q)\,d\mu_0 +o(E^2),   \tag{21}
$$
where $n_0$ is now the reference normal to the original slice. Stationarity gives $D_X q=fD_0 q+O(|q|)$ for $f=\sqrt{-g_0(X+\alpha T,X+\alpha T)}>0$ with the choice in (4). Decompose $n_0=A U_0+B$ where $B\in S$, $A-|B|>0$. All these coefficients are smooth invariant and the inequalities are uniform. By (18), for any smooth invariant scalar weight the integrals of $|D_0 q|^2$ and $\sum_i|D_i q|^2$ with that weight differ by $o(E^2)$. Therefore
$$
  F_X\ \ge\ \tfrac14\int f(A-|B|)
             \left(|D_0 q|^2+\sum_i |D_i q|^2\right)\,d\mu_0
                  +o(E^2)
$$
by Cauchy–Schwarz and equipartition with the smooth weight $f A$. Also $|F_X|\le C E^2$. By (13), (16), (18) the last integral without weights controls $E^2$ up to a fixed factor and $o(E^2)$, and $E$ is comparable to $\|h\|_{H^1}$. If $E=0$ then $h=0$ by (13), and the flux vanishes directly from the vacuum constraint. For sufficiently small Hölder distance this proves (3).

If the flux is nonpositive the pullback by $\Psi$ is invariant. Conjugating the action by $\Psi$ gives the required action with its original periods and collar values.
