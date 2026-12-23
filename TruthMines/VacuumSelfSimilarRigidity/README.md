# Global Straightness and Flatness of Untwisted Four-Dimensional Einstein Vacuum Self-Similar Fill-Ins

## Target Theorem

For every smooth 4-dimensional Lorentzian Einstein vacuum manifold $(M, g)$ (`LorentzianMetric 𝓘(ℝ, E) M`, `Module.finrank ℝ E = 4`, `g.IsVacuum`, signature $(-, +, +, +)$), every open neighborhood $U \subseteq M$, every smooth vector field $K$ satisfying $\mathcal{L}_K g = 2 g$ on $U$ (`IsIntrinsicHomotheticOn`), and every compact Hausdorff smooth spacelike 3-manifold with boundary $(\Sigma, \mathcal{R}\partial\ 3)$ immersed into $U$ via $(\iota, N)$ as an untwisted past-causal homothetic fill-in (`IsUntwistedHomotheticFillIn g K U ι N`):

```lean
theorem untwisted_vacuum_homothetic_fillin_flat
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, E) M) (hvac : g.IsVacuum)
    (K : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M) (U : Set M)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 3) S] [IsManifold (𝓡∂ 3) ∞ S]
    (ι : S → M) (N : (x : S) → TangentSpace 𝓘(ℝ, E) (ι x))
    (hF : IsUntwistedHomotheticFillIn g K U ι N) :
    (∀ x ∈ (𝓡∂ 3).interior S, g.form (ι x) (K (ι x)) (K (ι x)) < 0) ∧
    ∀ (D : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
      (_hcomp : g.toPseudoRiemannianMetric.Compatible D)
      (ht : D.torsion = 0)
      (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V),
      (∀ x : S, homotheticBivector g.toPseudoRiemannianMetric D K (ι x) = 0) ∧
      (∀ x : S, D K (ι x) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (ι x))) ∧
      (∀ x : S, curvatureTensor D hs ht (ι x) = 0)
```

## External Problem & Closest Known Literature

1. **Shlapentokh-Rothman (*C. R. Mécanique* 353 (2025), §4.2.1, pp. 399–400, `doi:10.5802/crmeca.284`)**:
   Studies 4D Fefferman–Graham self-similar (FGSS) vacuum spacetimes ($\mathcal{L}_K g = 2g$, $K = u\partial_u + v\partial_v$, shift $b|_{v=0} = 0$ so $K$ is null and normal along $\{v = 0\}$, with free trace-free incoming shear $\hat{\chi}_{AB}|_{v=0} = u (k_0)_{AB}$) as untwisted naked-singularity exteriors, and states that *"there is no known way to extend a FGSS spacetime to the past of $\{v = 0\}$ in such a way which is compatible with the existence of a past complete Cauchy hypersurface other than by gluing a flat spacetime to the past of $\{v = 0\}$"* (forcing an impulsive shear jump across $\{v = 0\}$ whenever $k_0 \not\equiv 0$).
2. **Shlapentokh-Rothman (*Ann. of Math.* 201 (2025), `arXiv:2204.09891`, §1.1, pp. 8–9 & Footnote 7) and Fefferman–Graham (*The Ambient Metric*, `arXiv:0710.0919`, Ch. 2–3, Theorem 3.7)**:
   Fefferman–Graham reduce past fill-ins along $\{uv = 1\}$ to a 3D Riemannian Poincaré–Einstein metric (which in 3D forces constant sectional curvature and 4D spacetime flatness) **only under the straightness condition** ($\Omega \equiv 1,\ b \equiv 0 \iff \nabla K = \mathrm{Id} \iff \omega := \frac{1}{2} d K^\flat \equiv 0$). By Fefferman–Graham Theorem 3.7, in 4D vacuum ($n = 2$) an untwisted FGSS expansion with seed $(\mathbb{S}^2, \not{g}_0, k_0)$ is straight if and only if $\operatorname{\not{div}}_{\not{g}_0} k_0 = \frac{1}{2}\not{d} R_{\not{g}_0}$, which fails for every non-zero trace-free incoming shear on round $(\mathbb{S}^2, \mathring{\not{g}})$. Without straightness, Shlapentokh-Rothman notes (p. 9, item 3) that quotienting by $K$ produces coupled lapse-shift equations with no clean induced curvature equation.
3. **McIntosh (*Gen. Relativ. Gravit.* 7 (1976), 199–213) and Mars–Sánchez-Pérez (*Class. Quantum Grav.* 2026 / `arXiv:2502.07767`)**:
   Observe locally that $\omega_{ab} = \frac{1}{2}(\nabla_a K_b - \nabla_b K_a)$ satisfies $\nabla_c \omega_{ab} = R_{bacd} K^d$ and source-free Maxwell equations in vacuum, while Mars–Sánchez-Pérez characterize straight ambient metrics assuming $\nabla K = \mathrm{Id}$ (gradient homothety). Neither establishes global vanishing of $\omega$ or $\operatorname{Rm}(g)$ across an untwisted null-cone fill-in without assuming straightness.

## Four-Step Proof Architecture

1. **Orientation-free 3D transgression vector field and automatic boundary tangency**:
   Decompose $g(\nabla_u K, v) = g(u, v) + \omega(u, v)$ so $\frac{1}{2} d(g(K, K)) = K^\flat - \iota_K \omega$. Define the Maxwell stress-energy tensor $T[\omega](u, v) = \operatorname{tr}_g(\omega(u, \cdot) \otimes \omega(v, \cdot)) - \frac{1}{4} g(u, v)\|\omega\|_g^2$ and the tangent vector field $V \in \mathfrak{X}(\Sigma)$ on $(\Sigma, h = \iota^* g)$ by
   $$h(V, w) = -g(K, N)\, T[\omega](K, d\iota(w)) + g(K, d\iota(w))\, T[\omega](N, K).$$
   Along $\partial\Sigma$, $g(K, K) = 0$ and $K \perp T(\partial\Sigma)$ imply $\iota_{\partial\Sigma}^*(\iota_K \omega) = 0$ without extra derivative assumptions, forcing $V(x) \in T_x(\partial\Sigma)$ (vanishing normal boundary flux).
2. **Exact 4D vacuum Gauss–Weingarten divergence identity and compact half-space Stokes**:
   From the homothetic Kostant identity $(\nabla_c \omega)(a, b) = g(R(a, b) c, K)$ and 4D vacuum ($d\omega = 0$, $\operatorname{div}_g \omega = 0$, $\nabla_K \omega = 0$, and $\operatorname{tr}_g T[\omega] = 0$ uniquely in $d = 4$), all extrinsic-curvature terms $g(\nabla_i N, e_j)$ cancel identically on $(\Sigma, h)$ to yield
   $$\operatorname{div}_h V = 4\, T[\omega](N, K) \le 0.$$
   Integrating against a smooth partition of unity on compact $\Sigma$ via the half-space box divergence theorem and Jacobian change of variables gives $\int_\Sigma \operatorname{div}_h V \, d\mu_h = 0$, hence $T[\omega](N, K) \equiv 0$ on $\Sigma$.
3. **Unconditional strict interior timelikeness and global straightness**:
   Pointwise causal dominance $T[\omega](N, K) = 0$ (for $g(K, N) > 0$, $g(K, K) \le 0$) forces $\iota_K \omega \equiv 0$ everywhere on $\Sigma$, hence $\frac{1}{2} d(g(K, K)) = K^\flat$ along $\Sigma$. An interior point $x \in \operatorname{int}(\Sigma)$ with $g(K, K) = 0$ would maximize $g(K, K) \le 0$, giving $d(g(K, K))|_{T_x\Sigma} = 0 \implies K_{\iota(x)} \parallel N_x \implies g(K, K) = -g(K, N)^2 < 0$, contradiction. Thus $g(K, K) < 0$ strictly on $\operatorname{int}(\Sigma)$, which forces $\omega \equiv 0$ on $\operatorname{int}(\Sigma)$ and by continuity $\omega \equiv 0$ ($\nabla K = \mathrm{Id}$) on all of $\Sigma$.
4. **Spacelike Maxwell Cauchy vanishing and 4D Weyl annihilation**:
   Vanishing of $\omega$ along spacelike $\Sigma$ gives zero tangential covariant derivatives on $\operatorname{int}(\Sigma)$, while $d\omega = 0$ and $\operatorname{div}_g \omega = 0$ eliminate all normal derivatives $(\nabla_N \omega)_{ij}$ and $(\nabla_N \omega)_{0j}$. Hence $\nabla \omega = 0$ and $g(R(a, b) c, K) = 0$ on $\operatorname{int}(\Sigma)$; for strictly timelike $K$ and $\operatorname{Ric}(g) = 0$ in $d = 4$, both electric and magnetic Weyl parts vanish, giving $\operatorname{Rm}(g) = 0$ on $\operatorname{int}(\Sigma)$ and by continuity on all of $\Sigma$.
