# Smooth Connected-Horizon 4D Stationary Vacuum Kerr Uniqueness

## Mathematical Statement

Every smooth ($C^\infty$) four-dimensional asymptotically flat stationary vacuum ($\mathrm{Ric}(G) = 0$) black hole domain of outer communications $\mathcal{E}$ bounded by a single connected non-expanding future event horizon $\mathcal{H} \cong \mathbb{R} \times S^2$ is globally stationary and time-orientation-preservingly isometric to a Kerr exterior of positive mass $M = M_{\mathrm{ADM}} > 0$ and spin parameter $0 \le a \le M$ (covering Schwarzschild $a = 0$, sub-extremal rotating Kerr $0 < a < M$, and extremal rotating Kerr $a = M$ at zero mean surface gravity $\langle \kappa \rangle = 0$), with horizon area and area-averaged mean surface gravity

$$
\mathcal{A} = 8\pi M\bigl(M + \sqrt{M^2 - a^2}\bigr), \qquad
\langle \kappa \rangle = \frac{\sqrt{M^2 - a^2}}{2M\bigl(M + \sqrt{M^2 - a^2}\bigr)}.
$$

Neither real analyticity ($C^\omega$), global axisymmetry or circularity, positive surface gravity ($\kappa > 0$) or a bifurcation two-sphere, orthogonal null non-trapping, pre-assumed absence of isolated ergobubbles, nor a local Hawking Killing collar near $\mathcal{H}$ is assumed.

## Formal Mapping (`Statement.lean` and `Statement/KerrModel.lean`)

- `SpacetimeModel`, `Ambient4 δ`, `Exterior4`: 4D Cartesian coordinate space $\mathbb{R}^4$, the open collared domain $\mathbb{R} \times \{q \in \mathbb{R}^3 \mid 1 - \delta < \|q\|\}$ containing $\mathcal{H} = \{\|q\| = 1\}$, and the open exterior $\mathcal{E} = \mathbb{R} \times \{q \in \mathbb{R}^3 \mid 1 < \|q\|\}$.
- `KerrExterior4 M a`, `kerrMetric4 hM a`, `kerrTimeOrientation4 hM a`: reference global axis-regular 4D Cartesian Kerr–Schild exterior `TruthMines.Core.Geometry.Lorentzian.LorentzianMetric` and `TimeOrientation` for $M > 0$ and $0 \le a \le M$.
- `SmoothConnectedVacuumBlackHole4`: packages a native `LorentzianMetric I₀ (Ambient4 δ_collar)` and `TimeOrientation` satisfying:
  - `vacuum`: intrinsic Ricci-flatness `G.IsVacuum` across `Ambient4 δ_collar`,
  - `stationary_killing`: `T = ∂_{x₀}` is an intrinsic Killing field (`IsIntrinsicKillingOn`),
  - `cauchy_slice`, `slice_spacelike`: `{x₀ = 0}` is a smooth spacelike Cauchy hypersurface of `(Exterior4, G|_{Exterior4})` extending spacelikely across `C = {0} × S²`,
  - `asymptotic_end`, `future_at_end`, `doc_access`: $C^5$ harmonic Schwarzschild-monopole decay $G - g_{\mathrm{Schw}}(M_{\mathrm{adm}}) = O_5(r^{-1-\nu})$ ($M_{\mathrm{adm}} > 0$, $0 < \nu < 1$), timelike future-directedness of $T$ on the asymptotic end, and two-way chronological access (`Chronological`) between every event of `Exterior4` and the asymptotic end,
  - `horizon_null_orthogonal`, `horizon_future_outward`, `horizon_nonexpanding`: $\mathcal{H} = \{\|q\| = 1\}$ is a future null hypersurface with stationary-normalized null generator $V = T - Y_H$ ($Y_H$ tangent to $S^2$, not assumed Killing on $\mathcal{E}$) and vanishing null second fundamental form with respect to the intrinsic Levi-Civita connection of $G$.
- `GlobalKerrClassification4` and `Claim.smooth_connected_stationary_vacuum_kerr_uniqueness`: existence of $0 < M = M_{\mathrm{adm}}$, $0 \le a \le M$, exact Kerr formulas for `horizonArea` and `meanSurfaceGravity`, and a global smooth diffeomorphism `F : OpenPartialHomeomorph Exterior4 (KerrExterior4 M a)` (`F.source = Set.univ`, `F.target = Set.univ`) satisfying `LorentzianMetric.IsLocalIsometry`, `F_* T = ∂_{x₀}`, and time-orientation preservation.

## Model Boundary and Relation to Literature

- **Stationary product chart boundary**: `SmoothConnectedVacuumBlackHole4` begins after the classical topological-censorship and harmonic end-improvement step (P. T. Chruściel and J. Lopes Costa, *On uniqueness of stationary vacuum black holes*, Class. Quantum Grav. 25 (2008), 235013, `arXiv:0806.0016`, Definition 1.1 and Theorem 4.11; R. Beig and P. T. Chruściel, `arXiv:gr-qc/9510015`; D. A. Lee, M. Lesourd, and R. Unger, `arXiv:2112.12017`), which identifies an abstract $I^+$-regular connected-horizon domain of outer communications and its future horizon collar with $\mathbb{R} \times \{1 - \delta < \|q\|\}$, equips the asymptotic end with harmonic Schwarzschild-monopole coordinates of positive mass $M_{\mathrm{adm}} > 0$, and establishes vanishing horizon expansion and shear via Raychaudhuri's equation.
- **Advancement beyond existing results**:
  - Y. Huang, J. Li, J. Li, and X.-P. Zhu (`arXiv:2611.16853`) require a *non-degenerate* bifurcate Killing horizon ($\kappa > 0$ with a bifurcation two-sphere), explicitly leaving the degenerate/extremal rotating case open.
  - A. F. Radu (`arXiv:2609.23872`, `arXiv:2610.09729`) requires either orthogonal null non-trapping plus a bifurcation sphere or small angular momentum.
  - Prior formalization `#1523` (`SmoothExtremalKerrUniqueness`) assumed both an orthogonal non-trapping condition and a local Hawking axial Killing collar in its input data. The present theorem removes real analyticity, bifurcation spheres, non-degeneracy, orthogonal non-trapping, and the local Hawking Killing collar simultaneously for all $0 \le a \le M$.
