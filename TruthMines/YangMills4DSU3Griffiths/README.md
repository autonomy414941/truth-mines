# Volume-Independent and Infinite-Volume $\mathbb{Z}^4$ Disproof of Non-Abelian Griffiths' First and Second Inequalities in 4D $SU(3)$ Lattice Yang–Mills Theory

The namespace is `TruthMines.YangMills4DSU3Griffiths`. The headline theorem is
[`su3_4d_infinite_volume_griffiths_disproof`](Main.lean) (with the finite-torus specialization
[`su3_4d_griffiths_disproof`](Main.lean) retained as a direct corollary), built on periodic-torus
minimal-surface uniqueness [`minimal_z3_surface_unique`](MinimalSurface.lean), exact 55th- and
56th-order localized Haar trace evaluations
([`integral_wilsonLoopReal_mul_witnessPlaq_mul_subsetPow_fifty_five`](TraceReduction.lean),
[`integral_wilsonLoopReal_mul_subset_mul_subsetPow_fifty_five`](TraceReduction.lean),
[`integral_wilsonLoopReal_mul_pow_fifty_six`](TraceReduction.lean)), and Dobrushin–Wasserstein
strong-coupling uniqueness and polynomial-volume 4D box decoupling ([`Dobrushin.lean`](Dobrushin.lean)).

## Result and comparison with prior art

On four-dimensional periodic hypercubic tori $\Lambda_M = (\mathbb{Z}/M\mathbb{Z})^4$ and in the
infinite-volume thermodynamic limit $M \to \infty$ on $\mathbb{Z}^4$, consider standard $SU(3)$
Wilson lattice Yang–Mills theory (pure four-dimensional lattice QCD) with product Haar probability
measure $d\mu_M(U) = \prod_e dU_e$ and Wilson action

$$
  S_W(\beta, U) = \beta \sum_{p \in \mathcal{P}(\Lambda_M)} \left(1 - \frac{1}{3}\operatorname{Re}\operatorname{Tr}(U_p)\right),
$$

and write $\langle F \rangle_{3,M,\beta}$ and $\operatorname{Cov}_{3,M,\beta}(F, G)$ for the
corresponding Gibbs expectation and connected covariance. For the explicit non-self-intersecting
62-link simple closed lattice loop $\gamma_M = \mathrm{witnessLoop}\ M$ embedded inside the fixed
coordinate box $B_{4,4} = [0,4]\times[0,6]\times[0,2]\times[0,2] \subset \Lambda_M$, normalized
fundamental Wilson loop observable $u(U_{\gamma_M}) = \frac{1}{3}\operatorname{Re}\operatorname{Tr}(U_{\gamma_M})$,
and deterministic single plaquette $Q_M = \mathrm{witnessPlaquette}\ M$ (the canonical index-`0`
plaquette of the unique minimal $\mathbb{Z}_3$ spanning 2-chain $\Sigma_4^{(3)}$), we prove
unconditionally (`su3_4d_infinite_volume_griffiths_disproof`):

1. **Simple closed lattice loop.** For every $M \ge 8$, $\gamma_M$ is a non-empty simple
   (vertex-disjoint and link-disjoint, non-self-intersecting) closed lattice walk on $\Lambda_M$.
2. **Existence and differentiability of the $\mathbb{Z}^4$ infinite-volume thermodynamic limit.**
   There exist infinite-volume limit functions $W_\infty, C_\infty : \mathbb{R} \to \mathbb{R}$
   such that as $M \to \infty$ (over $M : \mathbb{N}_+$), the finite-volume expectations
   $\beta \mapsto \langle u(U_{\gamma_M}) \rangle_{3,M,\beta}$ and single-plaquette covariances
   $\beta \mapsto \operatorname{Cov}_{3,M,\beta}(u(U_{\gamma_M}), u(U_{Q_M}))$ converge uniformly
   on $(0, 1/25000)$ (`TendstoUniformlyOn`) to $W_\infty$ and $C_\infty$, and for every
   $\beta \in (0, 1/25000)$, $W_\infty$ is differentiable at $\beta$ (`DifferentiableAt ℝ W_inf β`)
   with $\frac{d}{d\beta}\langle u(U_{\gamma_M}) \rangle_{3,M,\beta} \to W_\infty'(\beta)$ as
   $M \to \infty$.
3. **Volume-independent threshold $\beta_0 > 0$ and strict infinite-volume negativity.** There
   exists a single volume-independent threshold $\beta_0 \in (0, 1/25000]$ (independent of $M$)
   such that for every inverse coupling $\beta \in (0, \beta_0)$:
   - $W_\infty(\beta) < 0$ (disproving Griffiths' first inequality in the $\mathbb{Z}^4$
     infinite-volume limit for simple fundamental $SU(3)$ Wilson loops),
   - $W_\infty'(\beta) < 0$ (disproving coupling monotonicity of simple fundamental $SU(3)$ Wilson
     loops in the $\mathbb{Z}^4$ infinite-volume limit),
   - $C_\infty(\beta) < 0$ (disproving Griffiths' second inequality between simple fundamental
     $SU(3)$ Wilson loops and an elementary plaquette in the $\mathbb{Z}^4$ infinite-volume limit),
     and
   - simultaneously, for every finite periodic torus size $M \ge 63$,
     $\langle u(U_{\gamma_M}) \rangle_{3,M,\beta} < 0$,
     $\frac{d}{d\beta}\langle u(U_{\gamma_M}) \rangle_{3,M,\beta} < 0$, and
     $\operatorname{Cov}_{3,M,\beta}(u(U_{\gamma_M}), u(U_{Q_M})) < 0$ at the same universal
     threshold $\beta_0$.

This removes the finite-volume degeneration $\beta_0(M) \sim e^{-6M^4} \to 0$ of naive global
torus Taylor expansions (`#800`) by combining Dobrushin–Wasserstein single-site contraction on
$SU(3)^{\mathcal{E}(\Lambda_M)}$ with localized finite-ball Taylor expansion (`R₁ = 60`, `R₂ = 121`)
and polynomial 4D box growth (`≤ 4(2L+10)⁴` links and `≤ 16(2L+9)⁴` plaquettes).

### Context and closest known results

Non-Abelian Griffiths' first and second inequalities—positivity of Wilson-loop expectations
$\langle u(U_\gamma) \rangle_\beta \ge 0$ and positivity of Wilson-loop / plaquette covariances
$\operatorname{Cov}_\beta(u(U_\gamma), u(U_Q)) \ge 0$ (hence coupling monotonicity
$\frac{d}{d\beta}\langle u(U_\gamma) \rangle_\beta \ge 0$)—are the natural non-Abelian analogues of
the Abelian lattice gauge correlation inequalities established via Ginibre's representation
(*Commun. Math. Phys.* **16** (1970), 310–328) for $U(1)$ and $\mathbb{Z}_N$ theories, which
underpin the Osterwalder–Seiler / Seiler monotonicity and comparison framework (*Ann. Physics*
**110** (1978), 440–471; *Gauge Theories as a Problem of Constructive Quantum Field Theory and
Statistical Mechanics*, Springer LNP **159**, 1982). In 4D $\mathbb{Z}_2$ Ising lattice gauge
theory, S. Chatterjee (*Commun. Math. Phys.* **377** (2020), 307–340;
[`arXiv:1811.09770`](https://arxiv.org/abs/1811.09770), Theorem 4.2 in the published version and
Section 1.2; Theorem 6.1 bounds negative-plaquette probabilities) established
$\langle W_\gamma \rangle_\beta \in [0, 1]$ via duality while emphasizing the lack of a direct
probabilistic proof of Wilson-loop positivity and motivating extensions of such methods and
structural positivity properties to non-Abelian $SU(2)$ and $SU(3)$ lattice gauge theories.

The closest prior non-Abelian disproof outside this repository is due to L. Eriksson
([`ARR-2026-1F8QB3DZFZ8HEVF9`](https://airr.science/papers/ARR-2026-1F8QB3DZFZ8HEVF9/ARR-2026-1F8QB3DZFZ8HEVF9-v1.pdf),
Theorems 1.2(c) and 1.3(b), pp. 4–5, Dec 2026), who disproved Griffiths' first and second
inequalities in 3D and 4D for pseudoreal gauge groups **$SU(2)$ and $Sp(N)$** using a **32-link**
simple closed lattice loop $C_2$ of minimum mod-2 area $A_2 = 16$ bounding **four** minimizing
embedded Möbius bands (within a family $C_L$, $L \ge 3$, of minimum mod-2 area $4L + 8$), relying
crucially on the negative Frobenius–Schur indicator $\nu_2(\mathbf{2N}) = -1$. For all $SU(N)$ with
$N \ge 3$—including physical $SU(3)$ lattice QCD—the fundamental representation is complex
($\nu_2(\mathbf{N}) = 0$), so standard 2-sheeted Möbius boundaries carry non-zero $\mathbb{Z}_N$
center charge $2 \not\equiv 0 \pmod N$ and cannot produce a leading single-sheeted non-orientable
sign flip. Within this repository, PR `#800` first established the finite-torus 4D $SU(3)$
counterexample `su3_4d_griffiths_disproof` with an $M$-dependent threshold $\beta_0(M) > 0$; the
present upgrade proves existence of the $\mathbb{Z}^4$ thermodynamic limit and a single
volume-independent threshold $\beta_0 \in (0, 1/25000]$.

Our 62-link 4D witness loop $\gamma = C_4^{(3)}$ overcomes the $\nu_2(\mathbf{3}) = 0$ obstruction
by routing a 3-sheeted twisted core beam along $x_1$ across the orthogonal plane pairs $(x_0, x_2)$,
$(x_0, x_3)$, and $(x_2, x_3)$ inside $B_{4,4} \subset \Lambda_M$. Its unique minimal $\mathbb{Z}_3$
spanning 2-chain $\Sigma_4^{(3)}$ has exact support size $A_3 = 56$ plaquettes ($56 \times 4 = 224$
plaquette-edge incidences), partitioned across:
- **62** witness-boundary links (each appearing once in $\gamma$ and once with opposite orientation
  in $\Sigma_4^{(3)}$),
- **57** two-plaquette interior links (each appearing twice with opposite orientations in
  $\Sigma_4^{(3)}$, accounting for $57 \times 2 = 114$ incidences), and
- **16** triple-junction seam links along the closed seam $w_0$ (each appearing three times with
  identical orientation in $\Sigma_4^{(3)}$, accounting for $16 \times 3 = 48$ incidences).

In the 119-step multi-trace reduction (`traceStepsCert`), **57** opposite-orientation link
pairs—comprising **23** witness-boundary links and **34** two-plaquette interior links, and **zero**
seam links—are integrated out via 56 quadratic Haar merges and 1 quadratic Haar split to produce
the factor $(1/3)^{57}$, while the remaining **62** opposite-orientation link pairs (39
witness-boundary links and 23 two-plaquette interior links) cancel algebraically via adjacent
$U_e U_e^{-1} = I_3$ cancellations. This leaves the two-word seam state $[w_0^2, w_0]$, where one
separate cubic $SU(3)$ Haar integration (`integral_multiTrace_seam_sq`) evaluates the determinantal
invariant

$$
  \int_{SU(3)} \operatorname{Tr}(g)\operatorname{Tr}(g^2)\,d\mu_{SU(3)}(g) = -1,
$$

yielding the exact localized leading coefficients (independent of $M \ge 63$ and persisting to
$M \to \infty$):

$$
  W_\infty(\beta) = -\frac{1}{9 \cdot 18^{56}}\,\beta^{56} + O(\beta^{57}), \qquad
  W_\infty'(\beta) = -\frac{56}{9 \cdot 18^{56}}\,\beta^{55} + O(\beta^{56}), \qquad
  C_\infty(\beta) = -\frac{1}{9 \cdot 18^{56}}\,\beta^{55} + O(\beta^{56}).
$$

## Proof architecture and module layout

Every declaration in this package lies in the transitive dependency closure of
`su3_4d_infinite_volume_griffiths_disproof` (together with its 2-line finite-volume corollary
`su3_4d_griffiths_disproof`):

- [`Model.lean`](Model.lean) — $SU(3)$ topological group and normalized bi-invariant Haar measure
  `su3Haar`, $\mathbb{Z}_3$ center phases, 4D periodic torus $(\mathbb{Z}/M\mathbb{Z})^4$, Wilson
  action `wilsonAction3`, Gibbs expectation `wilsonExpectation3`, fluctuation–dissipation identity
  `hasDerivAt_wilsonExpectation3`, and simple closed loops `IsSimpleClosedLoop`.
- [`HaarSU3.lean`](HaarSU3.lean) — Elementary representation-theory-free proofs of the $SU(3)$ Haar
  identities $\int U_{ij}\overline{U_{kl}} = \frac{1}{3}\delta_{ik}\delta_{jl}$,
  $\int \operatorname{Tr}(Ag)\operatorname{Tr}(g^{-1}B) = \frac{1}{3}\operatorname{Tr}(AB)$,
  $\int \operatorname{Tr}(AgBg^{-1}) = \frac{1}{3}\operatorname{Tr}(A)\operatorname{Tr}(B)$, and
  $\int \operatorname{Tr}(g)\operatorname{Tr}(g^2) = -1$ (proved via the $3 \times 3$ adjugate
  identity $\operatorname{Tr}(g^2) = \operatorname{Tr}(g)^2 - 2\operatorname{Tr}(g^{-1})$, signed
  permutation matrices applied to $\int_{SU(3)} \det(g)\,dg = 1$, and diagonal phase multiplication
  cancelling $\int g_{ii}^3 = 0$ and $\int g_{ii}^2 g_{jj} = 0$), together with $\mathbb{Z}_3$
  center link-twist vanishing and multi-trace merge/split/seam rules.
- [`MinimalSurfaceCert.lean`](MinimalSurfaceCert.lean) — Kernel-reduced (`:= rfl`, zero
  `native_decide`) certificate tables in $B_{4,4}$: 176 sparse $\mathbb{Z}_3$ dual packing
  1-cochains with natural weights summing to $672 = 56 \times 12$ and plaquette capacities $\le 12$
  (tight on 100 plaquettes), plus an explicit $98 \times 98$ $\mathbb{F}_3$ RREF dual witness and
  enumeration of all 8 non-zero 2D kernel shifts (each having support weight $\ge 58 > 56$).
- [`TraceReductionCert.lean`](TraceReductionCert.lean) — Kernel-reduced (`:= rfl`, zero
  `native_decide`) verification of simplicity of the 62-link loop $C_4^{(3)}$ and the explicit
  119-step multi-trace reduction (56 merges and 1 split across 23 witness-boundary links and 34
  two-plaquette interior links, plus 62 adjacent inverse cancellations) reducing to $[w_0^2, w_0]$
  with $k = 57$ quadratic Haar integrations.
- [`MinimalSurfaceBox.lean`](MinimalSurfaceBox.lean) — Exact $\mathbb{Z}_3$ chain-complex soundness
  of the dual packing and $\mathbb{F}_3$ RREF certificates, proving finite-box uniqueness
  `box_minimal_z3_surface_unique`.
- [`MinimalSurface.lean`](MinimalSurface.lean) — Periodic-torus embedding $B_{4,4} \hookrightarrow
  (\mathbb{Z}/M\mathbb{Z})^4$, loop simplicity `isSimpleClosedLoop_witnessLoop`, and
  clamped-unwrapping + 3D slice zero-cycle proof of global torus minimal-surface uniqueness
  `minimal_z3_surface_unique` for all $M \ge 63$.
- [`TraceReduction.lean`](TraceReduction.lean) — Step-by-step soundness of `applyTraceStep`,
  final cubic seam integration `integral_multiTrace_sigmaSurface`, exact lower-moment vanishing for
  arbitrary plaquette subsets ($n < 56$ for the loop expectation and $n < 55$ for single-plaquette
  and subset-sum products), and $55!$- / $56!$-permutation evaluations for localized subset actions
  containing $\Sigma_4^{(3)}$.
- [`Dobrushin.lean`](Dobrushin.lean) — Inhomogeneous plaquette-coupling Gibbs expectations
  `inhomExpectation3`, single-link conditional Gibbs kernels and Dobrushin interdependence bound
  (`≤ 768 β ≤ 1/2`), iterated Glauber-update oscillation contraction along lattice link-distance
  balls `linkBall`, action-interpolation decoupling of distant plaquettes, polynomial 4D cube
  cardinalities (`≤ 4(2L+10)⁴` links, `≤ 16(2L+9)⁴` plaquettes), and $M$-independent finite-box
  Gibbs expectations `boxExpectation3` on `BoxConfig3 L`.
- [`Main.lean`](Main.lean) — Volume-uniform localized strong-coupling Taylor expansion
  `uniform_strong_coupling_griffiths_disproof`, uniform Cauchy convergence on $(0, 1/25000)$ of the
  Wilson-loop expectation, single-plaquette covariance, and $\beta$-derivative as $M \to \infty$,
  and the headline theorem `su3_4d_infinite_volume_griffiths_disproof` (with finite-torus corollary
  `su3_4d_griffiths_disproof`).
