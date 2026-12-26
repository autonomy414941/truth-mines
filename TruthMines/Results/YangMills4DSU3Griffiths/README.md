# Disproof of Non-Abelian Griffiths' First and Second Inequalities in 4D $SU(3)$ Lattice Yang–Mills Theory

The namespace is `TruthMines.Results.YangMills4DSU3Griffiths`. The main statement is
[`su3_4d_griffiths_disproof`](Solution.lean) (statement in [`Statement.lean`](Statement.lean)), built on periodic-torus minimal-surface uniqueness
[`minimal_z3_surface_unique`](MinimalSurface.lean) and exact 56th-order Haar trace evaluation
[`integral_wilsonLoopReal_mul_pow_fifty_six`](TraceReduction.lean).

## Result and comparison with prior art

On every four-dimensional periodic hypercubic lattice $\Lambda_M = (\mathbb{Z}/M\mathbb{Z})^4$ of
linear extent $M \ge 63$, consider standard $SU(3)$ Wilson lattice Yang–Mills theory (pure
four-dimensional lattice QCD) with product Haar probability measure $d\mu_M(U) = \prod_e dU_e$ and
Wilson action

$$
  S_W(\beta, U) = \beta \sum_{p \in \mathcal{P}(\Lambda_M)} \left(1 - \frac{1}{3}\operatorname{Re}\operatorname{Tr}(U_p)\right),
$$

and write $\langle F \rangle_{3,M,\beta}$ and $\operatorname{Cov}_{3,M,\beta}(F, G)$ for the
corresponding finite-volume Gibbs expectation and covariance. We construct an explicit
non-self-intersecting 62-link simple closed lattice loop $\gamma = \mathrm{witnessLoop}\ M$
embedded inside the finite coordinate box $B_{4,4} = [0,4]\times[0,6]\times[0,2]\times[0,2] \subset
\Lambda_M$, write $u(U_\gamma) = \frac{1}{3}\operatorname{Re}\operatorname{Tr}(U_\gamma)$ for its
normalized fundamental Wilson loop observable, and prove unconditionally
(`su3_4d_griffiths_disproof`):

1. **Simple closed lattice loop.** $\gamma$ is a non-empty simple (vertex-disjoint and
   link-disjoint, non-self-intersecting) closed lattice walk on $\Lambda_M$.
2. **Finite-volume disproof of non-Abelian Griffiths' first and second inequalities.** For each
   $M \ge 63$, there exists a finite-volume threshold $\beta_0(M) > 0$ such that for every inverse
   coupling $\beta \in (0, \beta_0(M))$:
   - $\langle u(U_\gamma) \rangle_{3,M,\beta} < 0$ (disproving Griffiths' first inequality
     $\langle u(U_\gamma) \rangle \ge 0$ for simple fundamental $SU(3)$ Wilson loops),
   - $\frac{d}{d\beta}\langle u(U_\gamma) \rangle_{3,M,\beta} < 0$ (disproving coupling
     monotonicity of simple fundamental $SU(3)$ Wilson loops), and
   - there exists an elementary plaquette $Q \in \mathcal{P}(\Lambda_M)$ such that
     $\operatorname{Cov}_{3,M,\beta}(u(U_\gamma), u(U_Q)) < 0$ (disproving Griffiths' second
     inequality between simple Wilson loops and elementary plaquettes).

Here $\beta_0(M)$ is constructed via an elementary finite-volume Taylor remainder bound on
$\Lambda_M$ and depends on $M$; this package establishes a finite-volume counterexample on every
periodic torus $\Lambda_M$ with $M \ge 63$ and does not claim a volume-uniform or infinite-volume
threshold.

### Context and closest known results

In Abelian $U(1)$ and $\mathbb{Z}_N$ lattice gauge theories, Ginibre's correlation inequalities
(*Commun. Math. Phys.* **16** (1970), 310–328) establish both Griffiths' first inequality
$\langle \operatorname{Re}\chi(U_\gamma) \rangle_\beta \ge 0$ and Griffiths' second inequality
$\operatorname{Cov}_\beta(\operatorname{Re}\chi(U_\gamma), \operatorname{Re}\chi(U_Q)) \ge 0$ for
all couplings $\beta \ge 0$, forming the backbone of the Osterwalder–Seiler / Seiler monotonicity
and comparison framework (*Ann. Physics* **110** (1978), 440–471; *Gauge Theories as a Problem of
Constructive Quantum Field Theory and Statistical Mechanics*, Springer LNP **159**, 1982). In 4D
$\mathbb{Z}_2$ lattice gauge theory, S. Chatterjee (*Commun. Math. Phys.* **377** (2020), 307–340;
[`arXiv:1811.09770`](https://arxiv.org/abs/1811.09770), Theorem 6.1 and Section 1.2) established
$\langle W_\gamma \rangle_\beta \in [0, 1]$ via duality while noting the absence of a direct
probabilistic explanation for Wilson-loop positivity and highlighting extensions to non-Abelian
$SU(2)$ and $SU(3)$ lattice gauge theories as of major physical interest.

The closest prior non-Abelian disproof is due to L. Eriksson
([`ARR-2026-1F8QB3DZFZ8HEVF9`](https://airr.science/papers/ARR-2026-1F8QB3DZFZ8HEVF9/ARR-2026-1F8QB3DZFZ8HEVF9-v1.pdf),
Theorems 1.2(c) and 1.3(b), pp. 4–5, Dec 2026), who disproved Griffiths' first and second
inequalities in 3D and 4D for pseudoreal gauge groups **$SU(2)$ and $Sp(N)$** using a **32-link**
simple closed lattice loop $C_2$ of minimum mod-2 area $A_2 = 16$ bounding **four** minimizing
embedded Möbius bands (within a family $C_L$, $L \ge 3$, of minimum mod-2 area $4L + 8$), relying
crucially on the negative Frobenius–Schur indicator $\nu_2(\mathbf{2N}) = -1$. For all $SU(N)$ with
$N \ge 3$—including physical $SU(3)$ lattice QCD—the fundamental representation is complex
($\nu_2(\mathbf{N}) = 0$), so standard 2-sheeted Möbius boundaries carry non-zero $\mathbb{Z}_N$
center charge $2 \not\equiv 0 \pmod N$ and cannot produce a leading single-sheeted non-orientable
sign flip.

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

giving the exact leading expansion

$$
  \langle u(U_\gamma) \rangle_{3,M,\beta}
  = -\frac{1}{9 \cdot 18^{56}}\,\beta^{56} + O(\beta^{57}) < 0
  \qquad (\beta \to 0^+).
$$

## Proof architecture and module layout

Every declaration in this package lies in the transitive dependency closure of
`su3_4d_griffiths_disproof`:

- [`Model.lean`](Model.lean) — uses [shared $SU(N)$ Haar](../../Core/MeasureTheory/GaugeTheory/SUNHaar.lean)
  specialized to `sunHaar 3`; provides $\mathbb{Z}_3$ center phases, 4D periodic torus $(\mathbb{Z}/M\mathbb{Z})^4$, Wilson
  action `wilsonAction3`, Gibbs expectation `wilsonExpectation3`, fluctuation–dissipation identity
  `hasDerivAt_wilsonExpectation3`, and simple closed loops `IsSimpleClosedLoop`.
- [`HaarSU3.lean`](HaarSU3.lean) — Specializes the shared fundamental $SU(N)$ Haar trace-sewing
  and trace-splitting identities
  $\int \operatorname{Tr}(Ag)\operatorname{Tr}(g^{-1}B) = \frac{1}{3}\operatorname{Tr}(AB)$ and
  $\int \operatorname{Tr}(AgBg^{-1}) = \frac{1}{3}\operatorname{Tr}(A)\operatorname{Tr}(B)$
  from
  [`SUNSchurWeingarten.lean`](../../Core/MeasureTheory/GaugeTheory/SUNSchurWeingarten.lean) and
  proves the cubic $SU(3)$ identity $\int \operatorname{Tr}(g)\operatorname{Tr}(g^2) = -1$ (via
  diagonal $SU(3)$ reflections/phases including `diagI3`, signed pair-swaps `signedSwap*Mat`, and
  3-cycle permutations), together with $\mathbb{Z}_3$ center
  link-twist vanishing and multi-trace merge/split/seam rules.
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
   final cubic seam integration `integral_multiTrace_sigmaSurface`, exact lower-moment vanishing
  `integral_wilsonLoopReal_mul_pow_eq_zero_of_lt` ($n < 56$), and $56!$-permutation evaluation of
  `integral_wilsonLoopReal_mul_pow_fifty_six`.
- [`Statement.lean`](Statement.lean) & [`Solution.lean`](Solution.lean) — 4D `SU(3)` lattice
  Wilson model specializations, 62-link witness loop `witnessLoop`, `Claim.su3_4d_griffiths_disproof`,
  and top-level proof `su3_4d_griffiths_disproof`.
- [`Main.lean`](Main.lean) — Elementary Lagrange-remainder exponential bound
  `abs_exp_sub_taylorExp_le` and finite-volume strong-coupling Griffiths I & II disproof
  `strong_coupling_griffiths_disproof`.
