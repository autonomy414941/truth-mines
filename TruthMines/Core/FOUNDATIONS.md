# Maintainer-Approved Core Foundation Tracks

This file is the canonical registry of active maintainer-approved foundation tracks under `TruthMines/Core/` (see [AGENTS.md](../../AGENTS.md) and [REVIEW.md](../../REVIEW.md)). Edits to this file require maintainer review.

This is an active permit list, not a backlog or catalog: remove a track once it is completed or retired (completed modules are cataloged in [TruthMines/Core/README.md](README.md), and git history preserves past tracks).

A foundation PR must:
- reference an active track listed below on `main`,
- follow [TruthMines/Core/README.md](README.md) conventions (`module`, narrow `public import`, `@[expose] public section`, no upward imports),
- connect directly to existing `TruthMines/Core/` definitions rather than introducing parallel proxies, and
- unconditionally prove at least one substantive established theorem from the standard literature for its track (standard Lean kernel axioms only, zero `sorry`).

For a new track's first PR, requesting early feedback via your early-feedback channel with the core types and downstream interface signatures is encouraged before heavy proof work, rather than opening a Draft PR.

---

## Active Tracks

### 1. Adelic $\mathrm{GL}_n(\mathbb{A}_F)$ Automorphic Representations (`gln-automorphic`)

- **Namespace:** `TruthMines.Core.NumberTheory.Automorphic` (following [TruthMines/Core/README.md](README.md))
- **Unblocks:** Unconditional non-abelian Global Langlands Functoriality over number fields (including non-normal quintic automorphic transfer into $\mathrm{GL}_5(\mathbb{A}_F)$, higher solvable and non-solvable Strong Artin conjectures, and $\mathrm{GL}_n$ automorphic $L$-functions).
- **Required integration:** Build directly on existing `TruthMines.Core.NumberTheory.Arith` (`Adele`, `CFT`, `Thesis`, `Artin`) and `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis` (avoiding duplicate adele, local-field, CFT, or Dedekind-zeta models).
- **Target classical theorems (staged PRs; module layout, ordering, and proof design left to contributors):**
  1. **Automorphic representations & Strong Multiplicity One:** Cuspidal and isobaric automorphic representations of $\mathrm{GL}_n(\mathbb{A}_F)$ ($n \ge 2$), unramified Satake parameters, and Strong Multiplicity One (Jacquet–Shalika).
  2. **Completed Rankin–Selberg $L$-functions & converse theorems:** Completed Rankin–Selberg $L$-functions (meromorphic/analytic continuation, functional equation, finite order, pole characterization), Euler-product positivity comparison where needed, and the $\mathrm{GL}_2 / \mathrm{GL}_3$ converse theorems (Jacquet–Langlands, Jacquet–Piatetski-Shapiro–Shalika).
  3. **Prime-degree cyclic automorphic induction and descent:** Prime-degree cyclic automorphic induction and quadratic base change / descent for $\mathrm{GL}_n(\mathbb{A}_F)$, including characterization of the descent fiber (Arthur–Clozel).

### 2. Elliptic Curve Arithmetic, Modular Symbols & Iwasawa Theory (`elliptic-iwasawa`)

- **Namespace:** `TruthMines.Core.NumberTheory.EllipticArithmetic` (following [TruthMines/Core/README.md](README.md))
- **Unblocks:** General Birch–Swinnerton-Dyer Conjecture (analytic rank, $\mathrm{Ш}$ finiteness, leading-coefficient formula), Hasse–Weil analytic continuation and functional equation, Bloch–Kato Tamagawa number conjecture, Fontaine–Mazur, and General Sato–Tate.
- **Required integration:** Build directly on Mathlib's `WeierstrassCurve` and `WeierstrassCurve.LSeries`, `TruthMines.Core.NumberTheory.Arith` (`Adele`, `CFT`, `Local`, `Place`, `AlgHeight`), and `TruthMines.Core.NumberTheory.Automorphic` as it lands (avoiding parallel curve models or uncontinued `LSeries 1` proxies).
- **Target classical theorems (staged PRs; module layout, ordering, and proof design left to contributors):**
  1. **Descent, Selmer groups & heights:** Mordell–Weil theorem, Néron–Tate canonical height pairing (positivity and nondegeneracy modulo torsion), local and global Galois cohomology, $n$- and $p^\infty$-Selmer groups, Tate–Shafarevich group $\mathrm{Ш}$, and the alternating Cassels–Tate pairing.
  2. **Modularity, $L$-functions & $p$-adic $L$-functions:** Modular curves and modular symbols, analytic continuation and functional equation of $L(E, s)$ agreeing with `WeierstrassCurve.LSeries` on $\operatorname{Re}(s) > 3/2$, and construction/interpolation of cyclotomic (ordinary and supersingular) and anticyclotomic $p$-adic $L$-functions.
  3. **Euler systems, Heegner points & Iwasawa theory:** Heegner points and the Gross–Zagier / Kolyvagin theorems (analytic rank $\le 1$), Mazur's control theorem, and Kato's Euler system / cyclotomic Iwasawa Main Conjecture divisibility.

### 3. 4D Lorentzian Geometry & Vacuum Einstein Hyperbolic PDEs (`lorentzian-einstein-pde`)

- **Namespace:** `TruthMines.Core.Geometry.Lorentzian` and `TruthMines.Core.Analysis.HyperbolicPDE` (following [TruthMines/Core/README.md](README.md))
- **Unblocks:** 4D Vacuum Weak and Strong Cosmic Censorship, smooth ($C^\infty$) Black Hole Uniqueness / No-Hair Conjecture (including extremal/degenerate horizons), and BKL cosmological singularity analysis.
- **Required integration:** Build directly on Mathlib's smooth manifold, tensor, and measure/Sobolev foundations (avoiding 1D/toy coordinate-only proxies or unproved PDE/maximality black boxes).
- **Target classical theorems (staged PRs; module layout, ordering, and proof design left to contributors):**
  1. **4D Lorentzian geometry & Bianchi / Bel–Robinson theory:** Smooth 4-manifolds with signature $(-,+,+,+)$ Lorentzian metrics, Levi-Civita connection, Riemann/Ricci/Weyl curvature, Killing vector fields and coordinate-chart component bridges, contracted and commuted vacuum Bianchi identities, causal structure / globally hyperbolic developments, and Bel–Robinson stress-energy conservation and positivity.
  2. **Hyperbolic PDE energy estimates & local well-posedness:** Energy, multiplier/Carleman, and Sobolev/trace estimates for linear and quasilinear wave equations on Lorentzian domains, and unconditional local existence and uniqueness of smooth solutions to quasilinear wave systems.
  3. **Maximal globally hyperbolic Einstein vacuum developments:** Wave-gauge constraint propagation and the Choquet-Bruhat–Geroch local existence and maximal globally hyperbolic development theorem for the 4D vacuum Einstein equations.
  4. **Stationary axisymmetric reduction & Mazur uniqueness:** Stationary axisymmetric 4D vacuum Weyl–Papapetrou–Ernst reduction (consolidating reusable local Ricci-reduction components from `TruthMines/BlackHoleUniqueness` where appropriate), the hyperbolic-plane $\mathbb{H}^2$ harmonic-map Mazur divergence identity, and the classical Robinson–Carter–Bunting boundary-value uniqueness theorems.

### 4. Complex Geometry, Abelian Varieties & Hodge Theory (`hodge-abelian-geometry`)

- **Namespace:** `TruthMines.Core.Geometry.Hodge` (following [TruthMines/Core/README.md](README.md))
- **Unblocks:** Rational Hodge Conjecture (including quartic-CM Weil classes, abelian varieties, K3 self-powers, and Markman semiregularity routes) and Grothendieck's Standard Conjectures.
- **Required integration:** Build directly on Mathlib's complex manifold, exterior-algebra, algebraic-cycle (`Mathlib.AlgebraicGeometry.AlgebraicCycle`), and sheaf/cohomology foundations. Do not substitute finite-dimensional exterior-algebra proxies for sheaf cohomology, derived categories, or Fourier–Mukai transforms; any algebraic HKR contraction layer must connect cleanly to canonical `ExteriorAlgebra` models rather than creating parallel definitions.
- **Target classical theorems (staged PRs; module layout, ordering, and proof design left to contributors):**
  1. **Complex tori, $(p, q)$-Hodge decomposition & Riemann bilinear relations:** Complex tori $V / \Lambda$, $(p, q)$-Hodge decomposition on cohomology, Riemann bilinear relations and polarizations, Appell–Humbert theorem (line bundles and Néron–Severi group), and Lefschetz $(1, 1)$ theorem on complex tori / abelian varieties.
  2. **Hard Lefschetz, Hodge–Riemann relations & Chern character:** Primitive decomposition, Hard Lefschetz theorem, Hodge–Riemann bilinear relations on polarized abelian varieties / Kähler manifolds, and the Chern character ring homomorphism with multiplicativity and compatibility with cohomology classes.
  3. **HKR isomorphism, Hochschild contraction & Fourier–Mukai transform:** Genuine Hochschild–Kostant–Rosenberg isomorphism and Hochschild contraction action on Dolbeault/Hodge cohomology, and the classical Mukai theorem for the Poincaré-bundle Fourier–Mukai equivalence between $D^b(A)$ and $D^b(\hat{A})$.

### 5. Compact Lie Harmonic Analysis, Lattice Gauge Theory & Osterwalder–Schrader QFT (`yang-mills-gauge-qft`)

- **Namespace:** `TruthMines.Core.MeasureTheory.GaugeTheory` and `TruthMines.Core.OperatorTheory.OsterwalderSchrader` (following [TruthMines/Core/README.md](README.md))
- **Unblocks:** 4D $\mathrm{SU}(N)$ Yang–Mills Existence and Mass Gap and 4D pure Yang–Mills quark confinement (Wilson-loop area law / positive string tension).
- **Required integration:** **Do not re-implement $\mathrm{SU}(N)$ Haar measure, 4D Wilson lattice gauge measures, or site/link Osterwalder–Seiler reflection positivity from scratch.** Consolidate and build directly on the existing formalizations already on `main` in `TruthMines/YangMills4DPlaquetteCorrelationLength` and `TruthMines/YangMills4DSU3Griffiths` (moving shared definitions into `Core` via Consolidation PRs first) together with `TruthMines.Core.MeasureTheory.OrthogonalHaar` and `TruthMines.Core.LinearAlgebra.Unitary`.
- **Target classical theorems (staged PRs; module layout, ordering, and proof design left to contributors):**
  1. **Compact Lie group harmonic analysis (Peter–Weyl):** Irreducible unitary representations of compact Lie groups (including $\mathrm{SU}(N)$), Schur orthogonality, character orthogonality, and the Peter–Weyl $L^2$ decomposition theorem over Haar measure.
  2. **Osterwalder–Schrader reflection positivity, transfer matrix & spectral gap:** Construction of the OS physical Hilbert space and self-adjoint contraction transfer semigroup from reflection-positive lattice/Euclidean measures, spectral-gap characterization via exponential correlator decay, and the classical Osterwalder–Schrader reconstruction theorem (Euclidean reflection-positive Schwinger distributions to relativistic Hilbert-space / Wightman data).
  3. **Gauge fixing & non-perturbative renormalization tools:** Classical maximal-tree / axial gauge-fixing equivalence on finite lattices, chessboard / Ginibre-type correlation inequalities, and rigorous multiscale block-spin / UV-stability estimates required for continuum limits.

### 6. Quantum Information, Strong Subadditivity & Many-Body Local Hamiltonians (`quantum-many-body-info`)

- **Namespace:** `TruthMines.Core.InformationTheory.Quantum` and `TruthMines.Core.OperatorTheory.ManyBody` (following [TruthMines/Core/README.md](README.md))
- **Unblocks:** Quantum PCP Conjecture, higher-dimensional ($d \ge 3$) gapped entanglement area law, qubit depolarizing channel capacity, multi-copy Bell nonlocality, and commuting local Hamiltonian complexity.
- **Required integration:** Build directly on `TruthMines.Core.LinearAlgebra.Unitary` (Hilbert–Schmidt inner product, Hermitian basis, smooth unitary curves), `TruthMines.Core.InformationTheory.FiniteEntropy`, and Mathlib's `Matrix.PosSemidef` / `Matrix.IsHermitian` / spectral theorem (avoiding standalone density-matrix or helper-lemma islands disconnected from existing `Core` linear-algebra and entropy modules).
- **Target classical theorems (staged PRs; module layout, ordering, and proof design left to contributors):**
  1. **Quantum channels & data processing:** Finite-dimensional density operators, partial trace, completely positive trace-preserving (CPTP) maps, the Choi–Kraus–Stinespring representation theorem, and contractivity / data-processing monotonicity of trace distance and Uhlmann fidelity.
  2. **Lieb concavity & strong subadditivity of von Neumann entropy:** Operator monotonicity / concavity (Löwner–Heinz / Lieb's concavity theorem), strong subadditivity (SSA) of von Neumann entropy (Lieb–Ruskai), and monotonicity of quantum relative entropy (Uhlmann / Petz).
  3. **$k$-local Hamiltonian spectral & locality theorems:** Kitaev's circuit-to-Hamiltonian (history-state) construction and QMA-hardness reduction framework, the Detectability Lemma for frustration-free / gapped $k$-local Hamiltonians, and Lieb–Robinson locality bounds for finite-range lattice Hamiltonians.

### 7. Complexity Classes, Circuits & Lower-Bound Tools (`circuit-and-proof-complexity`)

- **Namespace:** `TruthMines.Core.Complexity` (following [TruthMines/Core/README.md](README.md))
- **Unblocks:** Circuit and proof-complexity lower bounds ($\mathrm{P}$ vs $\mathrm{NP}$, $\mathrm{NP} \not\subseteq \mathrm{P}/\mathrm{poly}$, $\mathrm{NEXP} \not\subseteq \mathrm{P}/\mathrm{poly}$, $\mathrm{AC}^0[m]$ / constant-depth circuit separations, and uniform polynomial-time reductions for Quantum PCP and probabilistic/interactive complexity classes).
- **Required integration:** Build directly on Mathlib's `Computability.TMComputable` / `Turing.TM2ComputableInPolyTime` and consolidate reusable finite-stack polynomial-time `TM2` primitives already on `main` in `TruthMines/PerfectCompletenessQPCP/PolyTimeUniformity.lean` (via Consolidation PRs rather than re-implementing polynomial-time machines from scratch), together with `TruthMines.Core.Probability.ProbabilisticPolynomials` and `TruthMines.Core.Algebra.Polynomial.Circuit` where relevant.
- **Target classical theorems (staged PRs; module layout, ordering, and proof design left to contributors):**
  1. **Uniform polynomial-time computation & Cook–Levin:** Composable finite-alphabet / finite-stack polynomial-time Turing machines (`P`, `NP`, `BPP`, `NEXP`), polynomial-time reductions, and the Cook–Levin theorem (Boolean circuit / SAT completeness for `NP`).
  2. **Non-uniform Boolean & arithmetic circuits:** Standard definitions of Boolean and arithmetic circuits (`P/poly`, `AC^0`, `AC^0[m]`), uniform-to-circuit simulation (`P ⊆ P/poly`), and classical circuit-size / depth normal forms.
  3. **Classical circuit lower-bound theorems:** Håstad's Switching Lemma (and `PARITY ∉ AC^0`) and the Razborov–Smolensky polynomial-approximation lower bound for `AC^0[p]`.
