# Maintainer-Approved Core Foundation Tracks

This file is the canonical registry of active maintainer-approved foundation tracks under `TruthMines/Core/` (see [AGENTS.md](../../AGENTS.md) and [REVIEW.md](../../REVIEW.md)). Edits to this file require maintainer review.

This is an active permit list, not a backlog or catalog: remove a track once it is completed or retired (completed modules are cataloged in [TruthMines/Core/README.md](README.md), and git history preserves past tracks).

A foundation PR must:
- reference an active track listed below on `main`,
- follow [TruthMines/Core/README.md](README.md) conventions (`module`, narrow `public import`, `@[expose] public section`, no upward imports),
- connect directly to existing `TruthMines/Core/` definitions rather than introducing parallel proxies, and
- unconditionally prove at least one substantive established theorem from the standard literature for its track (standard Lean kernel axioms only, zero `sorry`).

For a new track's first PR, opening a Draft PR with the core types and downstream interface signatures is encouraged before heavy proof work.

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
  1. **4D Lorentzian geometry & Bianchi / Bel–Robinson theory:** Smooth 4-manifolds with signature $(-,+,+,+)$ Lorentzian metrics, Levi-Civita connection, Riemann/Ricci/Weyl curvature, contracted and commuted vacuum Bianchi identities, causal structure / globally hyperbolic developments, and Bel–Robinson stress-energy conservation and positivity.
  2. **Hyperbolic PDE energy estimates & local well-posedness:** Energy, multiplier/Carleman, and Sobolev/trace estimates for linear and quasilinear wave equations on Lorentzian domains, and unconditional local existence and uniqueness of smooth solutions to quasilinear wave systems.
  3. **Maximal globally hyperbolic Einstein vacuum developments:** Wave-gauge constraint propagation and the Choquet-Bruhat–Geroch local existence and maximal globally hyperbolic development theorem for the 4D vacuum Einstein equations.
