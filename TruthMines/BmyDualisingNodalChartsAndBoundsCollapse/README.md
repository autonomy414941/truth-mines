# Complete-Intersection Dualising/Nodal Charts and Scheme-Level Bogomolov–Miyaoka–Yau Reductions

Pure-kernel Lean 4 (`v4.35.0`) formalization of complete-intersection dualising Jacobian derivations, `NodeRing` unramified chart witnesses, all-characteristic cusp separation obstructions, and unconditional scheme-theoretic sub-clause settlements and top-level clause collapses for Levent Alpöge's `BogomolovMiyaokaYau.lean` (December 7, 2026 41-statement archive: `http://alpo.ge/statements_only.tar.gz`, mirror `https://huggingface.co/datasets/nielsr/alpoge-lean-statements`).

Whereas `TruthMines/ParshinBmySlopesAndWedgeDeterminants/` analyzed the standalone real function `rho`, free-module exterior-power `wedgeIndex`, and abstract measure `wedgeNorm`, this package formalizes the untouched differential-algebraic chart definitions (`jacobianWith`, `IsDualising`, `IsNodal`, `PlaneRing`, `NodeRing`) and full `Scheme.{0}` hierarchy (`SmoothCurve`, `IsChart`, `IsModel`, `IsGenerator`, `IsStable`, `GlobalSections`, `IsNode`, `IsThick`, `Node`, `nu`, `tau`, `SectionIdentities`, `NodeIdentities`, `RankEq`, `BoundsWith`, `ComputableBounds`, `Statement`).

## Main Verified Results

### 1. `DualisingJacobianAndNodalChartBarriers.lean`
- **Universal complete-intersection Jacobian derivation & presentation uniqueness**:
  `alpogeJacobianDerivation`, `alpogeJacobianWith_relation_eq_zero`, `alpogeJacobianWith_mem_ideal_span`, `presentationDualisingDerivation`, `alpogeIsDualising_presentationDualisingDerivation`, and `existsUnique_derivation_of_presentation` prove that `p ↦ alpogeJacobianWith f p` is an `A`-derivation stabilizing `Ideal.span (Set.range f)`, and that every `P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)` induces a unique `A`-derivation on `B` satisfying `P`'s Jacobian formula.
- **Unconditional `IsDualising ∧ IsNodal` witness on every `NodeRing b`**:
  `nodeRing_isDualising_and_isNodal` constructs `nodeRingDualisingDerivation b` (`X̄₀ ↦ X̄₀`, `X̄₁ ↦ -X̄₁`) on `AlpogeNodeRing b = A[X₀, X₁] / (X₀ X₁ - b)` and proves both `AlpogeIsDualising` and `AlpogeIsNodal` unconditionally over **every** commutative ring `A` and **every** `b : A`.
- **All-characteristic cusp barrier & independence of `IsDualising` and `IsNodal`**:
  `not_alpogeIsNodal_smul_cuspDualisingDerivation` proves over **every** nontrivial commutative ring `k` and for **every** multiplier `c : AlpogeCuspRing k` that `¬ AlpogeIsNodal (c • cuspDualisingDerivation k)` on `AlpogeCuspRing k = k[X₀, X₁] / (X₀² - X₁³)` via two distinct square-zero lifts into `DualNumber k` agreeing modulo `(ε)`. Conversely, `alpogeIsNodal_cuspEulerDerivation` proves that whenever `IsUnit (6 : k)`, the weighted `(3, 2)` Euler derivation `3 X₀ ∂₀ + 2 X₁ ∂₁` on `AlpogeCuspRing k` **does** satisfy `AlpogeIsNodal`, establishing `cuspRing_separates_isDualising_and_isNodal`.

### 2. `ParshinBoundsCollapseAndSectionAlgebra.lean`
- **Unconditional nodal thickness positivity & unit exclusion**:
  `alpogeBmyIsNode_mem_base_ideal`, `not_alpogeBmyIsNode_of_isUnit`, `alpogeBmyIsThick_pos`, and `alpogeBmyNodeIdentities_iff_without_pos` prove `AlpogeBmyIsNode f y b → b ∈ (f y).asIdeal`, refute `AlpogeBmyIsNode f y b` for every unit `b` (including `m = 0` where `π⁰ = 1`), settle `AlpogeBmyIsThick f P y m → 0 < m` unconditionally, and eliminate `0 < m` from `NodeIdentities` without weakening (`↔`).
- **Unconditional settlement of Clause 2 of `SectionIdentities` & forward local patching**:
  `alpogeBmyGlobalSections_mem_iff_forall_isGenerator` uses the pullback square `IsModel.fibre` to transport `(𝓞 E)`-scalars into `Γ(𝒳, U)`, settling Clause 2 of `SectionIdentities` unconditionally for every `AlpogeBmyIsModel C f i` and every `m : ℕ`, deducing the forward (`→`) direction of Clause 3 from Clause 1 (`alpogeBmyGlobalSections_local_witness_of_chart_uniqueness`), and collapsing `SectionIdentities` from 5 clauses to 4 (`alpogeBmySectionIdentities_iff_four_clauses`).
- **Tensor-power persistence & genus-`1` elliptic obstruction to `RankEq`**:
  `alpogeBmyPower_ne_zero`, `alpogeBmyGlobalSections_power_mem`, and `genus_one_obstruction_to_bmyRankEq` prove that any non-zero global `1`-form on an integral nodal model induces a non-zero `m`-th tensor power in `GlobalSections C' f i m`, forcing `1 ≤ finrank (𝓞 E) (GlobalSections C' f i m)` whenever `Module.Finite (𝓞 E) (GlobalSections C' f i m)` and `finrank (𝓞 E) (GlobalSections C' f i 1) = 1` (`g = 1`), refuting `(2m - 1)(1 - 1) = 0` for all `m ≥ 2`.
- **Unconditional scheme-level 5-to-3 collapse of `BoundsWith` / `ComputableBounds` and master reduction**:
  `alpogeBmyTau_bounds`, `alpogeBmyTau_le_min_toNat_of_nu_ne_zero`, `alpogeBmyBoundsWith_iff_three_clauses`, `alpogeBmyComputableBounds_iff_tauOnly`, and `alpogeBmyStatement_iff_reduced` prove on the full `Scheme.{0}` objects (without assuming `NodeIdentities`) that the two sharp Zhang–BMY `tau`-bounds unconditionally imply both classical Parshin `nu`-bounds for all `2 ≤ g`, `0 ≤ ε`, `A : ℝ`.

### 3. `Questions.lean`
Registers three settled `@[open_question]` suites and the reduced open conjecture `AlpogeBmyReducedConjecture`.
