module

public import TruthMines.YangMills4DMassGap.PositiveLyapunovAndArbitraryDensityPatchShellBridge

/-!
# Non-Perturbative 4D-to-3D Block-Boundary Interface Reduction, Single-Vertex Star Gauge Absorption, `O(b³)` Surface-Area Scaling, and Compact `SU(N)` Finite-Anchor Interface Enclosure for `(J)`

Advances the sweep-free overlapping-block Joint Patch-Shell coercivity route (`(J)`) toward the
4D `SU(N)` Yang–Mills mass gap by eliminating all continuous 4D bulk block-interior degrees of
freedom at **every** coupling `β ∈ ℝ`, establishing local single-site star gauge absorption inside
overlapping blocks, proving strict `O(b³)` 3D surface-area scaling for the retained block-boundary
interface, constructing unconditional finite `(h / 2)`-anchor dictionaries and continuous
`SU(N)`-convex-hull partition-of-unity interpolants on `SUN N`, and transferring boundary-reduced
`(J)` from concrete finite-anchor + degree-`m` Taylor 3D-interface models directly into the
unified `(J) + (U)` continuum Osterwalder–Schrader mass-gap bridge:

1. **Exact Non-Perturbative 4D-to-3D Block-Boundary Interface & Global 3D-Skeleton Reduction at
   All `β ∈ ℝ`** (`linkBlockMask`, `retainedBoundaryLinks`, `discardedInteriorLinks`,
   `patchRetainedBoundaryLinks`, `patchDiscardedInteriorLinks`, `interiorMaskCell`,
   `regionGibbsProject_patchDiscardedInteriorLinks_comm_block`,
   `patchShell_coercivity_of_blockProject_eq_zero`,
   `HasBoundaryReducedJointPatchShellCoercivity`, `hasJointPatchShellCoercivity_iff_boundaryReduced`,
   `auxBlockHamiltonian_dirichlet_ge_of_globalSkeletonSqGe`,
   `hasCenteredGaugeInvariantSlabCovarianceDecay_of_boundaryReducedJointPatchShell`):
   - Partitions `patchShellLinks L k z` into `patchRetainedBoundaryLinks L k z` (links sharing a
     plaquette with a link of distinct overlapping-block membership mask) and
     `patchDiscardedInteriorLinks L k z` (4D bulk links whose plaquette neighborhood has constant
     block-membership mask), decomposing the latter into mutually plaquette-disjoint cells
     `interiorMaskCell L k M`;
   - Proves exact Fubini commutation `[P_{D(R_z)}, P_{B_i}] = 0` and `[P_{D(R_z)}, Q_{B_i}] = 0`
     across **all** `β ∈ ℝ`, automatic discarded-sector coercivity for all `θ ≤ 66 / 1000`
     (`w(5) + 1 / 1000 = 66 / 1000 > 57 / 1000`), and the exact non-perturbative equivalence
     `HasJointPatchShellCoercivity N L k β θ ↔ HasBoundaryReducedJointPatchShellCoercivity N L k β θ`
     for all `β ∈ ℝ` and `θ ≤ 66 / 1000`.

2. **Single-Vertex Star Gauge Projection `G_y` & Pure-Gauge Fluctuation Annihilation Inside
   Overlapping Blocks** (`siteIncidentLinks`, `card_siteIncidentLinks_le_eight`, `singleSiteGauge`,
   `regionGibbsProject_comp_gaugeTransform`, `vertexStarGaugeProject`,
   `vertexStarGaugeProject_eq_self_of_gaugeInvariant`,
   `regionGibbsProject_comp_vertexStarGaugeProject`,
   `regionGibbsProject_pureGaugeStarFluctuation_eq_zero`):
   - Proves unconditional local gauge equivariance `(P_S (f ∘ γ))(U) = (P_S f)(γ · U)` for
     arbitrary observables `f`, constructs the Haar-averaged single-site star gauge projection
     `G_y = vertexStarGaugeProject y`, and proves `P_S (G_y f) = P_S f` and `P_S (f - G_y f) = 0`
     for every coupling `β ∈ ℝ` whenever the `≤ 8` links `siteIncidentLinks y` lie inside `S`.

3. **Strict `O(b³)` 3D Surface-Area Cardinality Bound on `patchRetainedBoundaryLinks`**
   (`card_patchRetainedBoundaryLinks_le_cubic`,
   `card_patchRetainedBoundaryLinks_canonical_le_cubic`):
   - Proves that every link in `patchRetainedBoundaryLinks L k z` lies in an `O(1 / b)` normalized
     range-distance boundary shell `(9 / 10 - 4 / b, 9 / 10 + 4 / b]` of at least one overlapping
     block `B_j` (`gridRangeDist (j - z) ≤ 7`), pinning at least one spacetime axis to `≤ 9`
     integer sites per target while the remaining `3` axes span `O(b)` sites, yielding the
     4D-volume-independent `O(b³)` surface-area ceiling
     `(patchRetainedBoundaryLinks L k z).card ≤ 255982518000 * b ^ 3` on every canonical 4D torus
     `L ν ≥ 40 * b` (`b ≥ 24`), strictly smaller in scaling than the `O(b⁴)` 4D bulk patch volume.

4. **Compact `SU(N)` Finite-Anchor Partition-of-Unity Matrix Interpolation, `O(β N b³ h)`
   Retained-Interface Taylor Enclosure, and Boundary-Reduced Continuum OS Mass-Gap Bridge**
   (`exists_finiteSUNAnchorNet`, `canonicalFiniteSUNAnchorNet`, `InSUNConvexHull`,
   `anchorInterpMatrix`, `anchorInterpMatrix_sub_entry_le`,
   `abs_re_trace_matrixPlaquetteHolonomy_sub_le`, `posTaylorAnchorInterfaceWeight`,
   `boltzmannWeight_posTaylorAnchorInterfaceWeight_splice_sandwich`,
   `HasWeightedBoundaryReducedJointPatchShellCoercivity`,
   `hasJointPatchShellCoercivity_of_weightedBoundaryReducedEnclosure`,
   `hasJointPatchShellCoercivity_of_finiteAnchorInterfaceTaylorModel`,
   `hasJointPatchShellCoercivity_of_canonicalAnchorInterfaceTaylorModel`,
   `exists_continuum_osQuotient_massGap_of_finiteAnchorInterface_and_openBoxSmoothedRank`):
   - Proves unconditional existence of finite `(h / 2)`-anchor dictionaries `𝒜 : Finset (SUN N)`
     for every `h > 0` by compactness of `SUN N`, constructs the continuous `SU(N)`-convex-hull
     partition-of-unity matrix interpolant `anchorInterpMatrix 𝒜 h : SUN N → Matrix (Fin N) (Fin N) ℂ`
     with entrywise approximation error `≤ h`, applies it **only** to the `O(b³)` retained 3D
     interface links while keeping exact continuous `SU(N)` matrices (zero discretization error and
     degree-`≤ 4 m` polynomial dependence) on all `O(b⁴)` discarded 4D bulk interior links, and
     transfers boundary-reduced `(J)` directly to full continuous 4D `SU(N)`
     `HasJointPatchShellCoercivity` and the continuum OS mass-gap bridge without any existential
     map assumption.
-/

@[expose] public section

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix Topology

/-! ## Section 1: Exact Non-Perturbative 4D-to-3D Block-Boundary Interface & Global 3D-Skeleton
Reduction for `(J)` at All Couplings `β ∈ ℝ` -/

theorem rad6WeightY_le_rad6WeightW (d : ℕ) : rad6WeightY d ≤ rad6WeightW d := by
  match d with
  | 0 => norm_num [rad6WeightY, rad6WeightW, rad6WeightYInt, rad6WeightWInt]
  | 1 => norm_num [rad6WeightY, rad6WeightW, rad6WeightYInt, rad6WeightWInt]
  | 2 => norm_num [rad6WeightY, rad6WeightW, rad6WeightYInt, rad6WeightWInt]
  | 3 => norm_num [rad6WeightY, rad6WeightW, rad6WeightYInt, rad6WeightWInt]
  | 4 => norm_num [rad6WeightY, rad6WeightW, rad6WeightYInt, rad6WeightWInt]
  | 5 => norm_num [rad6WeightY, rad6WeightW, rad6WeightYInt, rad6WeightWInt]
  | _ + 6 => norm_num [rad6WeightY, rad6WeightW, rad6WeightYInt, rad6WeightWInt]

theorem patchQuadY_le_patchQuadX {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (g : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    patchQuadY L k β z g U ≤ patchQuadX L k β z g U := by
  unfold patchQuadY patchQuadX
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (rad6WeightY_le_rad6WeightW _) (sq_nonneg _)

theorem patchQuadX_nonneg {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (g : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    0 ≤ patchQuadX L k β z g U :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)

theorem patchQuadY_nonneg {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (g : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    0 ≤ patchQuadY L k β z g U :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)

theorem patchShellMixedQuad_nonneg {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (g : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    0 ≤ patchShellMixedQuad L k β z g U :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg
        (by
          by_cases h : gridRangeDist (j - z) = 6
          · simp [h, rad6WeightY_nonneg]
          · simp [h])
        (sq_nonneg _)

theorem regionGibbsProject_pythagoras_of_subset
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {D R : Finset (Link4D L)} (hsub : D ⊆ R) (β : ℝ)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    regionGibbsProject R β (fun U' => (F U') ^ 2) U =
      regionGibbsProject R β (fun U' => (regionGibbsProject D β F U') ^ 2) U +
        regionGibbsProject R β (fun U' => (regionGibbsResidual D β F U') ^ 2) U := by
  have hPF : Continuous (regionGibbsProject D β F) := continuous_regionGibbsProject D β hF
  have hQF : Continuous (regionGibbsResidual D β F) := continuous_regionGibbsResidual D β hF
  have hexp :
      (fun U' => (F U') ^ 2) =
        fun U' => ((regionGibbsProject D β F U') ^ 2 + (regionGibbsResidual D β F U') ^ 2) +
          2 * (regionGibbsResidual D β F U' * regionGibbsProject D β F U') := by
    funext U'
    unfold regionGibbsResidual
    ring
  have horth :
      regionGibbsProject R β
        (fun U' => regionGibbsResidual D β F U' * regionGibbsProject D β F U') U = 0 := by
    rw [regionGibbsProject_mul_residual_of_subset hsub β hF hPF U]
    simp_rw [regionGibbsResidual_project_eq_zero, mul_zero]
    exact regionGibbsProject_const R β 0 U
  rw [hexp,
    regionGibbsProject_add R β
      (f := fun U' => (regionGibbsProject D β F U') ^ 2 + (regionGibbsResidual D β F U') ^ 2)
      (g := fun U' => 2 * (regionGibbsResidual D β F U' * regionGibbsProject D β F U'))
      ((hPF.pow 2).add (hQF.pow 2)) (continuous_const.mul (hQF.mul hPF)) U,
    regionGibbsProject_add R β
      (f := fun U' => (regionGibbsProject D β F U') ^ 2)
      (g := fun U' => (regionGibbsResidual D β F U') ^ 2)
      (hPF.pow 2) (hQF.pow 2) U,
    regionGibbsProject_const_mul R β 2
      (fun U' => regionGibbsResidual D β F U' * regionGibbsProject D β F U') U,
    horth, mul_zero, add_zero]

private theorem continuous_const_mul_fn {X : Type*} [TopologicalSpace X] (c : ℝ)
    {f : X → ℝ} (hf : Continuous f) : Continuous (fun x => c * f x) :=
  continuous_const.mul hf


noncomputable def linkBlockMask (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (e : Link4D L) : Finset (BlockGrid4D k) := by
  classical
  exact Finset.univ.filter fun i : BlockGrid4D k => e ∈ overlapBlockLinks L k i

theorem mem_linkBlockMask_iff {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {e : Link4D L} {i : BlockGrid4D k} :
    i ∈ linkBlockMask L k e ↔ e ∈ overlapBlockLinks L k i := by
  classical
  simp [linkBlockMask]

/-- Two 4D links are plaquette neighbors if they belong to a common unit plaquette `p`. -/
def ArePlaquetteNeighbors {L : Fin 4 → ℕ} (e₁ e₂ : Link4D L) : Prop :=
  ∃ p : Plaquette4D L, e₁ ∈ plaquetteLinks p ∧ e₂ ∈ plaquetteLinks p

theorem ArePlaquetteNeighbors.symm {L : Fin 4 → ℕ} {e₁ e₂ : Link4D L}
    (h : ArePlaquetteNeighbors e₁ e₂) : ArePlaquetteNeighbors e₂ e₁ := by
  rcases h with ⟨p, h₁, h₂⟩
  exact ⟨p, h₂, h₁⟩

/-- Retained 3D block-boundary interface links (`164553Z` §2):
`E = {e : ∃ e' neighboring e with I(e') ⊈ I(e)}`. -/
noncomputable def retainedBoundaryLinks (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] :
    Finset (Link4D L) := by
  classical
  exact Finset.univ.filter fun e : Link4D L =>
    ∃ e' : Link4D L, ArePlaquetteNeighbors e e' ∧ ¬(linkBlockMask L k e' ⊆ linkBlockMask L k e)

/-- Discarded 4D bulk block-interior links `D = Eᶜ = {e : ∀ e' neighboring e, I(e') ⊆ I(e)}`. -/
noncomputable def discardedInteriorLinks (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] :
    Finset (Link4D L) := by
  classical
  exact Finset.univ \ retainedBoundaryLinks L k

theorem mem_discardedInteriorLinks_iff {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {e : Link4D L} :
    e ∈ discardedInteriorLinks L k ↔
      ∀ e' : Link4D L, ArePlaquetteNeighbors e e' →
        linkBlockMask L k e' ⊆ linkBlockMask L k e := by
  classical
  simp only [discardedInteriorLinks, retainedBoundaryLinks, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_filter, true_and, not_exists, not_and, not_not]

/-- Retained 3D block-boundary interface links inside the `9,031`-block radius-6 patch+shell `R_z`. -/
noncomputable def patchRetainedBoundaryLinks (L k : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) : Finset (Link4D L) := by
  classical
  exact retainedBoundaryLinks L k ∩ patchShellLinks L k z

/-- Discarded 4D bulk interior links inside the `9,031`-block radius-6 patch+shell `R_z`. -/
noncomputable def patchDiscardedInteriorLinks (L k : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) : Finset (Link4D L) := by
  classical
  exact discardedInteriorLinks L k ∩ patchShellLinks L k z

theorem patchShellLinks_eq_retained_union_discarded (L k : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) :
    patchShellLinks L k z =
      patchRetainedBoundaryLinks L k z ∪ patchDiscardedInteriorLinks L k z := by
  classical
  ext e
  simp only [patchRetainedBoundaryLinks, patchDiscardedInteriorLinks, discardedInteriorLinks,
    Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- Discarded 4D bulk-interior cell `D_C = {e ∈ D : I(e) = C}` indexed by its exact block-membership
mask `C ⊆ BlockGrid4D k`. -/
noncomputable def interiorMaskCell (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) : Finset (Link4D L) := by
  classical
  exact (discardedInteriorLinks L k).filter fun e => linkBlockMask L k e = C

theorem interiorMaskCell_subset_overlapBlockLinks
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {C : Finset (BlockGrid4D k)} {i : BlockGrid4D k} (hi : i ∈ C) :
    interiorMaskCell L k C ⊆ overlapBlockLinks L k i := by
  classical
  intro e he
  have hmask : linkBlockMask L k e = C := (Finset.mem_filter.mp he).2
  rw [← hmask] at hi
  exact mem_linkBlockMask_iff.mp hi

theorem arePlaquetteDisjoint_interiorMaskCell_overlapBlockLinks_of_not_mem
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {C : Finset (BlockGrid4D k)} {i : BlockGrid4D k} (hi : i ∉ C) :
    ArePlaquetteDisjoint (interiorMaskCell L k C) (overlapBlockLinks L k i) := by
  classical
  intro p ⟨⟨e₁, he₁p, he₁C⟩, ⟨e₂, he₂p, he₂B⟩⟩
  rcases Finset.mem_filter.mp he₁C with ⟨he₁D, hmask₁⟩
  have hsub := (mem_discardedInteriorLinks_iff.mp he₁D) e₂ ⟨p, he₁p, he₂p⟩
  rw [hmask₁] at hsub
  exact hi (hsub (mem_linkBlockMask_iff.mpr he₂B))

theorem arePlaquetteDisjoint_interiorMaskCell_of_ne
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {C₁ C₂ : Finset (BlockGrid4D k)} (hne : C₁ ≠ C₂) :
    ArePlaquetteDisjoint (interiorMaskCell L k C₁) (interiorMaskCell L k C₂) := by
  classical
  intro p ⟨⟨e₁, he₁p, he₁C⟩, ⟨e₂, he₂p, he₂C⟩⟩
  rcases Finset.mem_filter.mp he₁C with ⟨he₁D, hmask₁⟩
  rcases Finset.mem_filter.mp he₂C with ⟨he₂D, hmask₂⟩
  have h12 := (mem_discardedInteriorLinks_iff.mp he₁D) e₂ ⟨p, he₁p, he₂p⟩
  have h21 := (mem_discardedInteriorLinks_iff.mp he₂D) e₁ ⟨p, he₂p, he₁p⟩
  rw [hmask₁, hmask₂] at h12 h21
  exact hne (Finset.Subset.antisymm h21 h12)

/-- **All-Coupling Exact Commutation `[P_{D_C}^β, P_{B_i}^β] = 0`**: -/
theorem regionGibbsProject_interiorMaskCell_comm_block
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) (i : BlockGrid4D k) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject (interiorMaskCell L k C) β
        (regionGibbsProject (overlapBlockLinks L k i) β f) U =
      regionGibbsProject (overlapBlockLinks L k i) β
        (regionGibbsProject (interiorMaskCell L k C) β f) U := by
  classical
  by_cases hi : i ∈ C
  · have hsub := interiorMaskCell_subset_overlapBlockLinks (L := L) hi
    rw [regionGibbsProject_subset_left hsub β f U,
      regionGibbsProject_subset_right hsub β hf U]
  · exact regionGibbsProject_comm_of_plaquetteDisjoint
      (arePlaquetteDisjoint_interiorMaskCell_overlapBlockLinks_of_not_mem hi) β hf U

theorem regionGibbsProject_interiorMaskCell_comm_blockResidual
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) (i : BlockGrid4D k) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject (interiorMaskCell L k C) β
        (regionGibbsResidual (overlapBlockLinks L k i) β f) U =
      regionGibbsResidual (overlapBlockLinks L k i) β
        (regionGibbsProject (interiorMaskCell L k C) β f) U := by
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub (interiorMaskCell L k C) β hf
      (continuous_regionGibbsProject _ β hf) U,
    regionGibbsProject_interiorMaskCell_comm_block C i β hf U]

theorem regionGibbsResidual_interiorMaskCell_comm_blockResidual
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) (i : BlockGrid4D k) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsResidual (interiorMaskCell L k C) β
        (regionGibbsResidual (overlapBlockLinks L k i) β f) U =
      regionGibbsResidual (overlapBlockLinks L k i) β
        (regionGibbsResidual (interiorMaskCell L k C) β f) U := by
  have h1 := regionGibbsProject_interiorMaskCell_comm_blockResidual C i β hf U
  unfold regionGibbsResidual at h1 ⊢
  rw [regionGibbsProject_sub (overlapBlockLinks L k i) β hf
    (continuous_regionGibbsProject _ β hf) U]
  linarith

theorem regionGibbsProject_block_residual_interiorMaskCell_eq_zero
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {C : Finset (BlockGrid4D k)} {i : BlockGrid4D k} (hi : i ∈ C) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject (overlapBlockLinks L k i) β
      (regionGibbsResidual (interiorMaskCell L k C) β f) U = 0 := by
  have hsub := interiorMaskCell_subset_overlapBlockLinks (L := L) hi
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub (overlapBlockLinks L k i) β hf
      (continuous_regionGibbsProject _ β hf) U,
    regionGibbsProject_subset_right hsub β hf U, sub_self]

theorem regionGibbsProject_interiorMaskCell_comm
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C₁ C₂ : Finset (BlockGrid4D k)) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject (interiorMaskCell L k C₁) β
        (regionGibbsProject (interiorMaskCell L k C₂) β f) U =
      regionGibbsProject (interiorMaskCell L k C₂) β
        (regionGibbsProject (interiorMaskCell L k C₁) β f) U := by
  classical
  by_cases h : C₁ = C₂
  · subst h; rfl
  · exact regionGibbsProject_comm_of_plaquetteDisjoint
      (arePlaquetteDisjoint_interiorMaskCell_of_ne h) β hf U

/-- Iterated composition of commuting interior-cell conditional expectations across a list of masks. -/
noncomputable def foldMaskCells (N : ℕ) {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (l : List (Finset (BlockGrid4D k))) (f : GaugeConfig N L → ℝ) :
    GaugeConfig N L → ℝ :=
  l.foldr (fun C g => regionGibbsProject (interiorMaskCell L k C) β g) f

theorem foldMaskCells_nil {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (f : GaugeConfig N L → ℝ) :
    foldMaskCells N (L := L) (k := k) β [] f = f := rfl

theorem foldMaskCells_cons {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (C : Finset (BlockGrid4D k)) (rest : List (Finset (BlockGrid4D k)))
    (f : GaugeConfig N L → ℝ) :
    foldMaskCells N β (C :: rest) f =
      regionGibbsProject (interiorMaskCell L k C) β (foldMaskCells N β rest f) := rfl

theorem continuous_foldMaskCells {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (l : List (Finset (BlockGrid4D k))) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (foldMaskCells N β l f) := by
  induction l with
  | nil => exact hf
  | cons C rest ih => exact continuous_regionGibbsProject (interiorMaskCell L k C) β ih

theorem foldMaskCells_comm_cell {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (C₀ : Finset (BlockGrid4D k)) (l : List (Finset (BlockGrid4D k)))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject (interiorMaskCell L k C₀) β (foldMaskCells N β l f) U =
      foldMaskCells N β l (regionGibbsProject (interiorMaskCell L k C₀) β f) U := by
  induction l generalizing f U with
  | nil => rfl
  | cons C rest ih =>
      rw [foldMaskCells_cons, foldMaskCells_cons,
        regionGibbsProject_interiorMaskCell_comm C₀ C β
          (continuous_foldMaskCells β rest hf) U]
      have hfn :
          regionGibbsProject (interiorMaskCell L k C₀) β (foldMaskCells N β rest f) =
            foldMaskCells N β rest (regionGibbsProject (interiorMaskCell L k C₀) β f) :=
        funext (ih hf)
      rw [hfn]

theorem foldMaskCells_congr_outside {N : ℕ} {L k : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (l : List (Finset (BlockGrid4D k)))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, (∀ C ∈ l, e ∉ interiorMaskCell L k C) → U₁ e = U₂ e) :
    foldMaskCells N β l f U₁ = foldMaskCells N β l f U₂ := by
  classical
  induction l generalizing f U₁ U₂ with
  | nil =>
      have hU : U₁ = U₂ := funext fun e => heq e (by simp)
      rw [hU]
  | cons C rest ih =>
      let U_mid : GaugeConfig N L :=
        fun e => if e ∈ interiorMaskCell L k C then U₂ e else U₁ e
      have h1 : foldMaskCells N β (C :: rest) f U₁ = foldMaskCells N β (C :: rest) f U_mid := by
        rw [foldMaskCells_cons]
        exact regionGibbsProject_congr_compl (interiorMaskCell L k C) β
          (foldMaskCells N β rest f) (fun e he => by simp [U_mid, he])
      have hrew : ∀ U : GaugeConfig N L,
          foldMaskCells N β (C :: rest) f U =
            foldMaskCells N β rest (regionGibbsProject (interiorMaskCell L k C) β f) U :=
        fun U => foldMaskCells_comm_cell β C rest hf U
      have h2 :
          foldMaskCells N β rest (regionGibbsProject (interiorMaskCell L k C) β f) U_mid =
            foldMaskCells N β rest (regionGibbsProject (interiorMaskCell L k C) β f) U₂ := by
        refine ih (continuous_regionGibbsProject _ β hf) fun e he_rest => ?_
        dsimp only [U_mid]
        by_cases heC : e ∈ interiorMaskCell L k C
        · simp only [heC, ↓reduceIte]
        · simp only [heC, ↓reduceIte]
          exact heq e fun C' hC' => by
            rcases List.mem_cons.mp hC' with rfl | hmem
            · exact heC
            · exact he_rest C' hmem
      rw [h1, hrew U_mid, h2, ← hrew U₂]

/-- Masks `C ⊆ BlockGrid4D k` intersecting the `9,031`-block radius-6 patch+shell around `z`. -/
noncomputable def patchShellMaskSet (k : Fin 4 → ℕ) [∀ μ, NeZero (k μ)]
    (z : BlockGrid4D k) : Finset (Finset (BlockGrid4D k)) := by
  classical
  exact Finset.univ.filter fun C : Finset (BlockGrid4D k) =>
    ∃ u ∈ C, gridRangeDist (u - z) ≤ 6

theorem interiorMaskCell_subset_patchDiscardedInteriorLinks
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {z : BlockGrid4D k} {C : Finset (BlockGrid4D k)}
    (hC : C ∈ patchShellMaskSet k z) :
    interiorMaskCell L k C ⊆ patchDiscardedInteriorLinks L k z := by
  classical
  rcases (Finset.mem_filter.mp hC).2 with ⟨u, huC, hu6⟩
  intro e he
  rcases Finset.mem_filter.mp he with ⟨heD, _⟩
  have heB : e ∈ overlapBlockLinks L k u :=
    interiorMaskCell_subset_overlapBlockLinks (L := L) huC he
  exact Finset.mem_inter.mpr ⟨heD, subset_patchShellLinks hu6 heB⟩

theorem mem_patchDiscardedInteriorLinks_iff_exists_mask
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {z : BlockGrid4D k} {e : Link4D L} :
    e ∈ patchDiscardedInteriorLinks L k z ↔
      ∃ C ∈ patchShellMaskSet k z, e ∈ interiorMaskCell L k C := by
  classical
  constructor
  · intro he
    rcases Finset.mem_inter.mp he with ⟨heD, heR⟩
    unfold patchShellLinks at heR
    rcases Finset.mem_biUnion.mp heR with ⟨u, hu_filt, heBu⟩
    have hu6 : gridRangeDist (u - z) ≤ 6 := (Finset.mem_filter.mp hu_filt).2
    refine ⟨linkBlockMask L k e,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, mem_linkBlockMask_iff.mpr heBu, hu6⟩⟩,
      Finset.mem_filter.mpr ⟨heD, rfl⟩⟩
  · rintro ⟨C, hC, heC⟩
    exact interiorMaskCell_subset_patchDiscardedInteriorLinks hC heC

/-- **Exact Factorization of `P_{D_z}^β` into Commuting Cell Projections**: -/
theorem regionGibbsProject_patchDiscardedInteriorLinks_eq_foldMaskCells
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (U : GaugeConfig N L) :
    regionGibbsProject (patchDiscardedInteriorLinks L k z) β f U =
      foldMaskCells N β (patchShellMaskSet k z).toList f U := by
  classical
  let Dz := patchDiscardedInteriorLinks L k z
  let l := (patchShellMaskSet k z).toList
  have hconst :
      regionGibbsProject Dz β (foldMaskCells N β l f) U = foldMaskCells N β l f U := by
    refine regionGibbsProject_of_compl Dz β (fun U₁ U₂ heq => ?_) U
    refine foldMaskCells_congr_outside β l hf fun e he_out => heq e fun heDz => ?_
    rcases mem_patchDiscardedInteriorLinks_iff_exists_mask.mp heDz with ⟨C, hC, heC⟩
    exact he_out C (Finset.mem_toList.mpr hC) heC
  have habsorb : ∀ (l' : List (Finset (BlockGrid4D k))),
      (∀ C ∈ l', C ∈ patchShellMaskSet k z) →
      regionGibbsProject Dz β (foldMaskCells N β l' f) U =
        regionGibbsProject Dz β f U := by
    intro l' hl'
    induction l' with
    | nil => rfl
    | cons C rest ih =>
        have hC : C ∈ patchShellMaskSet k z := hl' C List.mem_cons_self
        have hsub : interiorMaskCell L k C ⊆ Dz :=
          interiorMaskCell_subset_patchDiscardedInteriorLinks hC
        rw [foldMaskCells_cons,
          regionGibbsProject_subset_right hsub β
            (continuous_foldMaskCells β rest hf) U]
        exact ih fun C' hC' => hl' C' (List.mem_cons_of_mem C hC')
  rw [← hconst]
  exact (habsorb l fun C hC => Finset.mem_toList.mp hC).symm

/-- **Exact Commutation `[P_{D_z}^β, P_{B_i}^β] = 0` at All Couplings `β ∈ ℝ`**: -/
theorem regionGibbsProject_patchDiscardedInteriorLinks_comm_block
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z i : BlockGrid4D k) {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (U : GaugeConfig N L) :
    regionGibbsProject (patchDiscardedInteriorLinks L k z) β
        (regionGibbsProject (overlapBlockLinks L k i) β f) U =
      regionGibbsProject (overlapBlockLinks L k i) β
        (regionGibbsProject (patchDiscardedInteriorLinks L k z) β f) U := by
  classical
  let l := (patchShellMaskSet k z).toList
  have hfn :
      regionGibbsProject (patchDiscardedInteriorLinks L k z) β f =
        foldMaskCells N β l f :=
    funext (regionGibbsProject_patchDiscardedInteriorLinks_eq_foldMaskCells β z hf)
  rw [regionGibbsProject_patchDiscardedInteriorLinks_eq_foldMaskCells β z
      (continuous_regionGibbsProject _ β hf) U,
    hfn]
  have hcomm : ∀ (l' : List (Finset (BlockGrid4D k))) (U' : GaugeConfig N L),
      foldMaskCells N β l' (regionGibbsProject (overlapBlockLinks L k i) β f) U' =
        regionGibbsProject (overlapBlockLinks L k i) β (foldMaskCells N β l' f) U' := by
    intro l'
    induction l' with
    | nil => intro U'; rfl
    | cons C rest ih =>
        intro U'
        rw [foldMaskCells_cons, foldMaskCells_cons]
        have hfn' :
            foldMaskCells N β rest (regionGibbsProject (overlapBlockLinks L k i) β f) =
              regionGibbsProject (overlapBlockLinks L k i) β (foldMaskCells N β rest f) :=
          funext ih
        rw [hfn', regionGibbsProject_interiorMaskCell_comm_block C i β
          (continuous_foldMaskCells β rest hf) U']
  exact hcomm l U

/-- Conditional Cauchy–Schwarz inequality `(P_S^β(a · b))² ≤ P_S^β(a²) · P_S^β(b²)`. -/
theorem sq_regionGibbsProject_mul_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {a b : GaugeConfig N L → ℝ}
    (ha : Continuous a) (hb : Continuous b) (U : GaugeConfig N L) :
    (regionGibbsProject S β (fun U' => a U' * b U') U) ^ 2 ≤
      regionGibbsProject S β (fun U' => (a U') ^ 2) U *
        regionGibbsProject S β (fun U' => (b U') ^ 2) U := by
  have hquad : ∀ t : ℝ,
      0 ≤ regionGibbsProject S β (fun U' => (a U') ^ 2) U +
        (2 * t) * regionGibbsProject S β (fun U' => a U' * b U') U +
        (t ^ 2) * regionGibbsProject S β (fun U' => (b U') ^ 2) U := by
    intro t
    have hnn : 0 ≤ regionGibbsProject S β (fun U' => (a U' + t * b U') ^ 2) U :=
      regionGibbsProject_nonneg S β U fun _ => sq_nonneg _
    have hexp : (fun U' : GaugeConfig N L => (a U' + t * b U') ^ 2) =
        fun U' => ((a U') ^ 2 + (2 * t) * (a U' * b U')) + (t ^ 2) * (b U') ^ 2 := by
      funext U'; ring
    rw [hexp,
      regionGibbsProject_add S β
        (f := fun U' => (a U') ^ 2 + (2 * t) * (a U' * b U'))
        (g := fun U' => (t ^ 2) * (b U') ^ 2)
        ((ha.pow 2).add (continuous_const.mul (ha.mul hb)))
        (continuous_const.mul (hb.pow 2)) U,
      regionGibbsProject_add S β
        (f := fun U' => (a U') ^ 2)
        (g := fun U' => (2 * t) * (a U' * b U'))
        (ha.pow 2) (continuous_const.mul (ha.mul hb)) U,
      regionGibbsProject_const_mul S β (2 * t) _ U,
      regionGibbsProject_const_mul S β (t ^ 2) _ U] at hnn
    exact hnn
  set A := regionGibbsProject S β (fun U' => (a U') ^ 2) U
  set M := regionGibbsProject S β (fun U' => a U' * b U') U
  set B := regionGibbsProject S β (fun U' => (b U') ^ 2) U
  have hB_nn : 0 ≤ B := regionGibbsProject_nonneg S β U fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hM0 : M = 0 := by
      by_contra hM_ne
      have hq := hquad (-(A + 1) / (2 * M))
      rw [← hB0, mul_zero, add_zero] at hq
      have hrew : (2 * (-(A + 1) / (2 * M))) * M = -(A + 1) := by
        field_simp [hM_ne]
      linarith
    rw [hM0, ← hB0]
    norm_num
  · have hq := hquad (-M / B)
    have hmul := mul_le_mul_of_nonneg_right hq (le_of_lt hB_pos)
    have hrew :
        (A + (2 * (-M / B)) * M + ((-M / B) ^ 2) * B) * B = A * B - M ^ 2 := by
      field_simp [ne_of_gt hB_pos]
      ring
    linarith

theorem regionGibbsProject_patchShell_mul_patchOpX_eq_patchQuadX
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {g : GaugeConfig N L → ℝ} (hg : Continuous g)
    (U : GaugeConfig N L) :
    regionGibbsProject (patchShellLinks L k z) β
        (fun U' => g U' * patchOpX L k β z g U') U =
      regionGibbsProject (patchShellLinks L k z) β (patchQuadX L k β z g) U := by
  let Rz := patchShellLinks L k z
  have hexp :
      (fun U' => g U' * patchOpX L k β z g U') =
        fun U' => ∑ i : BlockGrid4D k,
          rad6WeightW (gridRangeDist (i - z)) *
            (regionGibbsResidual (overlapBlockLinks L k i) β g U' * g U') := by
    funext U'
    unfold patchOpX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp,
    regionGibbsProject_finsetSum Rz β Finset.univ
      (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) β g U' * g U'))
      (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hg).mul hg)) U]
  unfold patchQuadX
  rw [regionGibbsProject_finsetSum Rz β Finset.univ
      (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) β g U') ^ 2)
      (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hg).pow 2)) U]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [regionGibbsProject_const_mul Rz β _ _ U, regionGibbsProject_const_mul Rz β _ _ U]
  by_cases hi5 : gridRangeDist (i - z) ≤ 5
  · have hBi : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
    rw [regionGibbsProject_mul_residual_of_subset hBi β hg hg U]
    congr 2
    funext U'
    ring
  · rw [rad6WeightW_eq_zero_of_ge_six (by omega), zero_mul, zero_mul]

/-- **Automatic Discarded-Interior Sector Coercivity at All Couplings `β ∈ ℝ` (`164553Z` §1–§2)**: -/
theorem patchShell_coercivity_of_blockProject_eq_zero
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    (β : ℝ) {θ : ℝ} (hθ : θ ≤ (66 : ℝ) / 1000)
    (z : BlockGrid4D k) {u₀ : BlockGrid4D k} (hu₀ : gridRangeDist (u₀ - z) ≤ 6)
    {g : GaugeConfig N L → ℝ} (hg : Continuous g)
    (hkill : ∀ U' : GaugeConfig N L, regionGibbsProject (overlapBlockLinks L k u₀) β g U' = 0)
    (U : GaugeConfig N L) :
    θ * regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z g) U ≤
      regionGibbsProject (patchShellLinks L k z) β
        (fun U' =>
          (patchOpX L k β z g U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z g U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z g U') U := by
  let Rz := patchShellLinks L k z
  have hQ_u0 : ∀ U' : GaugeConfig N L,
      regionGibbsResidual (overlapBlockLinks L k u₀) β g U' = g U' := by
    intro U'
    unfold regionGibbsResidual
    rw [hkill U', sub_zero]
  have hsplit :
      regionGibbsProject Rz β
        (fun U' =>
          (patchOpX L k β z g U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z g U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z g U') U =
      regionGibbsProject Rz β (fun U' => (patchOpX L k β z g U') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z g) U +
        ((5922871 : ℝ) / 8682000) *
          regionGibbsProject Rz β (patchShellMixedQuad L k β z g) U := by
    rw [regionGibbsProject_add Rz β
        (f := fun U' => (patchOpX L k β z g U') ^ 2 +
          ((1 : ℝ) / 1000) * patchQuadX L k β z g U')
        (g := fun U' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z g U')
        (((continuous_patchOpX L k β z hg).pow 2).add
          (continuous_const.mul (continuous_patchQuadX L k β z hg)))
        (continuous_const.mul (continuous_patchShellMixedQuad L k β z hg)) U,
      regionGibbsProject_add Rz β
        (f := fun U' => (patchOpX L k β z g U') ^ 2)
        (g := fun U' => ((1 : ℝ) / 1000) * patchQuadX L k β z g U')
        ((continuous_patchOpX L k β z hg).pow 2)
        (continuous_const.mul (continuous_patchQuadX L k β z hg)) U,
      regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_const_mul Rz β _ _ U]
  rw [hsplit]
  have hY_nn : 0 ≤ regionGibbsProject Rz β (patchQuadY L k β z g) U :=
    regionGibbsProject_nonneg Rz β U fun _ => patchQuadY_nonneg L k β z g _
  have hY_le_X :
      regionGibbsProject Rz β (patchQuadY L k β z g) U ≤
        regionGibbsProject Rz β (patchQuadX L k β z g) U :=
    regionGibbsProject_mono Rz β (continuous_patchQuadY L k β z hg)
      (continuous_patchQuadX L k β z hg) U fun _ => patchQuadY_le_patchQuadX L k β z g _
  by_cases hu5 : gridRangeDist (u₀ - z) ≤ 5
  · have hw_tenth : (65 : ℝ) / 1000 ≤ rad6WeightW (gridRangeDist (u₀ - z)) := by
      rcases (by omega : gridRangeDist (u₀ - z) = 0 ∨ gridRangeDist (u₀ - z) = 1 ∨
        gridRangeDist (u₀ - z) = 2 ∨ gridRangeDist (u₀ - z) = 3 ∨
        gridRangeDist (u₀ - z) = 4 ∨ gridRangeDist (u₀ - z) = 5) with
        h0 | h1 | h2 | h3 | h4 | h5
      · rw [h0]; norm_num [rad6WeightW, rad6WeightWInt]
      · rw [h1]; norm_num [rad6WeightW, rad6WeightWInt]
      · rw [h2]; norm_num [rad6WeightW, rad6WeightWInt]
      · rw [h3]; norm_num [rad6WeightW, rad6WeightWInt]
      · rw [h4]; norm_num [rad6WeightW, rad6WeightWInt]
      · rw [h5]; norm_num [rad6WeightW, rad6WeightWInt]
    have hpt_g2 : ∀ U' : GaugeConfig N L,
        ((65 : ℝ) / 1000) * (g U') ^ 2 ≤ patchQuadX L k β z g U' := by
      intro U'
      calc ((65 : ℝ) / 1000) * (g U') ^ 2
          ≤ rad6WeightW (gridRangeDist (u₀ - z)) *
              (regionGibbsResidual (overlapBlockLinks L k u₀) β g U') ^ 2 := by
            rw [hQ_u0 U']
            exact mul_le_mul_of_nonneg_right hw_tenth (sq_nonneg _)
        _ ≤ patchQuadX L k β z g U' := by
            unfold patchQuadX
            exact Finset.single_le_sum
              (f := fun i => rad6WeightW (gridRangeDist (i - z)) *
                (regionGibbsResidual (overlapBlockLinks L k i) β g U') ^ 2)
              (fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _))
              (Finset.mem_univ u₀)
    have hg2_le_QX :
        regionGibbsProject Rz β (fun U' => (g U') ^ 2) U ≤
          ((1000 : ℝ) / 65) * regionGibbsProject Rz β (patchQuadX L k β z g) U := by
      have hm := regionGibbsProject_mono Rz β
        (f := fun U' => ((65 : ℝ) / 1000) * (g U') ^ 2)
        (g := patchQuadX L k β z g)
        (continuous_const_mul_fn ((65 : ℝ) / 1000) (hg.pow 2))
        (continuous_patchQuadX L k β z hg) U
        (fun v => hpt_g2 (spliceRegionCfg Rz U v))
      rw [regionGibbsProject_const_mul Rz β ((65 : ℝ) / 1000) (fun U' => (g U') ^ 2) U] at hm
      linarith
    have hcs := sq_regionGibbsProject_mul_le Rz β hg (continuous_patchOpX L k β z hg) U
    rw [regionGibbsProject_patchShell_mul_patchOpX_eq_patchQuadX β z hg U] at hcs
    have hX2_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (patchOpX L k β z g U') ^ 2) U :=
      regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
    have hQX_nn : 0 ≤ regionGibbsProject Rz β (patchQuadX L k β z g) U :=
      regionGibbsProject_nonneg Rz β U fun _ => patchQuadX_nonneg L k β z g _
    have hX2_ge_tenth :
        ((65 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z g) U ≤
          regionGibbsProject Rz β (fun U' => (patchOpX L k β z g U') ^ 2) U := by
      have hsq_le :
          (regionGibbsProject Rz β (patchQuadX L k β z g) U) ^ 2 ≤
            (((1000 : ℝ) / 65) * regionGibbsProject Rz β (patchQuadX L k β z g) U) *
              regionGibbsProject Rz β (fun U' => (patchOpX L k β z g U') ^ 2) U :=
        le_trans hcs (mul_le_mul_of_nonneg_right hg2_le_QX hX2_nn)
      rcases eq_or_lt_of_le hQX_nn with h0 | hpos
      · rw [← h0]; linarith
      · nlinarith
    have hS_nn : 0 ≤ regionGibbsProject Rz β (patchShellMixedQuad L k β z g) U :=
      regionGibbsProject_nonneg Rz β U fun _ => patchShellMixedQuad_nonneg L k β z g _
    nlinarith
  · have hu6 : gridRangeDist (u₀ - z) = 6 := by omega
    have hpt_shell : ∀ U' : GaugeConfig N L,
        patchQuadY L k β z g U' ≤ patchShellMixedQuad L k β z g U' := by
      intro U'
      unfold patchQuadY patchShellMixedQuad
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi4 : gridRangeDist (i - z) ≤ 4
      · have hdist2 : 2 ≤ gridRangeDist (u₀ - i) := by
          have htri := gridRangeDist_add_le (u₀ - i) (i - z)
          have hadd : (u₀ - i) + (i - z) = u₀ - z := sub_add_sub_cancel u₀ i z
          rw [hadd, hu6] at htri
          omega
        have hdisj : ArePlaquetteDisjoint (overlapBlockLinks L k u₀) (overlapBlockLinks L k i) :=
          arePlaquetteDisjoint_overlapBlockLinks_of_two_le hscale hdist2
        have hQu0_Qi :
            regionGibbsResidual (overlapBlockLinks L k u₀) β
              (regionGibbsResidual (overlapBlockLinks L k i) β g) U' =
            regionGibbsResidual (overlapBlockLinks L k i) β g U' := by
          rw [regionGibbsResidual_comm_of_plaquetteDisjoint hdisj β hg U']
          have hfn : regionGibbsResidual (overlapBlockLinks L k u₀) β g = g := funext hQ_u0
          rw [hfn]
        have hterm :
            rad6WeightY (gridRangeDist (i - z)) *
                (regionGibbsResidual (overlapBlockLinks L k i) β g U') ^ 2 =
              (if gridRangeDist (u₀ - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (regionGibbsResidual (overlapBlockLinks L k u₀) β
                  (regionGibbsResidual (overlapBlockLinks L k i) β g) U') ^ 2 := by
          simp only [hu6, ↓reduceIte, hQu0_Qi]
        rw [hterm]
        exact Finset.single_le_sum
          (f := fun j =>
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (regionGibbsResidual (overlapBlockLinks L k j) β
                (regionGibbsResidual (overlapBlockLinks L k i) β g) U') ^ 2)
          (fun j _ => mul_nonneg
            (by
              by_cases h : gridRangeDist (j - z) = 6
              · simp only [h, ↓reduceIte]; exact rad6WeightY_nonneg _
              · simp only [h, ↓reduceIte]; exact le_rfl)
            (sq_nonneg _))
          (Finset.mem_univ u₀)
      · rw [rad6WeightY_eq_zero_of_ge_five (by omega), zero_mul]
        simp only [ite_self, zero_mul, Finset.sum_const_zero, le_rfl]
    have hY_le_S :
        regionGibbsProject Rz β (patchQuadY L k β z g) U ≤
          regionGibbsProject Rz β (patchShellMixedQuad L k β z g) U :=
      regionGibbsProject_mono Rz β (continuous_patchQuadY L k β z hg)
        (continuous_patchShellMixedQuad L k β z hg) U fun v => hpt_shell (spliceRegionCfg Rz U v)
    have hX2_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (patchOpX L k β z g U') ^ 2) U :=
      regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
    have hQX_nn : 0 ≤ regionGibbsProject Rz β (patchQuadX L k β z g) U :=
      regionGibbsProject_nonneg Rz β U fun _ => patchQuadX_nonneg L k β z g _
    nlinarith

private theorem patchOpX_comm_interiorMaskCell_project
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) (β : ℝ) (z : BlockGrid4D k)
    {g : GaugeConfig N L → ℝ} (hg : Continuous g) :
    regionGibbsProject (interiorMaskCell L k C) β (patchOpX L k β z g) =
      patchOpX L k β z (regionGibbsProject (interiorMaskCell L k C) β g) := by
  funext U
  unfold patchOpX
  rw [regionGibbsProject_finsetSum (interiorMaskCell L k C) β Finset.univ
    (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
      regionGibbsResidual (overlapBlockLinks L k i) β g U')
    (fun i _ => continuous_const.mul (continuous_regionGibbsResidual _ β hg)) U]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [regionGibbsProject_const_mul (interiorMaskCell L k C) β _ _ U,
    regionGibbsProject_interiorMaskCell_comm_blockResidual C i β hg U]

private theorem patchOpX_comm_interiorMaskCell_residual
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) (β : ℝ) (z : BlockGrid4D k)
    {g : GaugeConfig N L → ℝ} (hg : Continuous g) :
    regionGibbsResidual (interiorMaskCell L k C) β (patchOpX L k β z g) =
      patchOpX L k β z (regionGibbsResidual (interiorMaskCell L k C) β g) := by
  funext U
  have h1 := congrFun (patchOpX_comm_interiorMaskCell_project C β z hg) U
  unfold regionGibbsResidual at h1 ⊢
  rw [h1]
  unfold patchOpX
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub (overlapBlockLinks L k i) β hg
    (continuous_regionGibbsProject _ β hg) U]
  ring

private theorem patchShell_coercivity_step_interiorMaskCell
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    (β : ℝ) {θ : ℝ} (hθ : θ ≤ (66 : ℝ) / 1000)
    (z : BlockGrid4D k) {C : Finset (BlockGrid4D k)} (hC : C ∈ patchShellMaskSet k z)
    {g : GaugeConfig N L → ℝ} (hg : Continuous g) (U : GaugeConfig N L)
    (hP : θ * regionGibbsProject (patchShellLinks L k z) β
        (patchQuadY L k β z (regionGibbsProject (interiorMaskCell L k C) β g)) U ≤
      regionGibbsProject (patchShellLinks L k z) β
        (fun U' =>
          (patchOpX L k β z (regionGibbsProject (interiorMaskCell L k C) β g) U') ^ 2 +
            ((1 : ℝ) / 1000) *
              patchQuadX L k β z (regionGibbsProject (interiorMaskCell L k C) β g) U' +
            ((5922871 : ℝ) / 8682000) *
              patchShellMixedQuad L k β z
                (regionGibbsProject (interiorMaskCell L k C) β g) U') U) :
    θ * regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z g) U ≤
      regionGibbsProject (patchShellLinks L k z) β
        (fun U' =>
          (patchOpX L k β z g U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z g U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z g U') U := by
  classical
  let Rz := patchShellLinks L k z
  let DC := interiorMaskCell L k C
  have hDC_sub : DC ⊆ Rz :=
    Finset.Subset.trans (interiorMaskCell_subset_patchDiscardedInteriorLinks hC)
      Finset.inter_subset_right
  set gP := regionGibbsProject DC β g
  set gQ := regionGibbsResidual DC β g
  have hgP : Continuous gP := continuous_regionGibbsProject DC β hg
  have hgQ : Continuous gQ := continuous_regionGibbsResidual DC β hg
  rcases (Finset.mem_filter.mp hC).2 with ⟨u₀, hu₀C, hu₀6⟩
  have hQ_ineq :
      θ * regionGibbsProject Rz β (patchQuadY L k β z gQ) U ≤
        regionGibbsProject Rz β
          (fun U' =>
            (patchOpX L k β z gQ U') ^ 2 +
              ((1 : ℝ) / 1000) * patchQuadX L k β z gQ U' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z gQ U') U :=
    patchShell_coercivity_of_blockProject_eq_zero hscale β hθ z hu₀6 hgQ
      (fun U' => regionGibbsProject_block_residual_interiorMaskCell_eq_zero hu₀C β hg U') U
  have hpy_opX :
      regionGibbsProject Rz β (fun U' => (patchOpX L k β z g U') ^ 2) U =
        regionGibbsProject Rz β (fun U' => (patchOpX L k β z gP U') ^ 2) U +
          regionGibbsProject Rz β (fun U' => (patchOpX L k β z gQ U') ^ 2) U := by
    rw [regionGibbsProject_pythagoras_of_subset hDC_sub β (continuous_patchOpX L k β z hg) U,
      patchOpX_comm_interiorMaskCell_project C β z hg,
      patchOpX_comm_interiorMaskCell_residual C β z hg]
  have hpy_block : ∀ i : BlockGrid4D k,
      regionGibbsProject Rz β
        (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β g U') ^ 2) U =
      regionGibbsProject Rz β
        (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β gP U') ^ 2) U +
      regionGibbsProject Rz β
        (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β gQ U') ^ 2) U := by
    intro i
    rw [regionGibbsProject_pythagoras_of_subset hDC_sub β
      (continuous_regionGibbsResidual _ β hg) U]
    have hp_eq : regionGibbsProject DC β (regionGibbsResidual (overlapBlockLinks L k i) β g) =
        regionGibbsResidual (overlapBlockLinks L k i) β gP :=
      funext (regionGibbsProject_interiorMaskCell_comm_blockResidual C i β hg)
    have hq_eq : regionGibbsResidual DC β (regionGibbsResidual (overlapBlockLinks L k i) β g) =
        regionGibbsResidual (overlapBlockLinks L k i) β gQ :=
      funext (regionGibbsResidual_interiorMaskCell_comm_blockResidual C i β hg)
    rw [hp_eq, hq_eq]
  have hpy_quadX :
      regionGibbsProject Rz β (patchQuadX L k β z g) U =
        regionGibbsProject Rz β (patchQuadX L k β z gP) U +
          regionGibbsProject Rz β (patchQuadX L k β z gQ) U := by
    unfold patchQuadX
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
          (regionGibbsResidual (overlapBlockLinks L k i) β g U') ^ 2)
        (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hg).pow 2)) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
          (regionGibbsResidual (overlapBlockLinks L k i) β gP U') ^ 2)
        (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hgP).pow 2)) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
          (regionGibbsResidual (overlapBlockLinks L k i) β gQ U') ^ 2)
        (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hgQ).pow 2)) U,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_const_mul Rz β _ _ U, hpy_block i]
    ring
  have hpy_quadY :
      regionGibbsProject Rz β (patchQuadY L k β z g) U =
        regionGibbsProject Rz β (patchQuadY L k β z gP) U +
          regionGibbsProject Rz β (patchQuadY L k β z gQ) U := by
    unfold patchQuadY
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
          (regionGibbsResidual (overlapBlockLinks L k i) β g U') ^ 2)
        (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hg).pow 2)) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
          (regionGibbsResidual (overlapBlockLinks L k i) β gP U') ^ 2)
        (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hgP).pow 2)) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
          (regionGibbsResidual (overlapBlockLinks L k i) β gQ U') ^ 2)
        (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hgQ).pow 2)) U,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_const_mul Rz β _ _ U, hpy_block i]
    ring
  have hpy_shell :
      regionGibbsProject Rz β (patchShellMixedQuad L k β z g) U =
        regionGibbsProject Rz β (patchShellMixedQuad L k β z gP) U +
          regionGibbsProject Rz β (patchShellMixedQuad L k β z gQ) U := by
    unfold patchShellMixedQuad
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β g) U') ^ 2)
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_regionGibbsResidual _ β
            (continuous_regionGibbsResidual _ β hg)).pow 2)) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β gP) U') ^ 2)
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_regionGibbsResidual _ β
            (continuous_regionGibbsResidual _ β hgP)).pow 2)) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β gQ) U') ^ 2)
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_regionGibbsResidual _ β
            (continuous_regionGibbsResidual _ β hgQ)).pow 2)) U,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
        (fun j U' =>
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β g) U') ^ 2)
        (fun j _ => continuous_const.mul ((continuous_regionGibbsResidual _ β
          (continuous_regionGibbsResidual _ β hg)).pow 2)) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun j U' =>
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β gP) U') ^ 2)
        (fun j _ => continuous_const.mul ((continuous_regionGibbsResidual _ β
          (continuous_regionGibbsResidual _ β hgP)).pow 2)) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun j U' =>
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β gQ) U') ^ 2)
        (fun j _ => continuous_const.mul ((continuous_regionGibbsResidual _ β
          (continuous_regionGibbsResidual _ β hgQ)).pow 2)) U,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_pythagoras_of_subset hDC_sub β
        (continuous_regionGibbsResidual _ β (continuous_regionGibbsResidual _ β hg)) U]
    have hp_ij :
        regionGibbsProject DC β
          (regionGibbsResidual (overlapBlockLinks L k j) β
            (regionGibbsResidual (overlapBlockLinks L k i) β g)) =
        regionGibbsResidual (overlapBlockLinks L k j) β
          (regionGibbsResidual (overlapBlockLinks L k i) β gP) := by
      funext U'
      rw [regionGibbsProject_interiorMaskCell_comm_blockResidual C j β
        (continuous_regionGibbsResidual _ β hg) U']
      have hfn :
          regionGibbsProject DC β (regionGibbsResidual (overlapBlockLinks L k i) β g) =
            regionGibbsResidual (overlapBlockLinks L k i) β gP :=
        funext (regionGibbsProject_interiorMaskCell_comm_blockResidual C i β hg)
      rw [hfn]
    have hq_ij :
        regionGibbsResidual DC β
          (regionGibbsResidual (overlapBlockLinks L k j) β
            (regionGibbsResidual (overlapBlockLinks L k i) β g)) =
        regionGibbsResidual (overlapBlockLinks L k j) β
          (regionGibbsResidual (overlapBlockLinks L k i) β gQ) := by
      funext U'
      rw [regionGibbsResidual_interiorMaskCell_comm_blockResidual C j β
        (continuous_regionGibbsResidual _ β hg) U']
      have hfn :
          regionGibbsResidual DC β (regionGibbsResidual (overlapBlockLinks L k i) β g) =
            regionGibbsResidual (overlapBlockLinks L k i) β gQ :=
        funext (regionGibbsResidual_interiorMaskCell_comm_blockResidual C i β hg)
      rw [hfn]
    rw [hp_ij, hq_ij]
    ring
  have hsplit_fn : ∀ (h : GaugeConfig N L → ℝ), Continuous h →
      regionGibbsProject Rz β
        (fun U' =>
          (patchOpX L k β z h U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z h U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z h U') U =
      regionGibbsProject Rz β (fun U' => (patchOpX L k β z h U') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z h) U +
        ((5922871 : ℝ) / 8682000) * regionGibbsProject Rz β (patchShellMixedQuad L k β z h) U := by
    intro h hh
    rw [regionGibbsProject_add Rz β
        (f := fun U' => (patchOpX L k β z h U') ^ 2 +
          ((1 : ℝ) / 1000) * patchQuadX L k β z h U')
        (g := fun U' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z h U')
        (((continuous_patchOpX L k β z hh).pow 2).add
          (continuous_const.mul (continuous_patchQuadX L k β z hh)))
        (continuous_const.mul (continuous_patchShellMixedQuad L k β z hh)) U,
      regionGibbsProject_add Rz β
        (f := fun U' => (patchOpX L k β z h U') ^ 2)
        (g := fun U' => ((1 : ℝ) / 1000) * patchQuadX L k β z h U')
        ((continuous_patchOpX L k β z hh).pow 2)
        (continuous_const.mul (continuous_patchQuadX L k β z hh)) U,
      regionGibbsProject_const_mul Rz β _ _ U,
      regionGibbsProject_const_mul Rz β _ _ U]
  rw [hpy_quadY, hsplit_fn g hg]
  rw [hsplit_fn gP hgP] at hP
  rw [hsplit_fn gQ hgQ] at hQ_ineq
  linarith

/-- **3D Block-Boundary-Reduced Joint Patch-Shell Coercivity Predicate (`164553Z`)**: -/
def HasBoundaryReducedJointPatchShellCoercivity
    (N : ℕ) (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] (β θ : ℝ) : Prop :=
  ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ), Continuous f →
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U) →
    (∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
    ∀ U : GaugeConfig N L,
      θ * regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z f) U ≤
        regionGibbsProject (patchShellLinks L k z) β
          (fun U' =>
            (patchOpX L k β z f U') ^ 2 +
              ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U

/-- **Exact Non-Perturbative 4D-to-3D Block-Boundary Interface Equivalence for `(J)`**: -/
theorem hasJointPatchShellCoercivity_iff_boundaryReduced
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    (β : ℝ) {θ : ℝ} (hθ : θ ≤ (66 : ℝ) / 1000) :
    HasJointPatchShellCoercivity N L k β θ ↔
      HasBoundaryReducedJointPatchShellCoercivity N L k β θ := by
  classical
  constructor
  · intro hJ z f hf hginv _hbdry U
    exact hJ f hf hginv z U
  · intro hbdry f hf hginv z U
    let Dz := patchDiscardedInteriorLinks L k z
    let f_bdry : GaugeConfig N L → ℝ := regionGibbsProject Dz β f
    have hf_bdry_cont : Continuous f_bdry := continuous_regionGibbsProject Dz β hf
    have hf_bdry_ginv :
        ∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L),
          f_bdry (gaugeTransform γ U') = f_bdry U' :=
      fun γ U' => regionGibbsProject_gaugeTransform Dz β hginv γ U'
    have hf_bdry_compl :
        ∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, e ∉ Dz → U₁ e = U₂ e) → f_bdry U₁ = f_bdry U₂ :=
      fun _ _ heq => regionGibbsProject_congr_compl Dz β f heq
    have hbase := hbdry z f_bdry hf_bdry_cont hf_bdry_ginv hf_bdry_compl U
    have hfold_eq : f_bdry = foldMaskCells N β (patchShellMaskSet k z).toList f :=
      funext (regionGibbsProject_patchDiscardedInteriorLinks_eq_foldMaskCells β z hf)
    rw [hfold_eq] at hbase
    have hind : ∀ (l' : List (Finset (BlockGrid4D k))) (g : GaugeConfig N L → ℝ),
        Continuous g →
        (∀ C ∈ l', C ∈ patchShellMaskSet k z) →
        θ * regionGibbsProject (patchShellLinks L k z) β
            (patchQuadY L k β z (foldMaskCells N β l' g)) U ≤
          regionGibbsProject (patchShellLinks L k z) β
            (fun U' =>
              (patchOpX L k β z (foldMaskCells N β l' g) U') ^ 2 +
                ((1 : ℝ) / 1000) * patchQuadX L k β z (foldMaskCells N β l' g) U' +
                ((5922871 : ℝ) / 8682000) *
                  patchShellMixedQuad L k β z (foldMaskCells N β l' g) U') U →
        θ * regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z g) U ≤
          regionGibbsProject (patchShellLinks L k z) β
            (fun U' =>
              (patchOpX L k β z g U') ^ 2 +
                ((1 : ℝ) / 1000) * patchQuadX L k β z g U' +
                ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z g U') U := by
      intro l'
      induction l' with
      | nil => intro g _ _ hfold_ineq; exact hfold_ineq
      | cons C rest ih =>
          intro g hg hl' hfold_ineq
          have hC : C ∈ patchShellMaskSet k z := hl' C List.mem_cons_self
          have hrew : foldMaskCells N β (C :: rest) g =
              foldMaskCells N β rest (regionGibbsProject (interiorMaskCell L k C) β g) :=
            funext (foldMaskCells_comm_cell β C rest hg)
          rw [hrew] at hfold_ineq
          have hstepP := ih (regionGibbsProject (interiorMaskCell L k C) β g)
            (continuous_regionGibbsProject _ β hg)
            (fun C' hC' => hl' C' (List.mem_cons_of_mem C hC')) hfold_ineq
          exact patchShell_coercivity_step_interiorMaskCell hscale β hθ z hC hg U hstepP
    exact hind (patchShellMaskSet k z).toList f hf
      (fun C hC => Finset.mem_toList.mp hC) hbase

/-! ### Global 4D-Torus 3D-Skeleton Reduction for the Auxiliary Hamiltonian `H` and Slab Decay -/

/-- Observable depending **across the entire 4D torus** exclusively on the 3D block-boundary
skeleton `retainedBoundaryLinks L k` (invariant under arbitrary 4D bulk cell-interior updates on
`discardedInteriorLinks L k`). -/
def IsGlobalBoundaryObservable {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (f : GaugeConfig N L → ℝ) : Prop :=
  ∀ U₁ U₂ : GaugeConfig N L,
    (∀ e ∈ retainedBoundaryLinks L k, U₁ e = U₂ e) → f U₁ = f U₂

private theorem nonempty_mask_of_mem_interiorMaskCell
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {C : Finset (BlockGrid4D k)} {e : Link4D L} (he : e ∈ interiorMaskCell L k C) :
    C.Nonempty := by
  classical
  have hmask : linkBlockMask L k e = C := (Finset.mem_filter.mp he).2
  rcases exists_mem_overlapBlockLinks (L := L) (k := k) e with ⟨i₀, hi₀⟩
  exact ⟨i₀, by rw [← hmask]; exact mem_linkBlockMask_iff.mpr hi₀⟩

private theorem auxBlockHamiltonian_comm_interiorMaskCell_project
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) (β : ℝ) {g : GaugeConfig N L → ℝ} (hg : Continuous g) :
    regionGibbsProject (interiorMaskCell L k C) β (auxBlockHamiltonian L k β g) =
      auxBlockHamiltonian L k β (regionGibbsProject (interiorMaskCell L k C) β g) := by
  funext U
  unfold auxBlockHamiltonian
  rw [regionGibbsProject_finsetSum (interiorMaskCell L k C) β Finset.univ
    (fun i U' => regionGibbsResidual (overlapBlockLinks L k i) β g U')
    (fun i _ => continuous_regionGibbsResidual _ β hg) U]
  exact Finset.sum_congr rfl fun i _ =>
    regionGibbsProject_interiorMaskCell_comm_blockResidual C i β hg U

private theorem auxBlockHamiltonian_comm_interiorMaskCell_residual
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) (β : ℝ) {g : GaugeConfig N L → ℝ} (hg : Continuous g) :
    regionGibbsResidual (interiorMaskCell L k C) β (auxBlockHamiltonian L k β g) =
      auxBlockHamiltonian L k β (regionGibbsResidual (interiorMaskCell L k C) β g) := by
  funext U
  have h1 := congrFun (auxBlockHamiltonian_comm_interiorMaskCell_project C β hg) U
  unfold regionGibbsResidual at h1 ⊢
  rw [h1]
  unfold auxBlockHamiltonian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub (overlapBlockLinks L k i) β hg
    (continuous_regionGibbsProject _ β hg) U]
  ring

private theorem wilsonExpectation_mul_auxBlockHamiltonian_eq_sum_residual_sq
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) {g : GaugeConfig N L → ℝ} (hg : Continuous g) :
    wilsonExpectation N L β (fun U => g U * auxBlockHamiltonian L k β g U) =
      ∑ i : BlockGrid4D k,
        wilsonExpectation N L β
          (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β g U) ^ 2) := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β _ U₀]
  have hexp : (fun U => g U * auxBlockHamiltonian L k β g U) =
      fun U => ∑ i : BlockGrid4D k,
        regionGibbsResidual (overlapBlockLinks L k i) β g U * g U := by
    funext U
    unfold auxBlockHamiltonian
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hexp,
    regionGibbsProject_finsetSum Finset.univ β Finset.univ
      (fun i U => regionGibbsResidual (overlapBlockLinks L k i) β g U * g U)
      (fun i _ => (continuous_regionGibbsResidual _ β hg).mul hg) U₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [regionGibbsProject_univ_eq_wilsonExpectation β _ U₀,
    wilsonExpectation_mul_regionGibbsResidual (overlapBlockLinks L k i) β hg hg]
  congr 1
  funext U
  ring

/-- Every discarded 4D bulk-interior sector `gQ = Q_{D_C}^β g` across the global 4D torus satisfies
`𝔼_β[(H gQ)²] ≥ 1 · 𝔼_β[gQ · H gQ]` unconditionally at all couplings `β ∈ ℝ` (`164553Z` §2). -/
theorem auxBlockHamiltonian_sq_ge_one_on_interiorMaskCell_residual
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (C : Finset (BlockGrid4D k)) (β : ℝ) {g : GaugeConfig N L → ℝ} (hg : Continuous g) :
    wilsonExpectation N L β
        (fun U => regionGibbsResidual (interiorMaskCell L k C) β g U *
          auxBlockHamiltonian L k β (regionGibbsResidual (interiorMaskCell L k C) β g) U) ≤
      wilsonExpectation N L β
        (fun U => (auxBlockHamiltonian L k β
          (regionGibbsResidual (interiorMaskCell L k C) β g) U) ^ 2) := by
  classical
  let DC := interiorMaskCell L k C
  set gQ := regionGibbsResidual DC β g
  have hgQ : Continuous gQ := continuous_regionGibbsResidual DC β hg
  by_cases hDC_empty : DC = ∅
  · have hgQ0 : gQ = fun _ => 0 := by
      funext U
      dsimp only [gQ]
      rw [hDC_empty]
      unfold regionGibbsResidual
      rw [regionGibbsProject_of_compl ∅ β
        (fun _ _ heq => congrArg g (funext fun e => heq e (by simp))) U,
        sub_self]
    have hH0 : auxBlockHamiltonian L k β gQ = fun _ => 0 := by
      funext U
      rw [hgQ0]
      unfold auxBlockHamiltonian
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold regionGibbsResidual
      rw [regionGibbsProject_const, sub_self]
    rw [hH0, hgQ0]
    simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hDC_empty with ⟨e₀, he₀⟩
    rcases nonempty_mask_of_mem_interiorMaskCell he₀ with ⟨i₀, hi₀C⟩
    have hQi0_eq : regionGibbsResidual (overlapBlockLinks L k i₀) β gQ = gQ := by
      funext U
      unfold regionGibbsResidual
      rw [regionGibbsProject_block_residual_interiorMaskCell_eq_zero hi₀C β hg U, sub_zero]
    have hgQ2_le_dir :
        wilsonExpectation N L β (fun U => (gQ U) ^ 2) ≤
          wilsonExpectation N L β (fun U => gQ U * auxBlockHamiltonian L k β gQ U) := by
      rw [wilsonExpectation_mul_auxBlockHamiltonian_eq_sum_residual_sq β hgQ]
      have hterm : wilsonExpectation N L β (fun U => (gQ U) ^ 2) =
          wilsonExpectation N L β
            (fun U => (regionGibbsResidual (overlapBlockLinks L k i₀) β gQ U) ^ 2) := by
        rw [hQi0_eq]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun i => wilsonExpectation N L β
          (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β gQ U) ^ 2))
        (fun i _ => by
          let U₀ : GaugeConfig N L := fun _ => 1
          rw [← regionGibbsProject_univ_eq_wilsonExpectation β _ U₀]
          exact regionGibbsProject_nonneg Finset.univ β U₀ fun _ => sq_nonneg _)
        (Finset.mem_univ i₀)
    let U₀ : GaugeConfig N L := fun _ => 1
    have hcs := sq_regionGibbsProject_mul_le Finset.univ β hgQ
      (continuous_auxBlockHamiltonian L k β hgQ) U₀
    rw [regionGibbsProject_univ_eq_wilsonExpectation β _ U₀,
      regionGibbsProject_univ_eq_wilsonExpectation β _ U₀,
      regionGibbsProject_univ_eq_wilsonExpectation β _ U₀] at hcs
    have hH2_nn : 0 ≤ wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β gQ U) ^ 2) := by
      rw [← regionGibbsProject_univ_eq_wilsonExpectation β _ U₀]
      exact regionGibbsProject_nonneg Finset.univ β U₀ fun _ => sq_nonneg _
    have hdir_nn : 0 ≤ wilsonExpectation N L β (fun U => gQ U * auxBlockHamiltonian L k β gQ U) := by
      rw [wilsonExpectation_mul_auxBlockHamiltonian_eq_sum_residual_sq β hgQ]
      exact Finset.sum_nonneg fun i _ => by
        rw [← regionGibbsProject_univ_eq_wilsonExpectation β _ U₀]
        exact regionGibbsProject_nonneg Finset.univ β U₀ fun _ => sq_nonneg _
    have hsq_le :
        (wilsonExpectation N L β (fun U => gQ U * auxBlockHamiltonian L k β gQ U)) ^ 2 ≤
          wilsonExpectation N L β (fun U => gQ U * auxBlockHamiltonian L k β gQ U) *
            wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β gQ U) ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hgQ2_le_dir hH2_nn)
    rcases eq_or_lt_of_le hdir_nn with h0 | hpos
    · rw [← h0]; exact hH2_nn
    · nlinarith

/-- Exact global 4D-to-3D skeleton factorization: -/
theorem regionGibbsProject_discardedInteriorLinks_eq_foldMaskCells
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject (discardedInteriorLinks L k) β f U =
      foldMaskCells N β (Finset.univ : Finset (Finset (BlockGrid4D k))).toList f U := by
  classical
  let D := discardedInteriorLinks L k
  let l := (Finset.univ : Finset (Finset (BlockGrid4D k))).toList
  have hconst :
      regionGibbsProject D β (foldMaskCells N β l f) U = foldMaskCells N β l f U := by
    refine regionGibbsProject_of_compl D β (fun U₁ U₂ heq => ?_) U
    refine foldMaskCells_congr_outside β l hf fun e he_out => heq e fun heD => ?_
    have hmem : e ∈ interiorMaskCell L k (linkBlockMask L k e) :=
      Finset.mem_filter.mpr ⟨heD, rfl⟩
    exact he_out (linkBlockMask L k e) (Finset.mem_toList.mpr (Finset.mem_univ _)) hmem
  have habsorb : ∀ l' : List (Finset (BlockGrid4D k)),
      regionGibbsProject D β (foldMaskCells N β l' f) U = regionGibbsProject D β f U := by
    intro l'
    induction l' with
    | nil => rfl
    | cons C rest ih =>
        have hsub : interiorMaskCell L k C ⊆ D := Finset.filter_subset _ _
        rw [foldMaskCells_cons,
          regionGibbsProject_subset_right hsub β (continuous_foldMaskCells β rest hf) U]
        exact ih
  rw [← hconst]
  exact (habsorb l).symm

/-- **Global 3D-Skeleton Reduction for the Auxiliary Overlapping-Block Spectral Gap (`164553Z` §2)**: -/
theorem auxBlockHamiltonian_dirichlet_ge_of_globalSkeletonSqGe
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β γ : ℝ} (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1)
    (hskel : ∀ v : GaugeConfig N L → ℝ, Continuous v →
      (∀ (γg : Site4D L → SUN N) (U : GaugeConfig N L), v (gaugeTransform γg U) = v U) →
      IsGlobalBoundaryObservable L k v →
      γ * wilsonExpectation N L β (fun U => v U * auxBlockHamiltonian L k β v U) ≤
        wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β v U) ^ 2))
    {u : GaugeConfig N L → ℝ} (hu : Continuous u)
    (hug : ∀ (γg : Site4D L → SUN N) (U : GaugeConfig N L), u (gaugeTransform γg U) = u U)
    (humean : wilsonExpectation N L β u = 0) :
    γ * wilsonExpectation N L β (fun U => (u U) ^ 2) ≤
      wilsonExpectation N L β (fun U => u U * auxBlockHamiltonian L k β u U) := by
  classical
  refine auxBlockHamiltonian_dirichlet_ge_of_sq_ge (L := L) (k := k) (β := β) hγ_pos
    (fun v hv hvg => ?_) hu hug humean
  let D := discardedInteriorLinks L k
  let v_E : GaugeConfig N L → ℝ := regionGibbsProject D β v
  have hv_E_cont : Continuous v_E := continuous_regionGibbsProject D β hv
  have hv_E_ginv :
      ∀ (γg : Site4D L → SUN N) (U : GaugeConfig N L), v_E (gaugeTransform γg U) = v_E U :=
    fun γg U => regionGibbsProject_gaugeTransform D β hvg γg U
  have hv_E_bdry : IsGlobalBoundaryObservable L k v_E := by
    intro U₁ U₂ heq
    refine regionGibbsProject_congr_compl D β v fun e heD => heq e ?_
    by_contra heR
    exact heD (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heR⟩)
  have hbase := hskel v_E hv_E_cont hv_E_ginv hv_E_bdry
  have hfold_eq :
      v_E = foldMaskCells N β (Finset.univ : Finset (Finset (BlockGrid4D k))).toList v :=
    funext (regionGibbsProject_discardedInteriorLinks_eq_foldMaskCells β hv)
  rw [hfold_eq] at hbase
  have hind : ∀ (l' : List (Finset (BlockGrid4D k))) (g : GaugeConfig N L → ℝ),
      Continuous g →
      γ * wilsonExpectation N L β
          (fun U => foldMaskCells N β l' g U *
            auxBlockHamiltonian L k β (foldMaskCells N β l' g) U) ≤
        wilsonExpectation N L β
          (fun U => (auxBlockHamiltonian L k β (foldMaskCells N β l' g) U) ^ 2) →
      γ * wilsonExpectation N L β (fun U => g U * auxBlockHamiltonian L k β g U) ≤
        wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β g U) ^ 2) := by
    intro l'
    induction l' with
    | nil => intro g _ h; exact h
    | cons C rest ih =>
        intro g hg hfold_ineq
        let DC := interiorMaskCell L k C
        have hrew : foldMaskCells N β (C :: rest) g =
            foldMaskCells N β rest (regionGibbsProject DC β g) :=
          funext (foldMaskCells_comm_cell β C rest hg)
        rw [hrew] at hfold_ineq
        have hP := ih (regionGibbsProject DC β g)
          (continuous_regionGibbsProject DC β hg) hfold_ineq
        set gP := regionGibbsProject DC β g
        set gQ := regionGibbsResidual DC β g
        have hgP : Continuous gP := continuous_regionGibbsProject DC β hg
        have hgQ : Continuous gQ := continuous_regionGibbsResidual DC β hg
        have hQ1 := auxBlockHamiltonian_sq_ge_one_on_interiorMaskCell_residual C β hg
        have hdirQ_nn :
            0 ≤ wilsonExpectation N L β (fun U => gQ U * auxBlockHamiltonian L k β gQ U) := by
          rw [wilsonExpectation_mul_auxBlockHamiltonian_eq_sum_residual_sq β hgQ]
          exact Finset.sum_nonneg fun i _ => by
            let U₀ : GaugeConfig N L := fun _ => 1
            rw [← regionGibbsProject_univ_eq_wilsonExpectation β _ U₀]
            exact regionGibbsProject_nonneg Finset.univ β U₀ fun _ => sq_nonneg _
        have hQ :
            γ * wilsonExpectation N L β (fun U => gQ U * auxBlockHamiltonian L k β gQ U) ≤
              wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β gQ U) ^ 2) :=
          le_trans (by nlinarith) hQ1
        have hpy_H2 :
            wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β g U) ^ 2) =
              wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β gP U) ^ 2) +
                wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β gQ U) ^ 2) := by
          rw [wilsonExpectation_sq_eq_regionGibbs_pythagoras DC β
              (continuous_auxBlockHamiltonian L k β hg),
            auxBlockHamiltonian_comm_interiorMaskCell_project C β hg,
            auxBlockHamiltonian_comm_interiorMaskCell_residual C β hg]
        have hpy_dir :
            wilsonExpectation N L β (fun U => g U * auxBlockHamiltonian L k β g U) =
              wilsonExpectation N L β (fun U => gP U * auxBlockHamiltonian L k β gP U) +
                wilsonExpectation N L β (fun U => gQ U * auxBlockHamiltonian L k β gQ U) := by
          rw [wilsonExpectation_mul_auxBlockHamiltonian_eq_sum_residual_sq β hg,
            wilsonExpectation_mul_auxBlockHamiltonian_eq_sum_residual_sq β hgP,
            wilsonExpectation_mul_auxBlockHamiltonian_eq_sum_residual_sq β hgQ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [wilsonExpectation_sq_eq_regionGibbs_pythagoras DC β
            (continuous_regionGibbsResidual _ β hg)]
          have hp_eq :
              regionGibbsProject DC β (regionGibbsResidual (overlapBlockLinks L k i) β g) =
                regionGibbsResidual (overlapBlockLinks L k i) β gP :=
            funext (regionGibbsProject_interiorMaskCell_comm_blockResidual C i β hg)
          have hq_eq :
              regionGibbsResidual DC β (regionGibbsResidual (overlapBlockLinks L k i) β g) =
                regionGibbsResidual (overlapBlockLinks L k i) β gQ :=
            funext (regionGibbsResidual_interiorMaskCell_comm_blockResidual C i β hg)
          rw [hp_eq, hq_eq]
        rw [hpy_dir, hpy_H2]
        linarith
  exact hind (Finset.univ : Finset (Finset (BlockGrid4D k))).toList v hv hbase

/-- **Full 4D Centered Gauge-Invariant Slab Covariance Decay from 3D-Boundary-Reduced `(J)`**: -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_boundaryReducedJointPatchShell
    {N M ℓ : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (hsep : 9 * L 0 < 5 * k 0 * ℓ)
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (hscale : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    {β θ : ℝ} (hθ : θ ≤ (66 : ℝ) / 1000)
    (hbdryJ : HasBoundaryReducedJointPatchShellCoercivity N L k β θ)
    (hγ : 0 < jointPatchShellGap θ) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (jointPatchShellCollarContraction θ) :=
  hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell heven hℓ hsep hk hdvd hscale
    ((hasJointPatchShellCoercivity_iff_boundaryReduced hscale β hθ).mpr hbdryJ) hγ

/-! ## Section 4: Unified End-to-End Concrete Two-Scale `(J)_{d_blk} + (U)_δ` Continuum OS Mass-Gap Bridge -/


/-! ## Section 2: Single-Vertex Star Gauge Projection `G_y` and Pure-Gauge Mode Absorption Inside
Overlapping Blocks -/

/-- Backward unit lattice shift `x - e_μ` along axis `μ ∈ Fin 4`. -/
private def unshiftSiteStar {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ - 1)

private theorem shiftSite_unshiftSiteStar {L : Fin 4 → ℕ} (y : Site4D L) (μ : Fin 4) :
    shiftSite (unshiftSiteStar y μ) μ = y := by
  ext τ
  unfold shiftSite unshiftSiteStar
  by_cases h : τ = μ
  · subst h; simp
  · simp [h]

private theorem eq_unshiftSiteStar_of_shiftSite_eq {L : Fin 4 → ℕ}
    {x y : Site4D L} {μ : Fin 4} (h : shiftSite x μ = y) :
    x = unshiftSiteStar y μ := by
  subst h
  ext τ
  unfold unshiftSiteStar shiftSite
  by_cases hτ : τ = μ
  · subst hτ; simp
  · simp [hτ]

/-- The star of directed 4D links incident to lattice site `y` (`e = (y, μ)` or `e = (y - e_μ, μ)`). -/
def siteIncidentLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (y : Site4D L) : Finset (Link4D L) :=
  Finset.univ.filter fun e : Link4D L => e.1 = y ∨ shiftSite e.1 e.2 = y

theorem mem_siteIncidentLinks_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {y : Site4D L} {e : Link4D L} :
    e ∈ siteIncidentLinks y ↔ e.1 = y ∨ shiftSite e.1 e.2 = y := by
  simp [siteIncidentLinks]

/-- Every site in 4D has at most `8` incident links (`4` outgoing + `4` incoming). -/
theorem card_siteIncidentLinks_le_eight {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (y : Site4D L) :
    (siteIncidentLinks y).card ≤ 8 := by
  classical
  let outSet : Finset (Link4D L) := (Finset.univ : Finset (Fin 4)).image (fun μ => (y, μ))
  let inSet : Finset (Link4D L) :=
    (Finset.univ : Finset (Fin 4)).image (fun μ => (unshiftSiteStar y μ, μ))
  have hsub : siteIncidentLinks y ⊆ outSet ∪ inSet := by
    intro e he
    rcases (mem_siteIncidentLinks_iff.mp he) with h1 | h2
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, ?_⟩
      ext <;> simp [h1]
    · apply Finset.mem_union_right
      have hx : e.1 = unshiftSiteStar y e.2 := eq_unshiftSiteStar_of_shiftSite_eq h2
      refine Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, ?_⟩
      ext <;> simp [hx]
  calc
    (siteIncidentLinks y).card ≤ (outSet ∪ inSet).card := Finset.card_le_card hsub
    _ ≤ outSet.card + inSet.card := Finset.card_union_le outSet inSet
    _ ≤ (Finset.univ : Finset (Fin 4)).card + (Finset.univ : Finset (Fin 4)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 8 := by decide

/-- Single-site local `SU(N)` gauge field equal to `g` at site `y` and `1` elsewhere. -/
def singleSiteGauge {N : ℕ} {L : Fin 4 → ℕ} [DecidableEq (Site4D L)]
    (y : Site4D L) (g : SUN N) : Site4D L → SUN N :=
  fun x => if x = y then g else 1

/-- `gaugeTransform (singleSiteGauge y g)` leaves every link outside `siteIncidentLinks y` unchanged. -/
theorem gaugeTransform_singleSiteGauge_eq_of_not_mem {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] [DecidableEq (Site4D L)]
    (y : Site4D L) (g : SUN N) (U : GaugeConfig N L)
    {e : Link4D L} (he : e ∉ siteIncidentLinks y) :
    gaugeTransform (singleSiteGauge y g) U e = U e := by
  rw [mem_siteIncidentLinks_iff, not_or] at he
  rcases he with ⟨h1, h2⟩
  simp [gaugeTransform, singleSiteGauge, h1, h2]

/-- **Unconditional Local Gauge Equivariance of `regionGibbsProject`**:
For **any** observable `f : GaugeConfig N L → ℝ` (not required to be gauge-invariant), any finite
link region `S`, any coupling `β ∈ ℝ`, and any lattice gauge transformation `γ`,
`P_{S, β}(f ∘ gaugeTransform γ)(U) = (P_{S, β} f)(gaugeTransform γ U)`. -/
theorem regionGibbsProject_comp_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (f : GaugeConfig N L → ℝ)
    (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    regionGibbsProject S β (fun V => f (gaugeTransform γ V)) U =
      regionGibbsProject S β f (gaugeTransform γ U) := by
  let a : RegionSub S → SUN N := fun e => γ e.1.1
  let b : RegionSub S → SUN N := fun e => (γ (shiftSite e.1.1 e.1.2))⁻¹
  let φHomeo : (RegionSub S → SUN N) ≃ₜ (RegionSub S → SUN N) :=
    { toFun := fun v e => a e * v e * b e
      invFun := fun v e => (a e)⁻¹ * v e * (b e)⁻¹
      left_inv := fun v => by funext e; group
      right_inv := fun v => by funext e; group
      continuous_toFun := continuous_pi fun e =>
        (continuous_const.mul (continuous_apply e)).mul continuous_const
      continuous_invFun := continuous_pi fun e =>
        (continuous_const.mul (continuous_apply e)).mul continuous_const }
  let φ : (RegionSub S → SUN N) ≃ᵐ (RegionSub S → SUN N) := φHomeo.toMeasurableEquiv
  have hmp : MeasurePreserving φ (regionHaar N S) (regionHaar N S) := by
    change MeasurePreserving (fun (v : RegionSub S → SUN N) (e : RegionSub S) => a e * v e * b e)
      (regionHaar N S) (regionHaar N S)
    unfold regionHaar
    refine measurePreserving_pi
      (μ := fun _ : RegionSub S => sunHaar N)
      (ν := fun _ : RegionSub S => sunHaar N)
      (f := fun (e : RegionSub S) (x : SUN N) => a e * x * b e) fun e => ?_
    have hcomp : (fun x : SUN N => a e * x * b e) =
        (fun y : SUN N => y * b e) ∘ (fun x : SUN N => a e * x) := rfl
    rw [hcomp]
    exact (measurePreserving_mul_right (sunHaar N) (b e)).comp
      (measurePreserving_mul_left (sunHaar N) (a e))
  have hsplice : ∀ v : RegionSub S → SUN N,
      spliceRegionCfg S (gaugeTransform γ U) (φ v) =
        gaugeTransform γ (spliceRegionCfg S U v) := by
    intro v
    funext e
    by_cases he : e ∈ S
    · simp [spliceRegionCfg, he, φ, φHomeo, a, b, gaugeTransform]
    · simp [spliceRegionCfg, he, gaugeTransform]
  have hden : regionGibbsDenom S β (gaugeTransform γ U) = regionGibbsDenom S β U := by
    unfold regionGibbsDenom
    rw [← hmp.integral_comp' (fun w => boltzmannWeight β (spliceRegionCfg S (gaugeTransform γ U) w))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [Function.comp_apply]
    rw [hsplice v, boltzmannWeight, wilsonAction_gaugeTransform, ← boltzmannWeight]
  have hnum :
      (∫ w : RegionSub S → SUN N,
        f (spliceRegionCfg S (gaugeTransform γ U) w) *
          boltzmannWeight β (spliceRegionCfg S (gaugeTransform γ U) w) ∂(regionHaar N S)) =
      (∫ v : RegionSub S → SUN N,
        f (gaugeTransform γ (spliceRegionCfg S U v)) *
          boltzmannWeight β (spliceRegionCfg S U v) ∂(regionHaar N S)) := by
    rw [← hmp.integral_comp' (fun w =>
      f (spliceRegionCfg S (gaugeTransform γ U) w) *
        boltzmannWeight β (spliceRegionCfg S (gaugeTransform γ U) w))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [Function.comp_apply]
    rw [hsplice v, boltzmannWeight, wilsonAction_gaugeTransform, ← boltzmannWeight]
  unfold regionGibbsProject
  rw [hnum, hden]

/-- **Single-Vertex Star Haar Gauge Projection `G_y = vertexStarGaugeProject y`**:
Averages an observable `f` over local `SU(N)` gauge rotations supported at a single site `y`. -/
noncomputable def vertexStarGaugeProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (y : Site4D L) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ := by
  classical
  exact ∫ g : SUN N, f (gaugeTransform (singleSiteGauge y g) U) ∂(sunHaar N)

private theorem continuous_singleSiteGauge_uncurry {N : ℕ} {L : Fin 4 → ℕ}
    [DecidableEq (Site4D L)] (y : Site4D L) :
    Continuous (fun p : GaugeConfig N L × SUN N =>
      gaugeTransform (singleSiteGauge y p.2) p.1) := by
  refine continuous_pi fun e => ?_
  dsimp only [gaugeTransform, singleSiteGauge]
  have c1 : Continuous (fun p : GaugeConfig N L × SUN N => if e.1 = y then p.2 else 1) := by
    by_cases h1 : e.1 = y
    · simp only [h1, ↓reduceIte]; exact continuous_snd
    · simp only [h1, ↓reduceIte]; exact continuous_const
  have c2 : Continuous (fun p : GaugeConfig N L × SUN N => p.1 e) :=
    (continuous_apply e).comp continuous_fst
  have c3 : Continuous (fun p : GaugeConfig N L × SUN N =>
      (if shiftSite e.1 e.2 = y then p.2 else 1)⁻¹) := by
    by_cases h2 : shiftSite e.1 e.2 = y
    · simp only [h2, ↓reduceIte]; exact continuous_snd.inv
    · simp only [h2, ↓reduceIte]; exact continuous_const
  exact (c1.mul c2).mul c3

theorem continuous_vertexStarGaugeProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (y : Site4D L) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (vertexStarGaugeProject y f) := by
  classical
  have hunc : Continuous (fun p : GaugeConfig N L × SUN N =>
      f (gaugeTransform (singleSiteGauge y p.2) p.1)) :=
    hf.comp (continuous_singleSiteGauge_uncurry y)
  have hc := continuous_parametric_integral_of_continuous
    (μ := sunHaar N)
    (f := fun (U : GaugeConfig N L) (g : SUN N) =>
      f (gaugeTransform (singleSiteGauge y g) U))
    hunc (s := Set.univ) isCompact_univ
  unfold vertexStarGaugeProject
  simpa only [Measure.restrict_univ] using hc

/-- Every globally `SU(N)` gauge-invariant observable is fixed pointwise by `G_y`. -/
theorem vertexStarGaugeProject_eq_self_of_gaugeInvariant {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (y : Site4D L) {f : GaugeConfig N L → ℝ}
    (hfg : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U)
    (U : GaugeConfig N L) :
    vertexStarGaugeProject y f U = f U := by
  classical
  unfold vertexStarGaugeProject
  simp_rw [hfg _ U]
  simp

/-- **Block Absorption of Single-Vertex Star Gauge Projections (`P_S (G_y f) = P_S f`)**:
Whenever all `≤ 8` links incident to site `y` lie inside `S` (`siteIncidentLinks y ⊆ S`, e.g.,
every interior site of an overlapping block `B_i`), `regionGibbsProject S β` absorbs
`vertexStarGaugeProject y` identically across all couplings `β ∈ ℝ`. -/
theorem regionGibbsProject_comp_vertexStarGaugeProject {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] {S : Finset (Link4D L)} {y : Site4D L}
    (hstar : siteIncidentLinks y ⊆ S) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject S β (vertexStarGaugeProject y f) U =
      regionGibbsProject S β f U := by
  classical
  have hsingle : ∀ g : SUN N,
      regionGibbsProject S β (fun V => f (gaugeTransform (singleSiteGauge y g) V)) U =
        regionGibbsProject S β f U := by
    intro g
    rw [regionGibbsProject_comp_gaugeTransform S β f (singleSiteGauge y g) U]
    exact regionGibbsProject_congr_compl S β f fun e he =>
      gaugeTransform_singleSiteGauge_eq_of_not_mem y g U fun hmem => he (hstar hmem)
  let F : (RegionSub S → SUN N) → SUN N → ℝ := fun v g =>
    f (gaugeTransform (singleSiteGauge y g) (spliceRegionCfg S U v)) *
      boltzmannWeight β (spliceRegionCfg S U v)
  have hF_cont : Continuous (Function.uncurry F) := by
    have hsp : Continuous (fun p : (RegionSub S → SUN N) × SUN N =>
        (spliceRegionCfg S U p.1, p.2)) :=
      ((continuous_spliceRegionCfg_right S U).comp continuous_fst).prodMk continuous_snd
    exact ((hf.comp (continuous_singleSiteGauge_uncurry y)).comp hsp).mul
      (((continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_right S U)).comp
        continuous_fst)
  have hF_int : Integrable (Function.uncurry F) ((regionHaar N S).prod (sunHaar N)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum :
      (∫ v : RegionSub S → SUN N,
        vertexStarGaugeProject y f (spliceRegionCfg S U v) *
          boltzmannWeight β (spliceRegionCfg S U v) ∂(regionHaar N S)) =
      ∫ g : SUN N,
        (∫ v : RegionSub S → SUN N, F v g ∂(regionHaar N S)) ∂(sunHaar N) := by
    have hpull : ∀ v : RegionSub S → SUN N,
        vertexStarGaugeProject y f (spliceRegionCfg S U v) *
          boltzmannWeight β (spliceRegionCfg S U v) =
        ∫ g : SUN N, F v g ∂(sunHaar N) := by
      intro v
      unfold vertexStarGaugeProject
      simpa [F] using (integral_mul_const
        (boltzmannWeight β (spliceRegionCfg S U v))
        (fun g : SUN N => f (gaugeTransform (singleSiteGauge y g) (spliceRegionCfg S U v)))).symm
    simp_rw [hpull]
    exact MeasureTheory.integral_integral_swap hF_int
  conv_lhs => unfold regionGibbsProject
  rw [hnum, ← integral_div]
  have hinner : ∀ g : SUN N,
      (∫ v : RegionSub S → SUN N, F v g ∂(regionHaar N S)) / regionGibbsDenom S β U =
        regionGibbsProject S β f U := by
    intro g
    change regionGibbsProject S β (fun V => f (gaugeTransform (singleSiteGauge y g) V)) U = _
    exact hsingle g
  simp_rw [hinner]
  simp

/-- Local longitudinal pure-gauge fluctuations `f - G_y f` at any interior site `y` of `S` are
annihilated identically by `P_{S, β}` at every coupling `β ∈ ℝ` (`Q_{S, β}(f - G_y f) = f - G_y f`). -/
theorem regionGibbsProject_pureGaugeStarFluctuation_eq_zero {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] {S : Finset (Link4D L)} {y : Site4D L}
    (hstar : siteIncidentLinks y ⊆ S) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject S β (fun V => f V - vertexStarGaugeProject y f V) U = 0 := by
  rw [regionGibbsProject_sub S β hf (continuous_vertexStarGaugeProject y hf) U,
    regionGibbsProject_comp_vertexStarGaugeProject hstar β hf U, sub_self]


/-! ## Section 3: Strict `O(b³)` 3D Surface-Area Cardinality Bound on `patchRetainedBoundaryLinks` -/

private def rel1D (Lν kν : ℕ) (xν : ZMod Lν) (jν : ZMod kν) (m : ℤ) : ℚ :=
  ((kν : ℚ) * (xν.val : ℚ)) / (Lν : ℚ) - ((jν.val : ℚ) + (m : ℚ) * (kν : ℚ))

private theorem blockRelCoord_eq_rel1D (L k : Fin 4 → ℕ) (x : Site4D L) (j : BlockGrid4D k)
    (m : Fin 4 → ℤ) (ν : Fin 4) :
    blockRelCoord L k x j m ν = rel1D (L ν) (k ν) (x ν) (j ν) (m ν) := rfl

private theorem wrap_mem_three_of_abs_blockRelCoord_le_two
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hk3 : ∀ ν : Fin 4, 3 ≤ k ν)
    (x : Site4D L) (j : BlockGrid4D k) (m : Fin 4 → ℤ) (ν : Fin 4)
    (habs : |blockRelCoord L k x j m ν| ≤ 2) :
    m ν ∈ ({-1, 0, 1} : Finset ℤ) := by
  have hL_pos : (0 : ℚ) < (L ν : ℚ) := Nat.cast_pos.mpr (NeZero.pos (L ν))
  have hk_ge3 : (3 : ℚ) ≤ (k ν : ℚ) := by exact_mod_cast hk3 ν
  have hk_pos : (0 : ℚ) < (k ν : ℚ) := by linarith
  have hx_nn : (0 : ℚ) ≤ ((x ν).val : ℚ) := Nat.cast_nonneg _
  have hx_lt : ((x ν).val : ℚ) < (L ν : ℚ) := Nat.cast_lt.mpr (ZMod.val_lt (x ν))
  have hj_nn : (0 : ℚ) ≤ ((j ν).val : ℚ) := Nat.cast_nonneg _
  have hj_lt : ((j ν).val : ℚ) < (k ν : ℚ) := Nat.cast_lt.mpr (ZMod.val_lt (j ν))
  have hdiv_nn : (0 : ℚ) ≤ ((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) :=
    div_nonneg (mul_nonneg (le_of_lt hk_pos) hx_nn) (le_of_lt hL_pos)
  have hdiv_lt : ((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) < (k ν : ℚ) := by
    rw [div_lt_iff₀ hL_pos]
    exact mul_lt_mul_of_pos_left hx_lt hk_pos
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  unfold blockRelCoord at hlo hhi
  have hm_lt2 : ¬((2 : ℤ) ≤ m ν) := by
    intro h2
    have h2q : (2 : ℚ) * (k ν : ℚ) ≤ (m ν : ℚ) * (k ν : ℚ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (le_of_lt hk_pos)
    linarith
  have hm_gt_neg2 : ¬(m ν ≤ (-2 : ℤ)) := by
    intro h2
    have h2q : (m ν : ℚ) * (k ν : ℚ) ≤ (-2 : ℚ) * (k ν : ℚ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (le_of_lt hk_pos)
    linarith
  have hcases : m ν = -1 ∨ m ν = 0 ∨ m ν = 1 := by omega
  rcases hcases with h | h | h <;> simp [h]

private def axisShellBulkCover (Lν kν b : ℕ) [NeZero Lν] (jν : ZMod kν) : Finset (ZMod Lν) :=
  (({-1, 0, 1} : Finset ℤ)).biUnion fun m =>
    let r : ℚ := (((jν.val : ℚ) + (m : ℚ) * (kν : ℚ))) * ((Lν : ℚ) / (kν : ℚ))
    (Finset.Icc (Int.floor r - 2 * (b : ℤ)) (Int.floor r + 2 * (b : ℤ))).image
      (fun z : ℤ => (z : ZMod Lν))

private theorem card_axisShellBulkCover_le (Lν kν : ℕ) [NeZero Lν] {b : ℕ} (hb : 1 ≤ b)
    (jν : ZMod kν) :
    (axisShellBulkCover Lν kν b jν).card ≤ 15 * b := by
  unfold axisShellBulkCover
  refine le_trans Finset.card_biUnion_le ?_
  calc
    (∑ m ∈ ({-1, 0, 1} : Finset ℤ),
      ((Finset.Icc
        (Int.floor ((((jν.val : ℚ) + (m : ℚ) * (kν : ℚ))) * ((Lν : ℚ) / (kν : ℚ))) - 2 * (b : ℤ))
        (Int.floor ((((jν.val : ℚ) + (m : ℚ) * (kν : ℚ))) * ((Lν : ℚ) / (kν : ℚ))) + 2 * (b : ℤ))).image
          (fun z : ℤ => (z : ZMod Lν))).card)
        ≤ ∑ _m ∈ ({-1, 0, 1} : Finset ℤ), (5 * b) := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine le_trans Finset.card_image_le ?_
          rw [Int.card_Icc]
          omega
    _ ≤ 15 * b := by
      rw [Finset.sum_const, smul_eq_mul]
      have hc : ({-1, 0, 1} : Finset ℤ).card ≤ 3 := by decide
      nlinarith

private theorem mem_axisShellBulkCover_of_abs_le_two
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (_hb : 1 ≤ b) (hk3 : ∀ ν : Fin 4, 3 ≤ k ν)
    (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν)
    (x : Site4D L) (j : BlockGrid4D k) (m : Fin 4 → ℤ) (ν : Fin 4)
    (habs : |blockRelCoord L k x j m ν| ≤ 2) :
    x ν ∈ axisShellBulkCover (L ν) (k ν) b (j ν) := by
  have hm3 : m ν ∈ ({-1, 0, 1} : Finset ℤ) :=
    wrap_mem_three_of_abs_blockRelCoord_le_two hk3 x j m ν habs
  set r : ℚ := ((((j ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ))) * ((L ν : ℚ) / (k ν : ℚ))
  have hL_pos : (0 : ℚ) < (L ν : ℚ) := Nat.cast_pos.mpr (NeZero.pos (L ν))
  have hk_pos : (0 : ℚ) < (k ν : ℚ) := Nat.cast_pos.mpr (NeZero.pos (k ν))
  have hdiff : ((x ν).val : ℚ) - r =
      (blockRelCoord L k x j m ν) * ((L ν : ℚ) / (k ν : ℚ)) := by
    dsimp only [r]
    unfold blockRelCoord
    field_simp [ne_of_gt hL_pos, ne_of_gt hk_pos]
  have hratio_le : (L ν : ℚ) / (k ν : ℚ) ≤ (b : ℚ) := by
    rw [div_le_iff₀ hk_pos]
    exact_mod_cast hscale_up ν
  have habs_x : |((x ν).val : ℚ) - r| ≤ 2 * (b : ℚ) := by
    rw [hdiff, abs_mul, abs_of_pos (div_pos hL_pos hk_pos)]
    exact mul_le_mul habs hratio_le (le_of_lt (div_pos hL_pos hk_pos)) (by norm_num)
  have hloQ : ((Int.floor r - 2 * (b : ℤ) : ℤ) : ℚ) ≤ (((x ν).val : ℤ) : ℚ) := by
    push_cast
    have hfl : (Int.floor r : ℚ) ≤ r := Int.floor_le r
    have h1 := (abs_le.mp habs_x).1
    linarith
  have hhiQ : (((x ν).val : ℤ) : ℚ) < ((Int.floor r + 2 * (b : ℤ) + 1 : ℤ) : ℚ) := by
    push_cast
    have hfl : r < (Int.floor r : ℚ) + 1 := Int.lt_floor_add_one r
    have h2 := (abs_le.mp habs_x).2
    linarith
  have hloZ : Int.floor r - 2 * (b : ℤ) ≤ ((x ν).val : ℤ) := by exact_mod_cast hloQ
  have hhiZ : ((x ν).val : ℤ) ≤ Int.floor r + 2 * (b : ℤ) := by
    have hltZ : ((x ν).val : ℤ) < Int.floor r + 2 * (b : ℤ) + 1 := by exact_mod_cast hhiQ
    omega
  unfold axisShellBulkCover
  refine Finset.mem_biUnion.mpr ⟨m ν, hm3, ?_⟩
  refine Finset.mem_image.mpr ⟨((x ν).val : ℤ), Finset.mem_Icc.mpr ⟨hloZ, hhiZ⟩, ?_⟩
  simp

private def pinnedCoordCover (Lν : ℕ) [NeZero Lν] (r : ℚ) : Finset (ZMod Lν) :=
  (Finset.Icc (Int.floor r - 4) (Int.floor r + 4)).image (fun z : ℤ => (z : ZMod Lν))

private theorem card_pinnedCoordCover_le (Lν : ℕ) [NeZero Lν] (r : ℚ) :
    (pinnedCoordCover Lν r).card ≤ 9 := by
  unfold pinnedCoordCover
  refine le_trans Finset.card_image_le ?_
  rw [Int.card_Icc]
  omega

private theorem mem_pinnedCoordCover_of_abs_sub_le
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (hb : 1 ≤ b) (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν)
    (x : Site4D L) (j : BlockGrid4D k) (m : Fin 4 → ℤ) (ν : Fin 4) (t : ℚ)
    (habs : |blockRelCoord L k x j m ν - t| ≤ 4 / (b : ℚ)) :
    x ν ∈ pinnedCoordCover (L ν)
      ((((j ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ) + t) * ((L ν : ℚ) / (k ν : ℚ))) := by
  set r : ℚ := (((j ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ) + t) * ((L ν : ℚ) / (k ν : ℚ))
  have hL_pos : (0 : ℚ) < (L ν : ℚ) := Nat.cast_pos.mpr (NeZero.pos (L ν))
  have hk_pos : (0 : ℚ) < (k ν : ℚ) := Nat.cast_pos.mpr (NeZero.pos (k ν))
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have hdiff : ((x ν).val : ℚ) - r =
      (blockRelCoord L k x j m ν - t) * ((L ν : ℚ) / (k ν : ℚ)) := by
    dsimp only [r]
    unfold blockRelCoord
    field_simp [ne_of_gt hL_pos, ne_of_gt hk_pos]
    ring
  have hratio_le : (L ν : ℚ) / (k ν : ℚ) ≤ (b : ℚ) := by
    rw [div_le_iff₀ hk_pos]
    exact_mod_cast hscale_up ν
  have habs_x : |((x ν).val : ℚ) - r| ≤ 4 := by
    rw [hdiff, abs_mul, abs_of_pos (div_pos hL_pos hk_pos)]
    calc
      |blockRelCoord L k x j m ν - t| * ((L ν : ℚ) / (k ν : ℚ))
          ≤ (4 / (b : ℚ)) * (b : ℚ) :=
            mul_le_mul habs hratio_le (le_of_lt (div_pos hL_pos hk_pos)) (by positivity)
      _ = 4 := div_mul_cancel₀ 4 (ne_of_gt hb_pos)
  have hloQ : ((Int.floor r - 4 : ℤ) : ℚ) ≤ (((x ν).val : ℤ) : ℚ) := by
    push_cast
    have hfl : (Int.floor r : ℚ) ≤ r := Int.floor_le r
    have h1 := (abs_le.mp habs_x).1
    linarith
  have hhiQ : (((x ν).val : ℤ) : ℚ) < ((Int.floor r + 5 : ℤ) : ℚ) := by
    push_cast
    have hfl : r < (Int.floor r : ℚ) + 1 := Int.lt_floor_add_one r
    have h2 := (abs_le.mp habs_x).2
    linarith
  have hloZ : Int.floor r - 4 ≤ ((x ν).val : ℤ) := by exact_mod_cast hloQ
  have hhiZ : ((x ν).val : ℤ) ≤ Int.floor r + 4 := by
    have hltZ : ((x ν).val : ℤ) < Int.floor r + 5 := by exact_mod_cast hhiQ
    omega
  unfold pinnedCoordCover
  refine Finset.mem_image.mpr ⟨((x ν).val : ℤ), Finset.mem_Icc.mpr ⟨hloZ, hhiZ⟩, ?_⟩
  simp

/-- Candidate pinned coordinates along axis `Lν` from `11` rational targets (`±9/10` plus `9`
cross-axis relative coordinates shifted by `+9/10`) across `m₁ ∈ {-1, 0, 1}` (`≤ 297` elements). -/
private def pinnedAxisFromThree (Lν kν : ℕ) [NeZero Lν] (jν : ZMod kν)
    (La ka : ℕ) (xa : ZMod La) (ja : ZMod ka)
    (Lb kb : ℕ) (xb : ZMod Lb) (jb : ZMod kb)
    (Lc kc : ℕ) (xc : ZMod Lc) (jc : ZMod kc) : Finset (ZMod Lν) :=
  let targets : Finset ℚ :=
    ({(9 : ℚ) / 10, -(9 : ℚ) / 10} : Finset ℚ) ∪
      ((({-1, 0, 1} : Finset ℤ).image (fun m => rel1D La ka xa ja m + (9 : ℚ) / 10)) ∪
        ((({-1, 0, 1} : Finset ℤ).image (fun m => rel1D Lb kb xb jb m + (9 : ℚ) / 10)) ∪
          (({-1, 0, 1} : Finset ℤ).image (fun m => rel1D Lc kc xc jc m + (9 : ℚ) / 10))))
  (({-1, 0, 1} : Finset ℤ)).biUnion fun m₁ =>
    targets.biUnion fun t =>
      pinnedCoordCover Lν
        (((jν.val : ℚ) + (m₁ : ℚ) * (kν : ℚ) + t) * ((Lν : ℚ) / (kν : ℚ)))

private theorem card_pinnedAxisFromThree_le (Lν kν : ℕ) [NeZero Lν] (jν : ZMod kν)
    (La ka : ℕ) (xa : ZMod La) (ja : ZMod ka)
    (Lb kb : ℕ) (xb : ZMod Lb) (jb : ZMod kb)
    (Lc kc : ℕ) (xc : ZMod Lc) (jc : ZMod kc) :
    (pinnedAxisFromThree Lν kν jν La ka xa ja Lb kb xb jb Lc kc xc jc).card ≤ 297 := by
  unfold pinnedAxisFromThree
  set targets : Finset ℚ :=
    ({(9 : ℚ) / 10, -(9 : ℚ) / 10} : Finset ℚ) ∪
      ((({-1, 0, 1} : Finset ℤ).image (fun m => rel1D La ka xa ja m + (9 : ℚ) / 10)) ∪
        ((({-1, 0, 1} : Finset ℤ).image (fun m => rel1D Lb kb xb jb m + (9 : ℚ) / 10)) ∪
          (({-1, 0, 1} : Finset ℤ).image (fun m => rel1D Lc kc xc jc m + (9 : ℚ) / 10))))
  have hcard_m : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
  have hcard_base : ({(9 : ℚ) / 10, -(9 : ℚ) / 10} : Finset ℚ).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by simp)
  have hcard_t : targets.card ≤ 11 := by
    let T0 : Finset ℚ := {(9 : ℚ) / 10, -(9 : ℚ) / 10}
    let T1 : Finset ℚ := ({-1, 0, 1} : Finset ℤ).image (fun m => rel1D La ka xa ja m + (9 : ℚ) / 10)
    let T2 : Finset ℚ := ({-1, 0, 1} : Finset ℤ).image (fun m => rel1D Lb kb xb jb m + (9 : ℚ) / 10)
    let T3 : Finset ℚ := ({-1, 0, 1} : Finset ℤ).image (fun m => rel1D Lc kc xc jc m + (9 : ℚ) / 10)
    have hdef : targets = T0 ∪ (T1 ∪ (T2 ∪ T3)) := rfl
    have h0 : T0.card ≤ 2 := hcard_base
    have h1 : T1.card ≤ 3 := le_trans Finset.card_image_le (by rw [hcard_m])
    have h2 : T2.card ≤ 3 := le_trans Finset.card_image_le (by rw [hcard_m])
    have h3 : T3.card ≤ 3 := le_trans Finset.card_image_le (by rw [hcard_m])
    have hu3 := Finset.card_union_le T2 T3
    have hu2 := Finset.card_union_le T1 (T2 ∪ T3)
    have hu1 := Finset.card_union_le T0 (T1 ∪ (T2 ∪ T3))
    rw [hdef]
    omega
  refine le_trans Finset.card_biUnion_le ?_
  calc
    (∑ m₁ ∈ ({-1, 0, 1} : Finset ℤ),
      (targets.biUnion fun t =>
        pinnedCoordCover Lν
          (((jν.val : ℚ) + (m₁ : ℚ) * (kν : ℚ) + t) * ((Lν : ℚ) / (kν : ℚ)))).card)
        ≤ ∑ _m₁ ∈ ({-1, 0, 1} : Finset ℤ), 99 := by
          refine Finset.sum_le_sum fun m₁ _ => ?_
          refine le_trans Finset.card_biUnion_le ?_
          calc
            (∑ t ∈ targets,
              (pinnedCoordCover Lν
                (((jν.val : ℚ) + (m₁ : ℚ) * (kν : ℚ) + t) * ((Lν : ℚ) / (kν : ℚ)))).card)
                ≤ ∑ _t ∈ targets, 9 := Finset.sum_le_sum fun t _ => card_pinnedCoordCover_le Lν _
            _ = targets.card * 9 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 11 * 9 := Nat.mul_le_mul_right 9 hcard_t
            _ = 99 := by ring
    _ = 297 := by rw [Finset.sum_const, smul_eq_mul, hcard_m]

private def mkSite4 {L : Fin 4 → ℕ}
    (x0 : ZMod (L 0)) (x1 : ZMod (L 1)) (x2 : ZMod (L 2)) (x3 : ZMod (L 3)) : Site4D L
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3

private theorem mkSite4_eta {L : Fin 4 → ℕ} (x : Site4D L) :
    mkSite4 (x 0) (x 1) (x 2) (x 3) = x := by
  ext ν
  fin_cases ν <;> rfl

/-- `O(b³)` surface-shell site cover for overlapping block `B_j`, unioning the `4` pinned-axis
3D hyperplane/diagonal covers (`≤ 4 × (15 b)³ × 297 = 4,009,500 * b³` sites). -/
private noncomputable def blockBoundarySiteCover (L k : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] (b : ℕ) (j : BlockGrid4D k) : Finset (Site4D L) := by
  classical
  let B0 := axisShellBulkCover (L 0) (k 0) b (j 0)
  let B1 := axisShellBulkCover (L 1) (k 1) b (j 1)
  let B2 := axisShellBulkCover (L 2) (k 2) b (j 2)
  let B3 := axisShellBulkCover (L 3) (k 3) b (j 3)
  let C0 : Finset (Site4D L) :=
    (B1 ×ˢ (B2 ×ˢ B3)).biUnion fun p =>
      (pinnedAxisFromThree (L 0) (k 0) (j 0)
        (L 1) (k 1) p.1 (j 1) (L 2) (k 2) p.2.1 (j 2) (L 3) (k 3) p.2.2 (j 3)).image
        (fun x0 => mkSite4 x0 p.1 p.2.1 p.2.2)
  let C1 : Finset (Site4D L) :=
    (B0 ×ˢ (B2 ×ˢ B3)).biUnion fun p =>
      (pinnedAxisFromThree (L 1) (k 1) (j 1)
        (L 0) (k 0) p.1 (j 0) (L 2) (k 2) p.2.1 (j 2) (L 3) (k 3) p.2.2 (j 3)).image
        (fun x1 => mkSite4 p.1 x1 p.2.1 p.2.2)
  let C2 : Finset (Site4D L) :=
    (B0 ×ˢ (B1 ×ˢ B3)).biUnion fun p =>
      (pinnedAxisFromThree (L 2) (k 2) (j 2)
        (L 0) (k 0) p.1 (j 0) (L 1) (k 1) p.2.1 (j 1) (L 3) (k 3) p.2.2 (j 3)).image
        (fun x2 => mkSite4 p.1 p.2.1 x2 p.2.2)
  let C3 : Finset (Site4D L) :=
    (B0 ×ˢ (B1 ×ˢ B2)).biUnion fun p =>
      (pinnedAxisFromThree (L 3) (k 3) (j 3)
        (L 0) (k 0) p.1 (j 0) (L 1) (k 1) p.2.1 (j 1) (L 2) (k 2) p.2.2 (j 2)).image
        (fun x3 => mkSite4 p.1 p.2.1 p.2.2 x3)
  exact C0 ∪ (C1 ∪ (C2 ∪ C3))

private theorem card_single_pinned_branch_le
    {A B C X : Type*} [DecidableEq X]
    (SA : Finset A) (SB : Finset B) (SC : Finset C) {b : ℕ}
    (hA : SA.card ≤ 15 * b) (hB : SB.card ≤ 15 * b) (hC : SC.card ≤ 15 * b)
    (F : A × (B × C) → Finset X) (hF : ∀ p, (F p).card ≤ 297) :
    ((SA ×ˢ (SB ×ˢ SC)).biUnion F).card ≤ 1002375 * b ^ 3 := by
  refine le_trans Finset.card_biUnion_le ?_
  calc
    (∑ p ∈ SA ×ˢ (SB ×ˢ SC), (F p).card)
        ≤ ∑ _p ∈ SA ×ˢ (SB ×ˢ SC), 297 := Finset.sum_le_sum fun p _ => hF p
    _ = (SA ×ˢ (SB ×ˢ SC)).card * 297 := by rw [Finset.sum_const, smul_eq_mul]
    _ = (SA.card * (SB.card * SC.card)) * 297 := by
        rw [Finset.card_product, Finset.card_product]
    _ ≤ ((15 * b) * ((15 * b) * (15 * b))) * 297 :=
        Nat.mul_le_mul_right 297 (Nat.mul_le_mul hA (Nat.mul_le_mul hB hC))
    _ = 1002375 * b ^ 3 := by ring

private theorem card_blockBoundarySiteCover_le (L k : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] {b : ℕ} (hb : 1 ≤ b) (j : BlockGrid4D k) :
    (blockBoundarySiteCover L k b j).card ≤ 4009500 * b ^ 3 := by
  classical
  have hB : ∀ ν : Fin 4, (axisShellBulkCover (L ν) (k ν) b (j ν)).card ≤ 15 * b :=
    fun ν => card_axisShellBulkCover_le (L ν) (k ν) hb (j ν)
  let B0 := axisShellBulkCover (L 0) (k 0) b (j 0)
  let B1 := axisShellBulkCover (L 1) (k 1) b (j 1)
  let B2 := axisShellBulkCover (L 2) (k 2) b (j 2)
  let B3 := axisShellBulkCover (L 3) (k 3) b (j 3)
  let C0 : Finset (Site4D L) :=
    (B1 ×ˢ (B2 ×ˢ B3)).biUnion fun p =>
      (pinnedAxisFromThree (L 0) (k 0) (j 0)
        (L 1) (k 1) p.1 (j 1) (L 2) (k 2) p.2.1 (j 2) (L 3) (k 3) p.2.2 (j 3)).image
        (fun x0 => mkSite4 x0 p.1 p.2.1 p.2.2)
  let C1 : Finset (Site4D L) :=
    (B0 ×ˢ (B2 ×ˢ B3)).biUnion fun p =>
      (pinnedAxisFromThree (L 1) (k 1) (j 1)
        (L 0) (k 0) p.1 (j 0) (L 2) (k 2) p.2.1 (j 2) (L 3) (k 3) p.2.2 (j 3)).image
        (fun x1 => mkSite4 p.1 x1 p.2.1 p.2.2)
  let C2 : Finset (Site4D L) :=
    (B0 ×ˢ (B1 ×ˢ B3)).biUnion fun p =>
      (pinnedAxisFromThree (L 2) (k 2) (j 2)
        (L 0) (k 0) p.1 (j 0) (L 1) (k 1) p.2.1 (j 1) (L 3) (k 3) p.2.2 (j 3)).image
        (fun x2 => mkSite4 p.1 p.2.1 x2 p.2.2)
  let C3 : Finset (Site4D L) :=
    (B0 ×ˢ (B1 ×ˢ B2)).biUnion fun p =>
      (pinnedAxisFromThree (L 3) (k 3) (j 3)
        (L 0) (k 0) p.1 (j 0) (L 1) (k 1) p.2.1 (j 1) (L 2) (k 2) p.2.2 (j 2)).image
        (fun x3 => mkSite4 p.1 p.2.1 p.2.2 x3)
  have hdef : blockBoundarySiteCover L k b j = C0 ∪ (C1 ∪ (C2 ∪ C3)) := by
    unfold blockBoundarySiteCover
    simp only [C0, C1, C2, C3, B0, B1, B2, B3]
  have h0 : C0.card ≤ 1002375 * b ^ 3 :=
    card_single_pinned_branch_le B1 B2 B3 (hB 1) (hB 2) (hB 3) _ fun _ =>
      le_trans Finset.card_image_le (card_pinnedAxisFromThree_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have h1 : C1.card ≤ 1002375 * b ^ 3 :=
    card_single_pinned_branch_le B0 B2 B3 (hB 0) (hB 2) (hB 3) _ fun _ =>
      le_trans Finset.card_image_le (card_pinnedAxisFromThree_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have h2 : C2.card ≤ 1002375 * b ^ 3 :=
    card_single_pinned_branch_le B0 B1 B3 (hB 0) (hB 1) (hB 3) _ fun _ =>
      le_trans Finset.card_image_le (card_pinnedAxisFromThree_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have h3 : C3.card ≤ 1002375 * b ^ 3 :=
    card_single_pinned_branch_le B0 B1 B2 (hB 0) (hB 1) (hB 2) _ fun _ =>
      le_trans Finset.card_image_le (card_pinnedAxisFromThree_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hu23 := Finset.card_union_le C2 C3
  have hu123 := Finset.card_union_le C1 (C2 ∪ C3)
  have hu0123 := Finset.card_union_le C0 (C1 ∪ (C2 ∪ C3))
  rw [hdef]
  omega

private theorem abs_coord_le_ratRange4 (α : Fin 4 → ℚ) (ν : Fin 4) :
    |α ν| ≤ ratRange4 α := by
  unfold ratRange4
  set hi := max 0 (max (α 0) (max (α 1) (max (α 2) (α 3))))
  set lo := min 0 (min (α 0) (min (α 1) (min (α 2) (α 3))))
  have hhi0 : 0 ≤ hi := le_max_left _ _
  have hlo0 : lo ≤ 0 := min_le_left _ _
  have hν_hi : α ν ≤ hi := by
    refine le_trans ?_ (le_max_right 0 _)
    fin_cases ν
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hν_lo : lo ≤ α ν := by
    refine le_trans (min_le_right 0 _) ?_
    fin_cases ν
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  rw [abs_le]
  constructor <;> linarith

private theorem ratRange4_max_choice (α : Fin 4 → ℚ) :
    let hi := max 0 (max (α 0) (max (α 1) (max (α 2) (α 3))))
    hi = 0 ∨ (∃ ν : Fin 4, hi = α ν) := by
  intro hi
  rcases max_choice 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) with h0 | h1
  · left; exact h0
  · right
    rcases max_choice (α 0) (max (α 1) (max (α 2) (α 3))) with ha0 | h2
    · exact ⟨0, h1.trans ha0⟩
    · rcases max_choice (α 1) (max (α 2) (α 3)) with ha1 | h3
      · exact ⟨1, h1.trans (h2.trans ha1)⟩
      · rcases max_choice (α 2) (α 3) with ha2 | ha3
        · exact ⟨2, h1.trans (h2.trans (h3.trans ha2))⟩
        · exact ⟨3, h1.trans (h2.trans (h3.trans ha3))⟩

private theorem ratRange4_min_choice (α : Fin 4 → ℚ) :
    let lo := min 0 (min (α 0) (min (α 1) (min (α 2) (α 3))))
    lo = 0 ∨ (∃ ν : Fin 4, lo = α ν) := by
  intro lo
  rcases min_choice 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))) with h0 | h1
  · left; exact h0
  · right
    rcases min_choice (α 0) (min (α 1) (min (α 2) (α 3))) with ha0 | h2
    · exact ⟨0, h1.trans ha0⟩
    · rcases min_choice (α 1) (min (α 2) (α 3)) with ha1 | h3
      · exact ⟨1, h1.trans (h2.trans ha1)⟩
      · rcases min_choice (α 2) (α 3) with ha2 | ha3
        · exact ⟨2, h1.trans (h2.trans (h3.trans ha2))⟩
        · exact ⟨3, h1.trans (h2.trans (h3.trans ha3))⟩

private theorem mem_blockBoundarySiteCover_of_pinned_axis
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (hb1 : 1 ≤ b) (hk3 : ∀ ν : Fin 4, 3 ≤ k ν)
    (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν)
    (x : Site4D L) (j : BlockGrid4D k) (m : Fin 4 → ℤ)
    (hbulk : ∀ ν : Fin 4, |blockRelCoord L k x j m ν| ≤ 2)
    (ν₁ : Fin 4) (t : ℚ)
    (ht_case : t = (9 : ℚ) / 10 ∨ t = -(9 : ℚ) / 10 ∨
      ∃ ν₂ : Fin 4, ν₂ ≠ ν₁ ∧ t = blockRelCoord L k x j m ν₂ + (9 : ℚ) / 10)
    (hpin : |blockRelCoord L k x j m ν₁ - t| ≤ 4 / (b : ℚ)) :
    x ∈ blockBoundarySiteCover L k b j := by
  classical
  have hmemB : ∀ ν : Fin 4, x ν ∈ axisShellBulkCover (L ν) (k ν) b (j ν) :=
    fun ν => mem_axisShellBulkCover_of_abs_le_two hb1 hk3 hscale_up x j m ν (hbulk ν)
  have hm3 : ∀ ν : Fin 4, m ν ∈ ({-1, 0, 1} : Finset ℤ) :=
    fun ν => wrap_mem_three_of_abs_blockRelCoord_le_two hk3 x j m ν (hbulk ν)
  have hpin_c := mem_pinnedCoordCover_of_abs_sub_le hb1 hscale_up x j m ν₁ t hpin
  unfold blockBoundarySiteCover
  fin_cases ν₁
  · apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨(x 1, (x 2, x 3)),
      Finset.mem_product.mpr ⟨hmemB 1, Finset.mem_product.mpr ⟨hmemB 2, hmemB 3⟩⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨x 0, ?_, mkSite4_eta x⟩
    unfold pinnedAxisFromThree
    refine Finset.mem_biUnion.mpr ⟨m 0, hm3 0, Finset.mem_biUnion.mpr ⟨t, ?_, hpin_c⟩⟩
    rcases ht_case with rfl | rfl | ⟨ν₂, hne, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · apply Finset.mem_union_right
      fin_cases ν₂
      · exact absurd rfl hne
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m 1, hm3 1, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨m 2, hm3 2, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m 3, hm3 3, rfl⟩))
  · apply Finset.mem_union_right; apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨(x 0, (x 2, x 3)),
      Finset.mem_product.mpr ⟨hmemB 0, Finset.mem_product.mpr ⟨hmemB 2, hmemB 3⟩⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨x 1, ?_, mkSite4_eta x⟩
    unfold pinnedAxisFromThree
    refine Finset.mem_biUnion.mpr ⟨m 1, hm3 1, Finset.mem_biUnion.mpr ⟨t, ?_, hpin_c⟩⟩
    rcases ht_case with rfl | rfl | ⟨ν₂, hne, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · apply Finset.mem_union_right
      fin_cases ν₂
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m 0, hm3 0, rfl⟩)
      · exact absurd rfl hne
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨m 2, hm3 2, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m 3, hm3 3, rfl⟩))
  · apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨(x 0, (x 1, x 3)),
      Finset.mem_product.mpr ⟨hmemB 0, Finset.mem_product.mpr ⟨hmemB 1, hmemB 3⟩⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨x 2, ?_, mkSite4_eta x⟩
    unfold pinnedAxisFromThree
    refine Finset.mem_biUnion.mpr ⟨m 2, hm3 2, Finset.mem_biUnion.mpr ⟨t, ?_, hpin_c⟩⟩
    rcases ht_case with rfl | rfl | ⟨ν₂, hne, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · apply Finset.mem_union_right
      fin_cases ν₂
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m 0, hm3 0, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨m 1, hm3 1, rfl⟩))
      · exact absurd rfl hne
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m 3, hm3 3, rfl⟩))
  · apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨(x 0, (x 1, x 2)),
      Finset.mem_product.mpr ⟨hmemB 0, Finset.mem_product.mpr ⟨hmemB 1, hmemB 2⟩⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨x 3, ?_, mkSite4_eta x⟩
    unfold pinnedAxisFromThree
    refine Finset.mem_biUnion.mpr ⟨m 3, hm3 3, Finset.mem_biUnion.mpr ⟨t, ?_, hpin_c⟩⟩
    rcases ht_case with rfl | rfl | ⟨ν₂, hne, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · apply Finset.mem_union_right
      fin_cases ν₂
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m 0, hm3 0, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨m 1, hm3 1, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m 2, hm3 2, rfl⟩))
      · exact absurd rfl hne

private theorem mem_blockBoundarySiteCover_of_shell_range
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (hb8 : 8 ≤ b) (hk3 : ∀ ν : Fin 4, 3 ≤ k ν)
    (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν)
    (x : Site4D L) (j : BlockGrid4D k) (m : Fin 4 → ℤ)
    (hlo : (9 : ℚ) / 10 - 4 / (b : ℚ) < ratRange4 (blockRelCoord L k x j m))
    (hhi : ratRange4 (blockRelCoord L k x j m) ≤ (9 : ℚ) / 10 + 4 / (b : ℚ)) :
    x ∈ blockBoundarySiteCover L k b j := by
  have hb1 : 1 ≤ b := by omega
  have h4b_le : 4 / (b : ℚ) ≤ (1 : ℚ) / 2 := by
    have hbQ : (8 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb8
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpos : (0 : ℚ) < ratRange4 (blockRelCoord L k x j m) := by linarith
  have hle2 : ratRange4 (blockRelCoord L k x j m) ≤ 2 := by linarith
  have hbulk : ∀ ν : Fin 4, |blockRelCoord L k x j m ν| ≤ 2 :=
    fun ν => le_trans (abs_coord_le_ratRange4 _ ν) hle2
  set α := blockRelCoord L k x j m
  have habs_rng : |ratRange4 α - (9 : ℚ) / 10| ≤ 4 / (b : ℚ) := by
    rw [abs_le]; constructor <;> linarith
  have hrng_eq : ratRange4 α =
      max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) -
        min 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))) := rfl
  rcases ratRange4_max_choice α with hhi0 | ⟨ν_max, hhi_ν⟩
  · rcases ratRange4_min_choice α with hlo0 | ⟨ν_min, hlo_ν⟩
    · exfalso; rw [hrng_eq, hhi0, hlo0, sub_self] at hpos; exact lt_irrefl 0 hpos
    · refine mem_blockBoundarySiteCover_of_pinned_axis hb1 hk3 hscale_up x j m hbulk
        ν_min (-(9 : ℚ) / 10) (Or.inr (Or.inl rfl)) ?_
      have heq : α ν_min - (-(9 : ℚ) / 10) = -(ratRange4 α - (9 : ℚ) / 10) := by
        rw [hrng_eq, hhi0, hlo_ν]; ring
      rw [heq, abs_neg]; exact habs_rng
  · rcases ratRange4_min_choice α with hlo0 | ⟨ν_min, hlo_ν⟩
    · refine mem_blockBoundarySiteCover_of_pinned_axis hb1 hk3 hscale_up x j m hbulk
        ν_max ((9 : ℚ) / 10) (Or.inl rfl) ?_
      have heq : α ν_max - (9 : ℚ) / 10 = ratRange4 α - (9 : ℚ) / 10 := by
        rw [hrng_eq, hhi_ν, hlo0]; ring
      rw [heq]; exact habs_rng
    · by_cases hne : ν_min = ν_max
      · exfalso
        subst hne
        rw [hrng_eq, hhi_ν, hlo_ν, sub_self] at hpos
        exact lt_irrefl 0 hpos
      · refine mem_blockBoundarySiteCover_of_pinned_axis hb1 hk3 hscale_up x j m hbulk
          ν_max (α ν_min + (9 : ℚ) / 10) (Or.inr (Or.inr ⟨ν_min, hne, rfl⟩)) ?_
        have heq : α ν_max - (α ν_min + (9 : ℚ) / 10) = ratRange4 α - (9 : ℚ) / 10 := by
          rw [hrng_eq, hhi_ν, hlo_ν]; ring
        rw [heq]; exact habs_rng

private theorem plaquetteNeighbors_ratRange4_diff_le
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (hb1 : 1 ≤ b) (hscale_dn : ∀ ν : Fin 4, b * k ν ≤ 2 * L ν)
    {e e' : Link4D L} (hnei : ArePlaquetteNeighbors e e')
    (j : BlockGrid4D k) (m : Fin 4 → ℤ) :
    ∃ m' : Fin 4 → ℤ,
      |ratRange4 (blockRelCoord L k e'.1 j m') - ratRange4 (blockRelCoord L k e.1 j m)| ≤
        4 / (b : ℚ) := by
  rcases hnei with ⟨p, hep, hep'⟩
  have hsite_step : ∀ e₀ ∈ plaquetteLinks p, ∃ (w δ : Fin 4 → ℤ),
      (∀ ν : Fin 4, 0 ≤ δ ν ∧ δ ν ≤ 1) ∧
      (∀ ν : Fin 4, ((e₀.1 ν).val : ℤ) + w ν * (L ν : ℤ) = ((p.1.1 ν).val : ℤ) + δ ν) := by
    intro e₀ hep₀
    have hshift_rel : ∀ μ₀ : Fin 4, ∃ (w δ : Fin 4 → ℤ),
        (∀ ν : Fin 4, 0 ≤ δ ν ∧ δ ν ≤ 1) ∧
        (∀ ν : Fin 4, ((shiftSite p.1.1 μ₀ ν).val : ℤ) + w ν * (L ν : ℤ) =
          ((p.1.1 ν).val : ℤ) + δ ν) := by
      intro μ₀
      refine ⟨fun ν => if ν = μ₀ ∧ (p.1.1 μ₀).val + 1 = L μ₀ then 1 else 0,
              fun ν => if ν = μ₀ then 1 else 0,
              fun ν => by dsimp only; split_ifs <;> omega, fun ν => ?_⟩
      by_cases hν : ν = μ₀
      · subst hν
        have hlt : (p.1.1 ν).val < L ν := ZMod.val_lt (p.1.1 ν)
        have hval_add : (p.1.1 ν + 1).val =
            if (p.1.1 ν).val + 1 < L ν then (p.1.1 ν).val + 1 else 0 := by
          have hcast : p.1.1 ν + 1 = (((p.1.1 ν).val + 1 : ℕ) : ZMod (L ν)) := by
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [hcast]
          split_ifs with h1
          · exact ZMod.val_natCast_of_lt h1
          · have heq : (p.1.1 ν).val + 1 = L ν := by omega
            rw [heq, ZMod.natCast_self, ZMod.val_zero]
        simp only [shiftSite, Function.update_self, true_and, hval_add]
        split_ifs <;> omega
      · simp [shiftSite, hν]
    simp only [plaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at hep₀
    rcases hep₀ with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp⟩
    · exact hshift_rel p.1.2.1
    · exact hshift_rel p.1.2.2
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp⟩
  rcases hsite_step e hep with ⟨w₁, δ₁, hδ₁, hw₁⟩
  rcases hsite_step e' hep' with ⟨w₂, δ₂, hδ₂, hw₂⟩
  let m' : Fin 4 → ℤ := fun ν => m ν + (w₁ ν - w₂ ν)
  refine ⟨m', ?_⟩
  let err : Fin 4 → ℚ := fun ν => (((δ₂ ν - δ₁ ν : ℤ) : ℚ) * (k ν : ℚ)) / (L ν : ℚ)
  have hrel_eq : blockRelCoord L k e'.1 j m' = blockRelCoord L k e.1 j m + err := by
    funext ν
    have hL_pos : (0 : ℚ) < (L ν : ℚ) := Nat.cast_pos.mpr (NeZero.pos (L ν))
    have h1q : ((e.1 ν).val : ℚ) + (w₁ ν : ℚ) * (L ν : ℚ) =
        ((p.1.1 ν).val : ℚ) + (δ₁ ν : ℚ) := by exact_mod_cast hw₁ ν
    have h2q : ((e'.1 ν).val : ℚ) + (w₂ ν : ℚ) * (L ν : ℚ) =
        ((p.1.1 ν).val : ℚ) + (δ₂ ν : ℚ) := by exact_mod_cast hw₂ ν
    have hx_diff : ((e'.1 ν).val : ℚ) =
        ((e.1 ν).val : ℚ) + ((δ₂ ν - δ₁ ν : ℤ) : ℚ) + ((w₁ ν - w₂ ν : ℤ) : ℚ) * (L ν : ℚ) := by
      push_cast; linarith
    dsimp only [Pi.add_apply, err, m']
    unfold blockRelCoord
    rw [hx_diff]
    field_simp [ne_of_gt hL_pos]
    push_cast
    ring
  have herr_rng : ratRange4 err ≤ 4 / (b : ℚ) := by
    have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
    have herr_bd : ∀ ν : Fin 4, -(2 / (b : ℚ)) ≤ err ν ∧ err ν ≤ 2 / (b : ℚ) := by
      intro ν
      have hL_pos : (0 : ℚ) < (L ν : ℚ) := Nat.cast_pos.mpr (NeZero.pos (L ν))
      have hkL : (k ν : ℚ) / (L ν : ℚ) ≤ 2 / (b : ℚ) := by
        rw [div_le_div_iff₀ hL_pos hb_pos]
        have hdn : (b : ℚ) * (k ν : ℚ) ≤ 2 * (L ν : ℚ) := by exact_mod_cast hscale_dn ν
        linarith
      have hd1 := hδ₁ ν
      have hd2 := hδ₂ ν
      have habs_d : |((δ₂ ν - δ₁ ν : ℤ) : ℚ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> (push_cast; exact_mod_cast (by omega : (_ : ℤ) ≤ _))
      have habs_err : |err ν| ≤ 2 / (b : ℚ) := by
        have herr_rew : err ν = ((δ₂ ν - δ₁ ν : ℤ) : ℚ) * ((k ν : ℚ) / (L ν : ℚ)) := by
          dsimp only [err]; ring
        rw [herr_rew, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hL_pos))]
        calc
          |((δ₂ ν - δ₁ ν : ℤ) : ℚ)| * ((k ν : ℚ) / (L ν : ℚ))
              ≤ 1 * (2 / (b : ℚ)) :=
                mul_le_mul habs_d hkL (div_nonneg (Nat.cast_nonneg _) (le_of_lt hL_pos)) zero_le_one
          _ = 2 / (b : ℚ) := one_mul _
      exact abs_le.mp habs_err
    have hle := ratRange4_le_of_bounds err
      (lo := -(2 / (b : ℚ))) (hi := 2 / (b : ℚ))
      (neg_nonpos.mpr (by positivity)) (by positivity)
      (fun ν => (herr_bd ν).1) (fun ν => (herr_bd ν).2)
    have h4 : (2 : ℚ) / (b : ℚ) - -(2 / (b : ℚ)) = 4 / (b : ℚ) := by ring
    linarith
  have h1 : ratRange4 (blockRelCoord L k e'.1 j m') ≤
      ratRange4 (blockRelCoord L k e.1 j m) + 4 / (b : ℚ) := by
    rw [hrel_eq]
    exact le_trans (ratRange4_add_le _ _) (by linarith)
  have h2 : ratRange4 (blockRelCoord L k e.1 j m) ≤
      ratRange4 (blockRelCoord L k e'.1 j m') + 4 / (b : ℚ) := by
    have hrev : blockRelCoord L k e.1 j m = blockRelCoord L k e'.1 j m' + (-err) := by
      rw [hrel_eq]; abel
    have hneg_rng : ratRange4 (-err) = ratRange4 err := ratRange4_neg err
    calc
      ratRange4 (blockRelCoord L k e.1 j m)
          = ratRange4 (blockRelCoord L k e'.1 j m' + (-err)) := by rw [hrev]
      _ ≤ ratRange4 (blockRelCoord L k e'.1 j m') + ratRange4 (-err) := ratRange4_add_le _ _
      _ ≤ ratRange4 (blockRelCoord L k e'.1 j m') + 4 / (b : ℚ) := by linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Strict `O(b³)` 3D Surface-Area Cardinality Bound on `patchRetainedBoundaryLinks`**:
For every block scale `b ≥ 8`, grid `k` (`∀ μ, 14 < k μ`), and 4D torus `L` satisfying
`∀ μ, 20 * k μ ≤ L μ`, `∀ ν, L ν ≤ b * k ν`, and `∀ ν, b * k ν ≤ 2 * L ν`, the retained
block-boundary interface `patchRetainedBoundaryLinks L k z` inside the `9,031`-block radius-6
enlarged patch `patchShellLinks L k z` has cardinality at most `255982518000 * b ^ 3` (`O(b³)` 3D
surface scaling, strictly smaller in exponent than the `O(b⁴)` 4D bulk patch volume and completely
independent of `L 0, L 1, L 2, L 3 → ∞`). -/
theorem card_patchRetainedBoundaryLinks_le_cubic
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (hb8 : 8 ≤ b) (hk : ∀ μ : Fin 4, 14 < k μ)
    (h20 : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν)
    (hscale_dn : ∀ ν : Fin 4, b * k ν ≤ 2 * L ν)
    (z : BlockGrid4D k) :
    (patchRetainedBoundaryLinks L k z).card ≤ 255982518000 * b ^ 3 := by
  classical
  have hb1 : 1 ≤ b := by omega
  have hk3 : ∀ ν : Fin 4, 3 ≤ k ν := fun ν => by have := hk ν; omega
  let B7 : Finset (BlockGrid4D k) :=
    Finset.univ.filter fun j : BlockGrid4D k => gridRangeDist (j - z) ≤ 7
  let shellLinks (j : BlockGrid4D k) : Finset (Link4D L) :=
    (blockBoundarySiteCover L k b j) ×ˢ (Finset.univ : Finset (Fin 4))
  have hsub : patchRetainedBoundaryLinks L k z ⊆ B7.biUnion shellLinks := by
    intro e he
    unfold patchRetainedBoundaryLinks at he
    rcases Finset.mem_inter.mp he with ⟨he_ret, he_patch⟩
    unfold patchShellLinks at he_patch
    rcases Finset.mem_biUnion.mp he_patch with ⟨i₀, hi₀_mem, he_i₀⟩
    have hi₀_dist : gridRangeDist (i₀ - z) ≤ 6 := (Finset.mem_filter.mp hi₀_mem).2
    unfold retainedBoundaryLinks at he_ret
    rcases (Finset.mem_filter.mp he_ret).2 with ⟨e', hnei, hnot_sub⟩
    rcases Finset.not_subset.mp hnot_sub with ⟨j_wit, hj_in_e', hj_not_e⟩
    have hex_j : ∃ j : BlockGrid4D k,
        (e ∈ overlapBlockLinks L k j ∧ e' ∉ overlapBlockLinks L k j) ∨
          (e ∉ overlapBlockLinks L k j ∧ e' ∈ overlapBlockLinks L k j) :=
      ⟨j_wit, Or.inr ⟨by simpa only [mem_linkBlockMask_iff] using hj_not_e,
                      by simpa only [mem_linkBlockMask_iff] using hj_in_e'⟩⟩
    rcases hex_j with ⟨j, hcase⟩
    have hj_dist : gridRangeDist (j - z) ≤ 7 := by
      have hji₀ : gridRangeDist (j - i₀) ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ gridRangeDist (j - i₀) := by omega
        have hdisj := arePlaquetteDisjoint_overlapBlockLinks_of_two_le h20 hge2
        rcases hnei with ⟨p, hep, hep'⟩
        rcases hcase with ⟨hej, _⟩ | ⟨_, he'j⟩
        · exact hdisj p ⟨⟨e, hep, hej⟩, ⟨e, hep, he_i₀⟩⟩
        · exact hdisj p ⟨⟨e', hep', he'j⟩, ⟨e, hep, he_i₀⟩⟩
      have hsum : j - z = (j - i₀) + (i₀ - z) := by abel
      rw [hsum]
      exact le_trans (gridRangeDist_add_le (j - i₀) (i₀ - z)) (by omega)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_dist⟩, ?_⟩
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ e.2⟩
    rcases hcase with ⟨hej, he'nj⟩ | ⟨henj, he'j⟩
    · rcases mem_overlapBlockLinks_iff.mp hej with ⟨m, hm_le⟩
      rcases plaquetteNeighbors_ratRange4_diff_le hb1 hscale_dn hnei j m with ⟨m', hdiff⟩
      have hm'_gt : (9 : ℚ) / 10 < ratRange4 (blockRelCoord L k e'.1 j m') :=
        lt_of_not_ge fun hle => he'nj (mem_overlapBlockLinks_iff.mpr ⟨m', hle⟩)
      have hlo : (9 : ℚ) / 10 - 4 / (b : ℚ) < ratRange4 (blockRelCoord L k e.1 j m) := by
        have h1 := (abs_le.mp hdiff).2
        linarith
      have hhi : ratRange4 (blockRelCoord L k e.1 j m) ≤ (9 : ℚ) / 10 + 4 / (b : ℚ) := by
        have : (0 : ℚ) ≤ 4 / (b : ℚ) := by positivity
        linarith
      exact mem_blockBoundarySiteCover_of_shell_range hb8 hk3 hscale_up e.1 j m hlo hhi
    · rcases mem_overlapBlockLinks_iff.mp he'j with ⟨m', hm'_le⟩
      rcases plaquetteNeighbors_ratRange4_diff_le hb1 hscale_dn hnei.symm j m' with ⟨m, hdiff⟩
      have hm_gt : (9 : ℚ) / 10 < ratRange4 (blockRelCoord L k e.1 j m) :=
        lt_of_not_ge fun hle => henj (mem_overlapBlockLinks_iff.mpr ⟨m, hle⟩)
      have hlo : (9 : ℚ) / 10 - 4 / (b : ℚ) < ratRange4 (blockRelCoord L k e.1 j m) := by
        have : (0 : ℚ) ≤ 4 / (b : ℚ) := by positivity
        linarith
      have hhi : ratRange4 (blockRelCoord L k e.1 j m) ≤ (9 : ℚ) / 10 + 4 / (b : ℚ) := by
        have h1 := (abs_le.mp hdiff).2
        linarith
      exact mem_blockBoundarySiteCover_of_shell_range hb8 hk3 hscale_up e.1 j m hlo hhi
  have hB7_card : B7.card = 15961 := by
    have hbij : B7.card =
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 7)).card := by
      refine Finset.card_bij (fun u _ => u - z)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => sub_left_injective h)
        (fun d hd => ⟨d + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hd).2⟩,
          add_sub_cancel_right d z⟩)
    rw [hbij, card_gridRangeDist_le 7 (fun μ => by have := hk μ; omega)]
    decide
  calc
    (patchRetainedBoundaryLinks L k z).card
        ≤ (B7.biUnion shellLinks).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ B7, (shellLinks j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ B7, (16038000 * b ^ 3) := by
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [shellLinks]
        rw [Finset.card_product]
        have hc4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        rw [hc4]
        calc
          (blockBoundarySiteCover L k b j).card * 4
              ≤ (4009500 * b ^ 3) * 4 :=
                Nat.mul_le_mul_right 4 (card_blockBoundarySiteCover_le L k hb1 j)
          _ = 16038000 * b ^ 3 := by ring
    _ = 15961 * (16038000 * b ^ 3) := by
        rw [Finset.sum_const, smul_eq_mul, hB7_card]
    _ = 255982518000 * b ^ 3 := by ring

theorem canonicalBlockGridCount_lower_scale {b : ℕ} (hb : 24 ≤ b)
    {L : Fin 4 → ℕ} (hL : ∀ ν : Fin 4, 40 * b ≤ L ν) (ν : Fin 4) :
    b * canonicalBlockGridCount b L ν ≤ 2 * L ν := by
  have hb5_pos : 0 < 5 * b := by omega
  have h40 := hL ν
  have hq8 : 8 ≤ (L ν + (5 * b - 1)) / (5 * b) := by
    rw [Nat.le_div_iff_mul_le hb5_pos]; omega
  unfold canonicalBlockGridCount
  rw [max_eq_right (by omega)]
  have hmul : b * (5 * ((L ν + (5 * b - 1)) / (5 * b))) ≤ L ν + (5 * b - 1) := by
    have h1 := Nat.mul_div_le (L ν + (5 * b - 1)) (5 * b)
    have h2 : b * (5 * ((L ν + (5 * b - 1)) / (5 * b))) =
        5 * b * ((L ν + (5 * b - 1)) / (5 * b)) := by ring
    omega
  omega

/-- **Canonical-Grid All-Torus `O(b³)` Surface-Area Bound on `patchRetainedBoundaryLinks`**:
On every 4D torus `L` with `∀ ν, 40 * b ≤ L ν` (`b ≥ 24`), the retained 3D block-boundary interface
of `canonicalBlockGridCount b L` contains at most `255982518000 * b ^ 3` links. -/
theorem card_patchRetainedBoundaryLinks_canonical_le_cubic
    {b : ℕ} (hb : 24 ≤ b) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ ν : Fin 4, 40 * b ≤ L ν)
    (z : BlockGrid4D (canonicalBlockGridCount b L)) :
    (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z).card ≤
      255982518000 * b ^ 3 := by
  rcases canonicalBlockGridCount_properties hb hL with ⟨hk40, _hdvd, h20, hup⟩
  exact card_patchRetainedBoundaryLinks_le_cubic (by omega)
    (fun μ => by have := hk40 μ; omega) h20 hup
    (canonicalBlockGridCount_lower_scale hb hL) z



/-! ## Section 4: Compact `SU(N)` Finite-Anchor Partition-of-Unity Matrix Interpolation,
`O(β N b³ h)` Retained-Interface Shifted-Taylor Enclosure, and Continuum OS Mass-Gap Bridge -/

theorem pow_div_factorial_le_exp_mul_div_pow {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n / (n.factorial : ℝ) ≤ (Real.exp 1 * x / (n : ℝ)) ^ n := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (le_of_lt hnr_pos) (n + 1))
    exact Finset.single_le_sum (f := fun k : ℕ => (n : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hexp_pow : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    have h1 : (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
    rw [h1, Real.exp_nat_mul]
  rw [hexp_pow] at hterm
  have hinv : (1 : ℝ) / (n.factorial : ℝ) ≤ (Real.exp 1 / (n : ℝ)) ^ n := by
    rw [div_pow]
    have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hnr_pos n
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) hnn_pos, one_mul]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp (by simpa [mul_comm] using hterm)
  calc
    x ^ n / (n.factorial : ℝ) = x ^ n * ((1 : ℝ) / (n.factorial : ℝ)) := by ring
    _ ≤ x ^ n * (Real.exp 1 / (n : ℝ)) ^ n := mul_le_mul_of_nonneg_left hinv (pow_nonneg hx n)
    _ = (x * (Real.exp 1 / (n : ℝ))) ^ n := (mul_pow _ _ _).symm
    _ = (Real.exp 1 * x / (n : ℝ)) ^ n := by ring

theorem one_sub_pow_le_exp_neg_mul_truncExpPoly (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - (Real.exp 1 * x / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤
      Real.exp (-x) * truncExpPoly m x := by
  have h1 := (one_sub_truncExpPoly_mul_exp_neg_bounds m hx).2
  have h2 := pow_div_factorial_le_exp_mul_div_pow (n := m + 1) (by omega) hx
  linarith

private theorem exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hsum := Real.sum_le_exp_of_nonneg (x := 2 * u) (by linarith) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, zero_add, pow_zero, pow_one, Nat.cast_one, div_one] at hsum
  have hpoly : 1 ≤ (1 - u) * (1 + 2 * u + (2 * u) ^ 2 / 2) := by nlinarith
  have hexp_ge : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left (by norm_num at hsum ⊢; linarith) (by linarith))
  have hmul := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt (Real.exp_pos (-2 * u)))
  have hcancel : Real.exp (-2 * u) * ((1 - u) * Real.exp (2 * u)) = 1 - u := by
    calc Real.exp (-2 * u) * ((1 - u) * Real.exp (2 * u))
        = (1 - u) * (Real.exp (-2 * u) * Real.exp (2 * u)) := by ring
      _ = (1 - u) * Real.exp (-2 * u + 2 * u) := by rw [← Real.exp_add]
      _ = 1 - u := by simp
  linarith

/-- **Chernoff–Taylor Plaquette Factor Sandwich on `truncExpPoly` (`20261220T170946Z-w-7ad3.md`)**:
Whenever `0 ≤ x` and `2 * e * x ≤ m + 1`, the positive shifted-Taylor polynomial `truncExpPoly m x`
satisfies `exp(-(1 / 2)^m) ≤ exp(-x) * truncExpPoly m x ≤ 1`. -/
theorem exp_neg_two_pow_le_exp_neg_mul_truncExpPoly (m : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hdeg : 2 * Real.exp 1 * x ≤ (m : ℝ) + 1) :
    Real.exp (-((1 / 2 : ℝ) ^ m)) ≤ Real.exp (-x) * truncExpPoly m x ∧
      Real.exp (-x) * truncExpPoly m x ≤ 1 := by
  have hup : Real.exp (-x) * truncExpPoly m x ≤ 1 := by
    have h0 := (one_sub_truncExpPoly_mul_exp_neg_bounds m hx).1
    linarith
  refine ⟨?_, hup⟩
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hratio_le : Real.exp 1 * x / ((m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm1_pos (by norm_num)]
    push_cast
    linarith
  have hratio_nn : 0 ≤ Real.exp 1 * x / ((m + 1 : ℕ) : ℝ) := by positivity
  have hpow_le : (Real.exp 1 * x / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ hratio_nn hratio_le (m + 1)
  have hhalf_le : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (m + 1) = ((1 / 2 : ℝ) ^ m) * (1 / 2) := pow_succ _ m
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 1 / 2 := one_mul _
  have hexp_le := exp_neg_two_mul_le_one_sub (u := (1 / 2 : ℝ) ^ (m + 1)) (by positivity) hhalf_le
  have hrew : -2 * ((1 / 2 : ℝ) ^ (m + 1)) = -((1 / 2 : ℝ) ^ m) := by
    rw [pow_succ]; ring
  rw [hrew] at hexp_le
  have h1 := one_sub_pow_le_exp_neg_mul_truncExpPoly m hx
  linarith

private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
      have hga0 : 0 ≤ g a := le_trans hfa0 (hle a (Finset.mem_insert_self a t))
      have hft0 : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hle a (Finset.mem_insert_self a t))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
            (fun i hi => hle i (Finset.mem_insert_of_mem hi))) hft0 hga0

private theorem prod_truncExpPoly_sandwich {ι : Type*} (s : Finset ι) (m : ℕ) (x : ι → ℝ)
    (hx_nn : ∀ p ∈ s, 0 ≤ x p) (hx_deg : ∀ p ∈ s, 2 * Real.exp 1 * x p ≤ (m : ℝ) + 1) :
    Real.exp (-(s.card : ℝ) * ((1 / 2 : ℝ) ^ m)) * (∏ p ∈ s, Real.exp (x p)) ≤
        (∏ p ∈ s, truncExpPoly m (x p)) ∧
      (∏ p ∈ s, truncExpPoly m (x p)) ≤ (∏ p ∈ s, Real.exp (x p)) := by
  have hup : (∏ p ∈ s, truncExpPoly m (x p)) ≤ ∏ p ∈ s, Real.exp (x p) :=
    finset_prod_le_prod_real s _ _
      (fun p hp => le_of_lt (truncExpPoly_pos m (hx_nn p hp)))
      (fun p hp => by
        have hle1 := (exp_neg_two_pow_le_exp_neg_mul_truncExpPoly m (hx_nn p hp) (hx_deg p hp)).2
        have hm := mul_le_mul_of_nonneg_right hle1 (le_of_lt (Real.exp_pos (x p)))
        have hc : (Real.exp (-x p) * truncExpPoly m (x p)) * Real.exp (x p) =
            truncExpPoly m (x p) := by
          calc (Real.exp (-x p) * truncExpPoly m (x p)) * Real.exp (x p)
              = truncExpPoly m (x p) * (Real.exp (-x p) * Real.exp (x p)) := by ring
            _ = truncExpPoly m (x p) * Real.exp (-x p + x p) := by rw [← Real.exp_add]
            _ = truncExpPoly m (x p) := by simp
        linarith)
  have hlo_pt : ∀ p ∈ s,
      Real.exp (-((1 / 2 : ℝ) ^ m)) * Real.exp (x p) ≤ truncExpPoly m (x p) := by
    intro p hp
    have h := (exp_neg_two_pow_le_exp_neg_mul_truncExpPoly m (hx_nn p hp) (hx_deg p hp)).1
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos (x p)))
    have hcancel : (Real.exp (-x p) * truncExpPoly m (x p)) * Real.exp (x p) =
        truncExpPoly m (x p) := by
      calc (Real.exp (-x p) * truncExpPoly m (x p)) * Real.exp (x p)
          = truncExpPoly m (x p) * (Real.exp (-x p) * Real.exp (x p)) := by ring
        _ = truncExpPoly m (x p) * Real.exp (-x p + x p) := by rw [← Real.exp_add]
        _ = truncExpPoly m (x p) := by simp
    linarith
  have hlo_prod :
      (∏ p ∈ s, (Real.exp (-((1 / 2 : ℝ) ^ m)) * Real.exp (x p))) ≤
        ∏ p ∈ s, truncExpPoly m (x p) :=
    finset_prod_le_prod_real s _ _ (fun _ _ => by positivity) hlo_pt
  rw [Finset.prod_mul_distrib] at hlo_prod
  have hconst_prod :
      (∏ _p ∈ s, Real.exp (-((1 / 2 : ℝ) ^ m))) =
        Real.exp (-(s.card : ℝ) * ((1 / 2 : ℝ) ^ m)) := by
    rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul]
    ring_nf
  rw [hconst_prod] at hlo_prod
  exact ⟨hlo_prod, hup⟩

/-! ### Compact `SU(N)` Finite-Anchor Dictionaries, `SU(N)` Convex-Hull Algebra, and Continuous
Partition-of-Unity Matrix Interpolation -/

private theorem matrix_finset_sum_apply {N : ℕ} {ι : Type*}
    (s : Finset ι) (F : ι → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (∑ α ∈ s, F α) i j = ∑ α ∈ s, F α i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x r hx ih => rw [Finset.sum_insert hx, Matrix.add_apply, ih, Finset.sum_insert hx]

private theorem continuous_sun_entry_apply {N : ℕ} (i j : Fin N) :
    Continuous (fun g : SUN N => g.1 i j) := by
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  exact hentry.comp continuous_subtype_val

/-- **Unconditional Existence of Finite Entrywise `(h / 2)`-Anchor Nets on `SU(N)`**:
For every `N : ℕ` and mesh `h > 0`, compactness of `SUN N` (`CompactSpace (SUN N)`) yields a
nonempty finite anchor dictionary `𝒜 : Finset (SUN N)` covering `SUN N` within entrywise norm
`≤ h / 2`. -/
theorem exists_finiteSUNAnchorNet (N : ℕ) {h : ℝ} (hh : 0 < h) :
    ∃ 𝒜 : Finset (SUN N), 𝒜.Nonempty ∧
      ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2 := by
  classical
  let ballOpen (a : SUN N) : Set (SUN N) :=
    ⋂ i : Fin N, ⋂ j : Fin N, {g : SUN N | ‖g.1 i j - a.1 i j‖ < h / 2}
  have hopen : ∀ a : SUN N, IsOpen (ballOpen a) := fun a =>
    isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j =>
        isOpen_lt (((continuous_sun_entry_apply i j).sub continuous_const).norm) continuous_const
  have hcov : (Set.univ : Set (SUN N)) ⊆ ⋃ a : SUN N, ballOpen a := by
    intro g _
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j => ?_
    change ‖g.1 i j - g.1 i j‖ < h / 2
    rw [sub_self, norm_zero]
    linarith
  rcases isCompact_univ.elim_finite_subcover ballOpen hopen hcov with ⟨t, ht⟩
  refine ⟨insert (1 : SUN N) t, Finset.insert_nonempty _ _, fun g => ?_⟩
  have hmem := ht (Set.mem_univ g)
  rcases Set.mem_iUnion₂.mp hmem with ⟨a, hat, hga⟩
  refine ⟨a, Finset.mem_insert_of_mem hat, fun i j => ?_⟩
  have hij := (Set.mem_iInter.mp (Set.mem_iInter.mp hga i) j)
  change ‖g.1 i j - a.1 i j‖ ≤ h / 2
  exact le_of_lt hij

/-- Canonical nonempty finite `(h / 2)`-anchor dictionary on `SUN N` selected from
`exists_finiteSUNAnchorNet` for `h > 0` (and `{(1 : SUN N)}` when `h ≤ 0`). -/
noncomputable def canonicalFiniteSUNAnchorNet (N : ℕ) (h : ℝ) : Finset (SUN N) :=
  if hh : 0 < h then (exists_finiteSUNAnchorNet N hh).choose else {(1 : SUN N)}

theorem canonicalFiniteSUNAnchorNet_nonempty (N : ℕ) (h : ℝ) :
    (canonicalFiniteSUNAnchorNet N h).Nonempty := by
  unfold canonicalFiniteSUNAnchorNet
  split_ifs with hh
  · exact (exists_finiteSUNAnchorNet N hh).choose_spec.1
  · exact Finset.singleton_nonempty _

theorem canonicalFiniteSUNAnchorNet_covers (N : ℕ) {h : ℝ} (hh : 0 < h) (g : SUN N) :
    ∃ a ∈ canonicalFiniteSUNAnchorNet N h, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2 := by
  unfold canonicalFiniteSUNAnchorNet
  simp only [hh, ↓reduceDIte]
  exact (exists_finiteSUNAnchorNet N hh).choose_spec.2 g

/-- Convex hull `conv(SU(N)) ⊂ Matrix (Fin N) (Fin N) ℂ` of special unitary `N × N` matrices.
Closed under matrix multiplication and conjugate transposition `star`, with uniform entry bound
`‖M i j‖ ≤ 1` and real-trace bound `|M.trace.re| ≤ N`. -/
def InSUNConvexHull (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w : ι → ℝ) (u : ι → SUN N),
    (∀ α ∈ s, 0 ≤ w α) ∧ (∑ α ∈ s, w α = 1) ∧ M = ∑ α ∈ s, (w α : ℂ) • (u α).1

theorem inSUNConvexHull_sun {N : ℕ} (g : SUN N) : InSUNConvexHull N g.1 :=
  ⟨Unit, {()}, fun _ => 1, fun _ => g, fun _ _ => zero_le_one, by simp, by simp⟩

theorem InSUNConvexHull.of_star {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : InSUNConvexHull N M) : InSUNConvexHull N (star M) := by
  rcases hM with ⟨ι, s, w, u, hw_nn, hw_sum, rfl⟩
  refine ⟨ι, s, w, fun α => (u α)⁻¹, hw_nn, hw_sum, ?_⟩
  rw [star_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [star_smul]
  have hconj : star (w α : ℂ) = (w α : ℂ) := Complex.conj_ofReal (w α)
  rw [hconj]
  rfl

theorem InSUNConvexHull.mul {N : ℕ} {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ}
    (h₁ : InSUNConvexHull N M₁) (h₂ : InSUNConvexHull N M₂) :
    InSUNConvexHull N (M₁ * M₂) := by
  rcases h₁ with ⟨ι₁, s₁, w₁, u₁, hw₁, hs₁, rfl⟩
  rcases h₂ with ⟨ι₂, s₂, w₂, u₂, hw₂, hs₂, rfl⟩
  refine ⟨ι₁ × ι₂, s₁ ×ˢ s₂, fun p => w₁ p.1 * w₂ p.2, fun p => u₁ p.1 * u₂ p.2,
    fun p hp => mul_nonneg (hw₁ p.1 (Finset.mem_product.mp hp).1)
      (hw₂ p.2 (Finset.mem_product.mp hp).2), ?_, ?_⟩
  · rw [Finset.sum_product, ← Finset.sum_mul_sum, hs₁, hs₂, mul_one]
  · rw [Finset.sum_product, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    rfl

theorem InSUNConvexHull.entry_norm_le_one {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : InSUNConvexHull N M) (i j : Fin N) : ‖M i j‖ ≤ 1 := by
  rcases hM with ⟨ι, s, w, u, hw_nn, hw_sum, rfl⟩
  rw [matrix_finset_sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc
    ‖∑ α ∈ s, (w α : ℂ) * (u α).1 i j‖
        ≤ ∑ α ∈ s, ‖(w α : ℂ) * (u α).1 i j‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ s, w α := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hu : (u α).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          (Matrix.mem_specialUnitaryGroup_iff.mp (u α).2).1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn α hα)]
        calc w α * ‖(u α).1 i j‖
            ≤ w α * 1 := mul_le_mul_of_nonneg_left
                (entry_norm_le_one_of_mem_unitaryGroup hu i j) (hw_nn α hα)
          _ = w α := mul_one _
    _ = 1 := hw_sum

theorem InSUNConvexHull.abs_re_trace_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : InSUNConvexHull N M) : |M.trace.re| ≤ (N : ℝ) := by
  have htr : M.trace = ∑ i : Fin N, M i i := rfl
  refine (Complex.abs_re_le_norm M.trace).trans ?_
  rw [htr]
  calc
    ‖∑ i : Fin N, M i i‖ ≤ ∑ i : Fin N, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hM.entry_norm_le_one i i
    _ = (N : ℝ) := by simp

/-- Continuous nonnegative product-tent weight `ψ_{a, h}(g) = ∏_{i, j} max(0, h - ‖(g - a)_{i j}‖)`
centered at anchor `a : SUN N` with entrywise support radius `h`. -/
noncomputable def anchorTentWeight {N : ℕ} (h : ℝ) (a g : SUN N) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N, max 0 (h - ‖(g.1 - a.1) i j‖)

theorem continuous_anchorTentWeight {N : ℕ} (h : ℝ) (a : SUN N) :
    Continuous (anchorTentWeight h a) := by
  unfold anchorTentWeight
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  have hdiff : Continuous (fun g : SUN N => ‖(g.1 - a.1) i j‖) :=
    (((continuous_sun_entry_apply i j).sub continuous_const).norm)
  exact continuous_const.max (continuous_const.sub hdiff)

theorem anchorTentWeight_nonneg {N : ℕ} (h : ℝ) (a g : SUN N) :
    0 ≤ anchorTentWeight h a g :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => le_max_left 0 _

theorem anchorTentWeight_le_of_pos {N : ℕ} {h : ℝ} {a g : SUN N}
    (hpos : 0 < anchorTentWeight h a g) (i j : Fin N) :
    ‖(g.1 - a.1) i j‖ ≤ h := by
  by_contra hgt
  have hlt : h < ‖(g.1 - a.1) i j‖ := lt_of_not_ge hgt
  have hfac0 : max 0 (h - ‖(g.1 - a.1) i j‖) = 0 := max_eq_left (by linarith)
  have hrow0 : (∏ j' : Fin N, max 0 (h - ‖(g.1 - a.1) i j'‖)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hfac0
  have hall0 : anchorTentWeight h a g = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hrow0
  linarith

theorem anchorTentWeight_pos_of_half {N : ℕ} {h : ℝ} (hh : 0 < h) {a g : SUN N}
    (hball : ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2) :
    0 < anchorTentWeight h a g := by
  unfold anchorTentWeight
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  have hij := hball i j
  exact lt_of_lt_of_le (by linarith : 0 < h - ‖(g.1 - a.1) i j‖) (le_max_right 0 _)

theorem sum_anchorTentWeight_pos {N : ℕ} {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (g : SUN N) :
    0 < ∑ b ∈ 𝒜, anchorTentWeight h b g := by
  rcases hcover g with ⟨a, ha, hball⟩
  exact Finset.sum_pos' (fun b _ => anchorTentWeight_nonneg h b g)
    ⟨a, ha, anchorTentWeight_pos_of_half hh hball⟩

/-- Continuous partition-of-unity weight `φ_{𝒜, h, a}(g) = ψ_{a, h}(g) / ∑_{b ∈ 𝒜} ψ_{b, h}(g)`. -/
noncomputable def anchorPartitionWeight {N : ℕ} (𝒜 : Finset (SUN N)) (h : ℝ) (a g : SUN N) : ℝ :=
  anchorTentWeight h a g / ∑ b ∈ 𝒜, anchorTentWeight h b g

theorem continuous_anchorPartitionWeight {N : ℕ} {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (a : SUN N) :
    Continuous (anchorPartitionWeight 𝒜 h a) :=
  (continuous_anchorTentWeight h a).div
    (continuous_finsetSum 𝒜 fun b _ => continuous_anchorTentWeight h b)
    (fun g => ne_of_gt (sum_anchorTentWeight_pos hh hcover g))

theorem anchorPartitionWeight_nonneg {N : ℕ} {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (a g : SUN N) :
    0 ≤ anchorPartitionWeight 𝒜 h a g :=
  div_nonneg (anchorTentWeight_nonneg h a g)
    (le_of_lt (sum_anchorTentWeight_pos hh hcover g))

theorem sum_anchorPartitionWeight_eq_one {N : ℕ} {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (g : SUN N) :
    ∑ a ∈ 𝒜, anchorPartitionWeight 𝒜 h a g = 1 := by
  unfold anchorPartitionWeight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (sum_anchorTentWeight_pos hh hcover g))

theorem anchorPartitionWeight_le_of_pos {N : ℕ} {𝒜 : Finset (SUN N)} {h : ℝ}
    {a g : SUN N} (hpos : 0 < anchorPartitionWeight 𝒜 h a g) (i j : Fin N) :
    ‖(g.1 - a.1) i j‖ ≤ h := by
  unfold anchorPartitionWeight at hpos
  have hnum : 0 < anchorTentWeight h a g := by
    by_contra hnp
    have h0 : anchorTentWeight h a g = 0 :=
      le_antisymm (le_of_not_gt hnp) (anchorTentWeight_nonneg h a g)
    rw [h0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  exact anchorTentWeight_le_of_pos hnum i j

/-- **Continuous Finite-Anchor Partition-of-Unity Matrix Interpolant on `SU(N)`**:
`Π_{𝒜, h}(g) = ∑_{a ∈ 𝒜} φ_{𝒜, h, a}(g) • a.1 ∈ conv(SU(N))`, approximating `g.1` within
entrywise error `≤ h` across all `g : SUN N` while lying strictly in the finite-dimensional span
of `𝒜 : Finset (SUN N)`. -/
noncomputable def anchorInterpMatrix {N : ℕ} (𝒜 : Finset (SUN N)) (h : ℝ) (g : SUN N) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ a ∈ 𝒜, (anchorPartitionWeight 𝒜 h a g : ℂ) • a.1

theorem continuous_anchorInterpMatrix {N : ℕ} {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2) :
    Continuous (anchorInterpMatrix 𝒜 h) := by
  unfold anchorInterpMatrix
  exact continuous_finsetSum 𝒜 fun a _ =>
    (Complex.continuous_ofReal.comp (continuous_anchorPartitionWeight hh hcover a)).smul
      continuous_const

theorem inSUNConvexHull_anchorInterpMatrix {N : ℕ} {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (g : SUN N) :
    InSUNConvexHull N (anchorInterpMatrix 𝒜 h g) :=
  ⟨SUN N, 𝒜, fun a => anchorPartitionWeight 𝒜 h a g, id,
    fun a _ => anchorPartitionWeight_nonneg hh hcover a g,
    sum_anchorPartitionWeight_eq_one hh hcover g, rfl⟩

theorem anchorInterpMatrix_sub_entry_le {N : ℕ} {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (g : SUN N) (i j : Fin N) :
    ‖(anchorInterpMatrix 𝒜 h g - g.1) i j‖ ≤ h := by
  have hsum1 : ∑ a ∈ 𝒜, (anchorPartitionWeight 𝒜 h a g : ℂ) = 1 := by
    exact_mod_cast sum_anchorPartitionWeight_eq_one hh hcover g
  have hdecomp :
      (anchorInterpMatrix 𝒜 h g - g.1) i j =
        ∑ a ∈ 𝒜, (anchorPartitionWeight 𝒜 h a g : ℂ) * (a.1 i j - g.1 i j) := by
    unfold anchorInterpMatrix
    rw [Matrix.sub_apply, matrix_finset_sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum1, one_mul]
  rw [hdecomp]
  calc
    ‖∑ a ∈ 𝒜, (anchorPartitionWeight 𝒜 h a g : ℂ) * (a.1 i j - g.1 i j)‖
        ≤ ∑ a ∈ 𝒜, ‖(anchorPartitionWeight 𝒜 h a g : ℂ) * (a.1 i j - g.1 i j)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ a ∈ 𝒜, anchorPartitionWeight 𝒜 h a g * h := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hnn := anchorPartitionWeight_nonneg hh hcover a g
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
        by_cases hzero : anchorPartitionWeight 𝒜 h a g = 0
        · rw [hzero, zero_mul, zero_mul]
        · have hpos : 0 < anchorPartitionWeight 𝒜 h a g :=
            lt_of_le_of_ne hnn (Ne.symm hzero)
          have herr : ‖a.1 i j - g.1 i j‖ ≤ h := by
            rw [norm_sub_rev]
            exact anchorPartitionWeight_le_of_pos hpos i j
          exact mul_le_mul_of_nonneg_left herr hnn
    _ = (∑ a ∈ 𝒜, anchorPartitionWeight 𝒜 h a g) * h := (Finset.sum_mul _ _ _).symm
    _ = h := by rw [sum_anchorPartitionWeight_eq_one hh hcover g, one_mul]

/-! ### 4-Link `conv(SU(N))` Matrix Plaquette Trace Lipschitz Bound & `O(β N b³ h)` Retained-Interface
Shifted-Taylor Enclosure -/

/-- General 4-link matrix plaquette holonomy `M(e₁) M(e₂) M(e₃)ᴴ M(e₄)ᴴ` for link-matrix
assignments `M : Link4D L → Matrix (Fin N) (Fin N) ℂ`. -/
noncomputable def matrixPlaquetteHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (M : Link4D L → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette4D L) :
    Matrix (Fin N) (Fin N) ℂ :=
  M (p.1.1, p.1.2.1) *
    M (shiftSite p.1.1 p.1.2.1, p.1.2.2) *
    star (M (shiftSite p.1.1 p.1.2.2, p.1.2.1)) *
    star (M (p.1.1, p.1.2.2))

theorem matrixPlaquetteHolonomy_coe_eq {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    matrixPlaquetteHolonomy (fun e => (U e).1) p = (plaquetteHolonomy U p).1 := rfl

theorem matrixPlaquetteHolonomy_congr_plaquetteLinks {N : ℕ} {L : Fin 4 → ℕ}
    {M₁ M₂ : Link4D L → Matrix (Fin N) (Fin N) ℂ} (p : Plaquette4D L)
    (heq : ∀ e ∈ plaquetteLinks p, M₁ e = M₂ e) :
    matrixPlaquetteHolonomy M₁ p = matrixPlaquetteHolonomy M₂ p := by
  unfold matrixPlaquetteHolonomy
  rw [heq _ (by simp [plaquetteLinks]),
    heq _ (by simp [plaquetteLinks]),
    heq _ (by simp [plaquetteLinks]),
    heq _ (by simp [plaquetteLinks])]

theorem inSUNConvexHull_matrixPlaquetteHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    {M : Link4D L → Matrix (Fin N) (Fin N) ℂ} (p : Plaquette4D L)
    (hM : ∀ e ∈ plaquetteLinks p, InSUNConvexHull N (M e)) :
    InSUNConvexHull N (matrixPlaquetteHolonomy M p) := by
  unfold matrixPlaquetteHolonomy
  exact (((hM _ (by simp [plaquetteLinks])).mul
    (hM _ (by simp [plaquetteLinks]))).mul
    (hM _ (by simp [plaquetteLinks])).of_star).mul
    (hM _ (by simp [plaquetteLinks])).of_star

private theorem norm_trace_mul_conv_le {N : ℕ}
    (D W : Matrix (Fin N) (Fin N) ℂ) (hW : InSUNConvexHull N W)
    {h : ℝ} (hh : 0 ≤ h) (hD : ∀ i j : Fin N, ‖D i j‖ ≤ h) :
    ‖(D * W).trace‖ ≤ (N : ℝ) ^ 2 * h := by
  have htr : (D * W).trace = ∑ i : Fin N, ∑ j : Fin N, D i j * W j i := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply]
  rw [htr]
  calc
    ‖∑ i : Fin N, ∑ j : Fin N, D i j * W j i‖
        ≤ ∑ i : Fin N, ‖∑ j : Fin N, D i j * W j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖D i j * W j i‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, h := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        calc ‖D i j‖ * ‖W j i‖
            ≤ h * 1 := mul_le_mul (hD i j) (hW.entry_norm_le_one j i) (norm_nonneg _) hh
          _ = h := mul_one h
    _ = (N : ℝ) ^ 2 * h := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem norm_star_sub_entry {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖(star A - star B) i j‖ = ‖(A - B) j i‖ := by
  change ‖star (A j i) - star (B j i)‖ = ‖A j i - B j i‖
  rw [← star_sub, norm_star]

private theorem abs_re_trace_four_conv_sub_le {N : ℕ}
    (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Matrix (Fin N) (Fin N) ℂ)
    (hA₂ : InSUNConvexHull N A₂) (hA₃ : InSUNConvexHull N A₃) (hA₄ : InSUNConvexHull N A₄)
    (hB₁ : InSUNConvexHull N B₁) (hB₂ : InSUNConvexHull N B₂) (hB₃ : InSUNConvexHull N B₃)
    {h : ℝ} (hh : 0 ≤ h)
    (h1 : ∀ i j : Fin N, ‖(A₁ - B₁) i j‖ ≤ h)
    (h2 : ∀ i j : Fin N, ‖(A₂ - B₂) i j‖ ≤ h)
    (h3 : ∀ i j : Fin N, ‖(A₃ - B₃) i j‖ ≤ h)
    (h4 : ∀ i j : Fin N, ‖(A₄ - B₄) i j‖ ≤ h) :
    |((A₁ * A₂ * A₃ * A₄).trace.re) - ((B₁ * B₂ * B₃ * B₄).trace.re)| ≤
      4 * (N : ℝ) ^ 2 * h := by
  have htele :
      A₁ * A₂ * A₃ * A₄ - B₁ * B₂ * B₃ * B₄ =
        (A₁ - B₁) * (A₂ * A₃ * A₄) +
          B₁ * (A₂ - B₂) * (A₃ * A₄) +
          (B₁ * B₂) * (A₃ - B₃) * A₄ +
          (B₁ * B₂ * B₃) * (A₄ - B₄) := by
    noncomm_ring
  have htr_sub :
      (A₁ * A₂ * A₃ * A₄).trace - (B₁ * B₂ * B₃ * B₄).trace =
        ((A₁ - B₁) * (A₂ * A₃ * A₄)).trace +
          ((A₂ - B₂) * (A₃ * A₄ * B₁)).trace +
          ((A₃ - B₃) * (A₄ * B₁ * B₂)).trace +
          ((A₄ - B₄) * (B₁ * B₂ * B₃)).trace := by
    rw [← Matrix.trace_sub, htele, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hc2 : (B₁ * (A₂ - B₂) * (A₃ * A₄)).trace =
        ((A₂ - B₂) * (A₃ * A₄ * B₁)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm B₁, Matrix.mul_assoc]
    have hc3 : ((B₁ * B₂) * (A₃ - B₃) * A₄).trace =
        ((A₃ - B₃) * (A₄ * B₁ * B₂)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (B₁ * B₂), Matrix.mul_assoc,
        ← Matrix.mul_assoc A₄]
    have hc4 : ((B₁ * B₂ * B₃) * (A₄ - B₄)).trace =
        ((A₄ - B₄) * (B₁ * B₂ * B₃)).trace :=
      Matrix.trace_mul_comm _ _
    rw [hc2, hc3, hc4]
  have hre_eq :
      ((A₁ * A₂ * A₃ * A₄).trace.re) - ((B₁ * B₂ * B₃ * B₄).trace.re) =
        ((A₁ * A₂ * A₃ * A₄).trace - (B₁ * B₂ * B₃ * B₄).trace).re := rfl
  rw [hre_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [htr_sub]
  have hn1 := norm_trace_mul_conv_le (A₁ - B₁) (A₂ * A₃ * A₄) ((hA₂.mul hA₃).mul hA₄) hh h1
  have hn2 := norm_trace_mul_conv_le (A₂ - B₂) (A₃ * A₄ * B₁) ((hA₃.mul hA₄).mul hB₁) hh h2
  have hn3 := norm_trace_mul_conv_le (A₃ - B₃) (A₄ * B₁ * B₂) ((hA₄.mul hB₁).mul hB₂) hh h3
  have hn4 := norm_trace_mul_conv_le (A₄ - B₄) (B₁ * B₂ * B₃) ((hB₁.mul hB₂).mul hB₃) hh h4
  have htri1 := norm_add_le
    (((A₁ - B₁) * (A₂ * A₃ * A₄)).trace +
      ((A₂ - B₂) * (A₃ * A₄ * B₁)).trace +
      ((A₃ - B₃) * (A₄ * B₁ * B₂)).trace)
    (((A₄ - B₄) * (B₁ * B₂ * B₃)).trace)
  have htri2 := norm_add_le
    (((A₁ - B₁) * (A₂ * A₃ * A₄)).trace +
      ((A₂ - B₂) * (A₃ * A₄ * B₁)).trace)
    (((A₃ - B₃) * (A₄ * B₁ * B₂)).trace)
  have htri3 := norm_add_le
    (((A₁ - B₁) * (A₂ * A₃ * A₄)).trace)
    (((A₂ - B₂) * (A₃ * A₄ * B₁)).trace)
  linarith

/-- **4-Link `conv(SU(N))` Plaquette Trace Lipschitz Bound**:
For any two `conv(SU(N))`-valued link-matrix assignments `M₁, M₂` differing entrywise by `≤ h`
on the 4 boundary links of plaquette `p`, their normalized plaquette real traces differ by at most
`4 * N * h`. -/
theorem abs_re_trace_matrixPlaquetteHolonomy_sub_le {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    {M₁ M₂ : Link4D L → Matrix (Fin N) (Fin N) ℂ} (p : Plaquette4D L)
    (hM₁ : ∀ e ∈ plaquetteLinks p, InSUNConvexHull N (M₁ e))
    (hM₂ : ∀ e ∈ plaquetteLinks p, InSUNConvexHull N (M₂ e))
    {h : ℝ} (hh : 0 ≤ h)
    (hlink : ∀ e ∈ plaquetteLinks p, ∀ i j : Fin N, ‖(M₁ e - M₂ e) i j‖ ≤ h) :
    |((matrixPlaquetteHolonomy M₁ p).trace.re) / (N : ℝ) -
        ((matrixPlaquetteHolonomy M₂ p).trace.re) / (N : ℝ)| ≤ 4 * (N : ℝ) * h := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 := abs_re_trace_four_conv_sub_le
    (M₁ (p.1.1, p.1.2.1)) (M₁ (shiftSite p.1.1 p.1.2.1, p.1.2.2))
    (star (M₁ (shiftSite p.1.1 p.1.2.2, p.1.2.1))) (star (M₁ (p.1.1, p.1.2.2)))
    (M₂ (p.1.1, p.1.2.1)) (M₂ (shiftSite p.1.1 p.1.2.1, p.1.2.2))
    (star (M₂ (shiftSite p.1.1 p.1.2.2, p.1.2.1))) (star (M₂ (p.1.1, p.1.2.2)))
    (hM₁ _ (by simp [plaquetteLinks]))
    (hM₁ _ (by simp [plaquetteLinks])).of_star
    (hM₁ _ (by simp [plaquetteLinks])).of_star
    (hM₂ _ (by simp [plaquetteLinks]))
    (hM₂ _ (by simp [plaquetteLinks]))
    (hM₂ _ (by simp [plaquetteLinks])).of_star
    hh
    (hlink _ (by simp [plaquetteLinks]))
    (hlink _ (by simp [plaquetteLinks]))
    (fun i j => by rw [norm_star_sub_entry]; exact hlink _ (by simp [plaquetteLinks]) j i)
    (fun i j => by rw [norm_star_sub_entry]; exact hlink _ (by simp [plaquetteLinks]) j i)
  have hsub_div :
      ((matrixPlaquetteHolonomy M₁ p).trace.re) / (N : ℝ) -
        ((matrixPlaquetteHolonomy M₂ p).trace.re) / (N : ℝ) =
      (((matrixPlaquetteHolonomy M₁ p).trace.re) -
        ((matrixPlaquetteHolonomy M₂ p).trace.re)) / (N : ℝ) := by ring
  rw [hsub_div, abs_div, abs_of_pos hNr_pos, div_le_iff₀ hNr_pos]
  unfold matrixPlaquetteHolonomy
  linarith

theorem abs_re_trace_plaquetteHolonomy_sub_le {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (U₁ U₂ : GaugeConfig N L) (p : Plaquette4D L) {h : ℝ} (hh : 0 ≤ h)
    (hlink : ∀ e ∈ plaquetteLinks p, ∀ i j : Fin N, ‖((U₁ e).1 - (U₂ e).1) i j‖ ≤ h) :
    |((plaquetteHolonomy U₁ p).1.trace.re) / (N : ℝ) -
        ((plaquetteHolonomy U₂ p).1.trace.re) / (N : ℝ)| ≤ 4 * (N : ℝ) * h :=
  abs_re_trace_matrixPlaquetteHolonomy_sub_le hN p
    (fun e _ => inSUNConvexHull_sun (U₁ e))
    (fun e _ => inSUNConvexHull_sun (U₂ e)) hh hlink

/-- Shifted non-negative plaquette exponent `β * (1 + Re Tr(U_p(M)) / N) ∈ [0, 2 β]` for
`conv(SU(N))`-valued link-matrix assignments `M`. -/
noncomputable def shiftedMatrixPlaquetteArg {N : ℕ} {L : Fin 4 → ℕ}
    (β : ℝ) (M : Link4D L → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette4D L) : ℝ :=
  β * (1 + ((matrixPlaquetteHolonomy M p).trace.re) / (N : ℝ))

theorem shiftedMatrixPlaquetteArg_coe_eq {N : ℕ} {L : Fin 4 → ℕ}
    (β : ℝ) (U : GaugeConfig N L) (p : Plaquette4D L) :
    shiftedMatrixPlaquetteArg β (fun e => (U e).1) p = shiftedPlaquetteArg β U p := rfl

theorem shiftedMatrixPlaquetteArg_bounds {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    {β : ℝ} (hβ : 0 ≤ β) {M : Link4D L → Matrix (Fin N) (Fin N) ℂ} (p : Plaquette4D L)
    (hM : ∀ e ∈ plaquetteLinks p, InSUNConvexHull N (M e)) :
    0 ≤ shiftedMatrixPlaquetteArg β M p ∧ shiftedMatrixPlaquetteArg β M p ≤ 2 * β := by
  unfold shiftedMatrixPlaquetteArg
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |((matrixPlaquetteHolonomy M p).trace.re) / (N : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
    exact (inSUNConvexHull_matrixPlaquetteHolonomy p hM).abs_re_trace_le
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨mul_nonneg hβ (by linarith), by nlinarith⟩

/-- **Retained-Interface Finite-Anchor Link-Matrix Configuration**:
Applies the continuous finite-anchor partition-of-unity interpolant `anchorInterpMatrix 𝒜 h`
**only** on the `O(b³)` retained 3D block-boundary interface links `e ∈ S_ret`, while preserving
the **exact continuous `SU(N)` matrix `(U e).1`** on every discarded 4D bulk interior link
`e ∉ S_ret` (`O(b⁴)` links, zero discretization error). -/
noncomputable def interfaceAnchorConfig {N : ℕ} {L : Fin 4 → ℕ}
    (S_ret : Finset (Link4D L)) (𝒜 : Finset (SUN N)) (h : ℝ)
    (U : GaugeConfig N L) (e : Link4D L) : Matrix (Fin N) (Fin N) ℂ :=
  by
    classical
    exact if e ∈ S_ret then anchorInterpMatrix 𝒜 h (U e) else (U e).1

theorem interfaceAnchorConfig_mem {N : ℕ} {L : Fin 4 → ℕ}
    (S_ret : Finset (Link4D L)) (𝒜 : Finset (SUN N)) (h : ℝ)
    (U : GaugeConfig N L) {e : Link4D L} (he : e ∈ S_ret) :
    interfaceAnchorConfig S_ret 𝒜 h U e = anchorInterpMatrix 𝒜 h (U e) := by
  classical
  unfold interfaceAnchorConfig
  simp [he]

theorem interfaceAnchorConfig_not_mem {N : ℕ} {L : Fin 4 → ℕ}
    (S_ret : Finset (Link4D L)) (𝒜 : Finset (SUN N)) (h : ℝ)
    (U : GaugeConfig N L) {e : Link4D L} (he : e ∉ S_ret) :
    interfaceAnchorConfig S_ret 𝒜 h U e = (U e).1 := by
  classical
  unfold interfaceAnchorConfig
  simp [he]

theorem inSUNConvexHull_interfaceAnchorConfig {N : ℕ} {L : Fin 4 → ℕ}
    (S_ret : Finset (Link4D L)) {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (U : GaugeConfig N L) (e : Link4D L) :
    InSUNConvexHull N (interfaceAnchorConfig S_ret 𝒜 h U e) := by
  by_cases he : e ∈ S_ret
  · rw [interfaceAnchorConfig_mem S_ret 𝒜 h U he]
    exact inSUNConvexHull_anchorInterpMatrix hh hcover (U e)
  · rw [interfaceAnchorConfig_not_mem S_ret 𝒜 h U he]
    exact inSUNConvexHull_sun (U e)

theorem continuous_interfaceAnchorConfig_apply {N : ℕ} {L : Fin 4 → ℕ}
    (S_ret : Finset (Link4D L)) {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (e : Link4D L) :
    Continuous (fun U : GaugeConfig N L => interfaceAnchorConfig S_ret 𝒜 h U e) := by
  by_cases he : e ∈ S_ret
  · simp_rw [interfaceAnchorConfig_mem S_ret 𝒜 h _ he]
    exact (continuous_anchorInterpMatrix hh hcover).comp (continuous_apply e)
  · simp_rw [interfaceAnchorConfig_not_mem S_ret 𝒜 h _ he]
    exact continuous_subtype_val.comp (continuous_apply e)

/-- **Concrete Positive Shifted-Taylor + Finite-Anchor 3D-Interface Patch Weight**:
`W_{m, 𝒜, h}(U) = ∏_{p ∈ P_inc} truncExpPoly m (shiftedMatrixPlaquetteArg β (interfaceAnchorConfig S_ret 𝒜 h U) p)`.
Continuous, strictly `≥ 1`, polynomial of degree `≤ 4 m` in `(U e).1, star (U e).1` on all `O(b⁴)`
discarded 4D bulk links `e ∉ S_ret`, and spanned by the finite partition-of-unity algebra of
`𝒜 : Finset (SUN N)` on the `O(b³)` retained 3D interface links `e ∈ S_ret`. -/
noncomputable def posTaylorAnchorInterfaceWeight {N : ℕ} {L : Fin 4 → ℕ}
    (P_inc : Finset (Plaquette4D L)) (S_ret : Finset (Link4D L))
    (𝒜 : Finset (SUN N)) (h β : ℝ) (m : ℕ) (U : GaugeConfig N L) : ℝ :=
  ∏ p ∈ P_inc,
    truncExpPoly m (shiftedMatrixPlaquetteArg β (interfaceAnchorConfig S_ret 𝒜 h U) p)

theorem one_le_posTaylorAnchorInterfaceWeight {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (P_inc : Finset (Plaquette4D L)) (S_ret : Finset (Link4D L))
    {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (U : GaugeConfig N L) :
    1 ≤ posTaylorAnchorInterfaceWeight P_inc S_ret 𝒜 h β m U := by
  unfold posTaylorAnchorInterfaceWeight
  have h1 : (1 : ℝ) = ∏ _p ∈ P_inc, (1 : ℝ) := by simp
  rw [h1]
  refine finset_prod_le_prod_real P_inc _ _ (fun _ _ => zero_le_one) fun p _ =>
    one_le_truncExpPoly m ?_
  exact (shiftedMatrixPlaquetteArg_bounds hN hβ p
    (fun e _ => inSUNConvexHull_interfaceAnchorConfig S_ret hh hcover U e)).1

theorem posTaylorAnchorInterfaceWeight_pos {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (P_inc : Finset (Plaquette4D L)) (S_ret : Finset (Link4D L))
    {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (U : GaugeConfig N L) :
    0 < posTaylorAnchorInterfaceWeight P_inc S_ret 𝒜 h β m U :=
  lt_of_lt_of_le zero_lt_one
    (one_le_posTaylorAnchorInterfaceWeight hN P_inc S_ret hh hcover hβ m U)

theorem continuous_posTaylorAnchorInterfaceWeight {N : ℕ} {L : Fin 4 → ℕ}
    (P_inc : Finset (Plaquette4D L)) (S_ret : Finset (Link4D L))
    {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (β : ℝ) (m : ℕ) :
    Continuous (posTaylorAnchorInterfaceWeight P_inc S_ret 𝒜 h β m) := by
  unfold posTaylorAnchorInterfaceWeight
  refine continuous_finsetProd P_inc fun p _ => (continuous_truncExpPoly m).comp ?_
  unfold shiftedMatrixPlaquetteArg
  refine continuous_const.mul (continuous_const.add (Continuous.div_const ?_ (N : ℝ)))
  have hc1 := continuous_interfaceAnchorConfig_apply S_ret hh hcover (p.1.1, p.1.2.1)
  have hc2 := continuous_interfaceAnchorConfig_apply S_ret hh hcover (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  have hc3 := (continuous_interfaceAnchorConfig_apply S_ret hh hcover
    (shiftSite p.1.1 p.1.2.2, p.1.2.1)).star
  have hc4 := (continuous_interfaceAnchorConfig_apply S_ret hh hcover (p.1.1, p.1.2.2)).star
  have hhol : Continuous (fun U : GaugeConfig N L =>
      matrixPlaquetteHolonomy (interfaceAnchorConfig S_ret 𝒜 h U) p) := by
    unfold matrixPlaquetteHolonomy
    exact ((hc1.mul hc2).mul hc3).mul hc4
  have hsum : (fun U : GaugeConfig N L =>
      ((matrixPlaquetteHolonomy (interfaceAnchorConfig S_ret 𝒜 h U) p).trace.re)) =
      fun U => ∑ i : Fin N,
        (((matrixPlaquetteHolonomy (interfaceAnchorConfig S_ret 𝒜 h U) p) i i).re) := by
    funext U
    change Complex.reAddGroupHom
      (∑ i : Fin N, (matrixPlaquetteHolonomy (interfaceAnchorConfig S_ret 𝒜 h U) p) i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (hentry.comp hhol)

/-- **Pointwise Two-Sided Patch Boltzmann Enclosure for `posTaylorAnchorInterfaceWeight`**:
For `0 ≤ β`, `4 * e * β ≤ m + 1`, `h > 0`, and any finite `(h / 2)`-anchor dictionary
`𝒜 : Finset (SUN N)` on `SUN N`, across all patch configurations `spliceRegionCfg R U v`,
`exp(-κ) * C_ext * W_{m, 𝒜, h} ≤ boltzmannWeight β ≤ exp(κ) * C_ext * W_{m, 𝒜, h}`
with `κ = 24 * β * N * S_ret.card * h + (regionIncidentPlaquettes R).card * (1 / 2)^m`, incurring
**zero** discretization error on all `O(b⁴)` discarded 4D bulk links outside `S_ret`! -/
theorem boltzmannWeight_posTaylorAnchorInterfaceWeight_splice_sandwich
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (R S_ret : Finset (Link4D L))
    {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hdeg : 4 * Real.exp 1 * β ≤ (m : ℝ) + 1)
    (U : GaugeConfig N L) :
    let P_inc := regionIncidentPlaquettes R
    let κ : ℝ := 24 * β * (N : ℝ) * (S_ret.card : ℝ) * h +
      (P_inc.card : ℝ) * ((1 / 2 : ℝ) ^ m)
    ∃ C_ext : ℝ, 0 < C_ext ∧
      ∀ v : RegionSub R → SUN N,
        Real.exp (-κ) * C_ext *
            posTaylorAnchorInterfaceWeight P_inc S_ret 𝒜 h β m (spliceRegionCfg R U v) ≤
          boltzmannWeight β (spliceRegionCfg R U v) ∧
        boltzmannWeight β (spliceRegionCfg R U v) ≤
          Real.exp κ * C_ext *
            posTaylorAnchorInterfaceWeight P_inc S_ret 𝒜 h β m (spliceRegionCfg R U v) := by
  classical
  intro P_inc κ
  let extSum : ℝ :=
    ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ P_inc),
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
  let C_ext : ℝ := Real.exp (-β * extSum - 2 * β * (P_inc.card : ℝ))
  refine ⟨C_ext, Real.exp_pos _, fun v => ?_⟩
  set V := spliceRegionCfg R U v
  let MV : Link4D L → Matrix (Fin N) (Fin N) ℂ := interfaceAnchorConfig S_ret 𝒜 h V
  have hbw_eq : boltzmannWeight β V = C_ext * ∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p) := by
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Plaquette4D L))
        (fun p => p ∈ P_inc)
        (fun p => (1 - ((plaquetteHolonomy V p).1.trace.re) / (N : ℝ)))).symm
    have hin : Finset.univ.filter (fun p : Plaquette4D L => p ∈ P_inc) = P_inc := by
      ext p; simp
    have hout :
        (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => ¬p ∈ P_inc),
          (1 - ((plaquetteHolonomy V p).1.trace.re) / (N : ℝ))) = extSum := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_not : p ∉ P_inc := (Finset.mem_filter.mp hp).2
      have hhol : plaquetteHolonomy V p = plaquetteHolonomy U p := by
        refine plaquetteHolonomy_congr_plaquetteLinks p fun e hep => ?_
        have he_not : e ∉ R := fun heR => hp_not (mem_regionIncidentPlaquettes_iff.mpr ⟨e, hep, heR⟩)
        exact spliceRegionCfg_apply_not_mem R U v he_not
      rw [hhol]
    have hact_in :
        -β * (∑ p ∈ P_inc, (1 - ((plaquetteHolonomy V p).1.trace.re) / (N : ℝ))) =
          -2 * β * (P_inc.card : ℝ) + ∑ p ∈ P_inc, shiftedPlaquetteArg β V p := by
      have hterm : ∀ p : Plaquette4D L,
          -β * (1 - ((plaquetteHolonomy V p).1.trace.re) / (N : ℝ)) =
            (-2 * β) + shiftedPlaquetteArg β V p := fun p => by
        unfold shiftedPlaquetteArg; ring
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    unfold boltzmannWeight wilsonAction
    rw [hsplit, hin, hout, ← Real.exp_sum]
    dsimp only [C_ext]
    rw [← Real.exp_add]
    congr 1
    linarith [hact_in]
  have hdiff_sum :
      |(∑ p ∈ P_inc, shiftedPlaquetteArg β V p) -
          (∑ p ∈ P_inc, shiftedMatrixPlaquetteArg β MV p)| ≤
        24 * β * (N : ℝ) * (S_ret.card : ℝ) * h := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    let P_ret := regionIncidentPlaquettes S_ret
    have hsub_zero :
        (∑ p ∈ P_inc, |shiftedPlaquetteArg β V p - shiftedMatrixPlaquetteArg β MV p|) ≤
          ∑ p ∈ P_ret, |shiftedPlaquetteArg β V p - shiftedMatrixPlaquetteArg β MV p| := by
      have hfilter :
          (∑ p ∈ P_inc, |shiftedPlaquetteArg β V p - shiftedMatrixPlaquetteArg β MV p|) =
            ∑ p ∈ P_inc.filter (fun p => p ∈ P_ret),
              |shiftedPlaquetteArg β V p - shiftedMatrixPlaquetteArg β MV p| := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp_inc hp_not => ?_
        have hnot_ret : p ∉ P_ret := fun hm =>
          hp_not (Finset.mem_filter.mpr ⟨hp_inc, hm⟩)
        have hhol : matrixPlaquetteHolonomy MV p = (plaquetteHolonomy V p).1 := by
          rw [← matrixPlaquetteHolonomy_coe_eq V p]
          refine matrixPlaquetteHolonomy_congr_plaquetteLinks p fun e hep => ?_
          exact interfaceAnchorConfig_not_mem S_ret 𝒜 h V
            (fun he_s => hnot_ret (mem_regionIncidentPlaquettes_iff.mpr ⟨e, hep, he_s⟩))
        unfold shiftedMatrixPlaquetteArg shiftedPlaquetteArg
        rw [hhol, sub_self, abs_zero]
      rw [hfilter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ => abs_nonneg _)
    refine le_trans hsub_zero ?_
    calc
      (∑ p ∈ P_ret, |shiftedPlaquetteArg β V p - shiftedMatrixPlaquetteArg β MV p|)
          ≤ ∑ _p ∈ P_ret, (4 * β * (N : ℝ) * h) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have heq : shiftedPlaquetteArg β V p - shiftedMatrixPlaquetteArg β MV p =
                β * (((plaquetteHolonomy V p).1.trace.re) / (N : ℝ) -
                  ((matrixPlaquetteHolonomy MV p).trace.re) / (N : ℝ)) := by
              unfold shiftedPlaquetteArg shiftedMatrixPlaquetteArg; ring
            rw [heq, abs_mul, abs_of_nonneg hβ, abs_sub_comm]
            have hpl := abs_re_trace_matrixPlaquetteHolonomy_sub_le hN p
              (fun e _ => inSUNConvexHull_interfaceAnchorConfig S_ret hh hcover V e)
              (fun e _ => inSUNConvexHull_sun (V e))
              (le_of_lt hh) fun e _ i j => by
                by_cases hes : e ∈ S_ret
                · have hmem := interfaceAnchorConfig_mem S_ret 𝒜 h V hes
                  have hsub : (MV e - (V e).1) i j =
                      (anchorInterpMatrix 𝒜 h (V e) - (V e).1) i j := by
                    change (interfaceAnchorConfig S_ret 𝒜 h V e - (V e).1) i j = _
                    rw [hmem]
                  rw [hsub]
                  exact anchorInterpMatrix_sub_entry_le hh hcover (V e) i j
                · have hnot := interfaceAnchorConfig_not_mem S_ret 𝒜 h V hes
                  have hsub : (MV e - (V e).1) i j = 0 := by
                    change (interfaceAnchorConfig S_ret 𝒜 h V e - (V e).1) i j = 0
                    rw [hnot, sub_self, Matrix.zero_apply]
                  rw [hsub, norm_zero]
                  exact le_of_lt hh
            rw [matrixPlaquetteHolonomy_coe_eq] at hpl
            calc β * |((matrixPlaquetteHolonomy MV p).trace.re) / (N : ℝ) -
                    ((plaquetteHolonomy V p).1.trace.re) / (N : ℝ)|
                ≤ β * (4 * (N : ℝ) * h) := mul_le_mul_of_nonneg_left hpl hβ
              _ = 4 * β * (N : ℝ) * h := by ring
      _ = (P_ret.card : ℝ) * (4 * β * (N : ℝ) * h) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * (S_ret.card : ℝ)) * (4 * β * (N : ℝ) * h) := by
          have hc : (P_ret.card : ℝ) ≤ 6 * (S_ret.card : ℝ) := by
            exact_mod_cast card_regionIncidentPlaquettes_le_six_mul_card S_ret
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 24 * β * (N : ℝ) * (S_ret.card : ℝ) * h := by ring
  have htay := prod_truncExpPoly_sandwich P_inc m (fun p => shiftedMatrixPlaquetteArg β MV p)
    (fun p _ => (shiftedMatrixPlaquetteArg_bounds hN hβ p
      (fun e _ => inSUNConvexHull_interfaceAnchorConfig S_ret hh hcover V e)).1)
    (fun p _ => by
      have h2b := (shiftedMatrixPlaquetteArg_bounds hN hβ p
        (fun e _ => inSUNConvexHull_interfaceAnchorConfig S_ret hh hcover V e)).2
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith)
  set δ_ret : ℝ := 24 * β * (N : ℝ) * (S_ret.card : ℝ) * h
  set δ_tay : ℝ := (P_inc.card : ℝ) * ((1 / 2 : ℝ) ^ m)
  have hκ_eq : κ = δ_ret + δ_tay := rfl
  have hexp_prod_V : (∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p)) =
      Real.exp (∑ p ∈ P_inc, shiftedPlaquetteArg β V p) := (Real.exp_sum _ _).symm
  have hexp_prod_M : (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) =
      Real.exp (∑ p ∈ P_inc, shiftedMatrixPlaquetteArg β MV p) := (Real.exp_sum _ _).symm
  rcases abs_le.mp hdiff_sum with ⟨hd_lo, hd_hi⟩
  have hV_ge_M :
      Real.exp (-δ_ret) * (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) ≤
        (∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p)) := by
    rw [hexp_prod_M, hexp_prod_V, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hV_le_M :
      (∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p)) ≤
        Real.exp δ_ret * (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) := by
    rw [hexp_prod_M, hexp_prod_V, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hW_pos : 0 ≤ posTaylorAnchorInterfaceWeight P_inc S_ret 𝒜 h β m V :=
    le_of_lt (posTaylorAnchorInterfaceWeight_pos hN P_inc S_ret hh hcover hβ m V)
  have hC_pos : 0 < C_ext := Real.exp_pos _
  rw [hbw_eq]
  unfold posTaylorAnchorInterfaceWeight
  have hMV_def : interfaceAnchorConfig S_ret 𝒜 h V = MV := rfl
  rw [hMV_def]
  constructor
  · have h1 : Real.exp (-κ) * (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p)) ≤
        (∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p)) := by
      have h2 : Real.exp (-κ) ≤ Real.exp (-δ_ret) := by
        rw [hκ_eq]; exact Real.exp_le_exp.mpr (by
          have : 0 ≤ δ_tay := by positivity
          linarith)
      calc Real.exp (-κ) * (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p))
          ≤ Real.exp (-δ_ret) * (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p)) :=
            mul_le_mul_of_nonneg_right h2 hW_pos
        _ ≤ Real.exp (-δ_ret) * (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) :=
            mul_le_mul_of_nonneg_left htay.2 (le_of_lt (Real.exp_pos _))
        _ ≤ (∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p)) := hV_ge_M
    calc Real.exp (-κ) * C_ext * (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p))
        = C_ext * (Real.exp (-κ) * (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p))) := by ring
      _ ≤ C_ext * (∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
  · have h1 : (∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p)) ≤
        Real.exp κ * (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p)) := by
      have hcancel :
          Real.exp (δ_ret + δ_tay) *
            (Real.exp (-δ_tay) * (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p))) =
          Real.exp δ_ret * (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) := by
        calc Real.exp (δ_ret + δ_tay) *
              (Real.exp (-δ_tay) * (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)))
            = (Real.exp (δ_ret + δ_tay) * Real.exp (-δ_tay)) *
                (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) := by ring
          _ = Real.exp ((δ_ret + δ_tay) + (-δ_tay)) *
                (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) := by rw [← Real.exp_add]
          _ = Real.exp δ_ret * (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) := by
                congr 2; ring
      rw [hκ_eq]
      have htay_ge : Real.exp (-δ_tay) * (∏ p ∈ P_inc, Real.exp (shiftedMatrixPlaquetteArg β MV p)) ≤
          (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p)) := by
        simpa [δ_tay, neg_mul] using htay.1
      have hm2 := mul_le_mul_of_nonneg_left htay_ge (le_of_lt (Real.exp_pos (δ_ret + δ_tay)))
      linarith [hV_le_M, hcancel, hm2]
    calc C_ext * (∏ p ∈ P_inc, Real.exp (shiftedPlaquetteArg β V p))
        ≤ C_ext * (Real.exp κ * (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p))) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
      _ = Real.exp κ * C_ext * (∏ p ∈ P_inc, truncExpPoly m (shiftedMatrixPlaquetteArg β MV p)) := by ring

/-! ### Boundary-Reduced Weighted-Model Enclosure (Reusing `weightedRegionProject` from
`PositiveLyapunovAndArbitraryDensityPatchShellBridge`) & Continuum OS Mass-Gap Master Bridge -/

/-- General positive-weight conditional partition denominator on `RegionSub S → SUN N`. -/
noncomputable def weightedRegionDenom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (S : Finset (Link4D L)) (U : GaugeConfig N L) : ℝ :=
  ∫ v : RegionSub S → SUN N, W (spliceRegionCfg S U v) ∂(regionHaar N S)

theorem weightedRegionDenom_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    (S : Finset (Link4D L)) (U : GaugeConfig N L) :
    0 < weightedRegionDenom W S U := by
  unfold weightedRegionDenom
  let g : (RegionSub S → SUN N) → ℝ := fun v => W (spliceRegionCfg S U v)
  have hg_cont : Continuous g := hW_cont.comp (continuous_spliceRegionCfg_right S U)
  have hg_nn : 0 ≤ g := fun v => le_of_lt (hW_pos _)
  have hg_ne : g (fun _ => 1) ≠ 0 := ne_of_gt (hW_pos _)
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hg_nn hg_ne

private theorem weightedRegionProject_eq_div_denom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (S : Finset (Link4D L))
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    weightedRegionProject W S f U =
      (∫ v : RegionSub S → SUN N,
          f (spliceRegionCfg S U v) * W (spliceRegionCfg S U v) ∂(regionHaar N S)) /
        weightedRegionDenom W S U := by
  unfold weightedRegionProject regionGibbsProject regionGibbsDenom weightedRegionDenom
  have hbw0 : ∀ U' : GaugeConfig N L, boltzmannWeight 0 U' = 1 := fun U' => by
    unfold boltzmannWeight wilsonAction; simp
  simp only [hbw0, mul_one]
  have hd0 : (∫ _v : RegionSub S → SUN N, (1 : ℝ) ∂(regionHaar N S)) ≠ 0 := by
    have hp := regionGibbsDenom_pos S 0 U
    unfold regionGibbsDenom at hp
    simp only [hbw0] at hp
    exact ne_of_gt hp
  by_cases hdw : (∫ v : RegionSub S → SUN N, W (spliceRegionCfg S U v) ∂(regionHaar N S)) = 0
  · simp [hdw]
  · field_simp [hd0, hdw]

theorem weightedRegionProject_idem {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    (S : Finset (Link4D L)) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    weightedRegionProject W S (weightedRegionProject W S f) U =
      weightedRegionProject W S f U :=
  weightedRegionProject_of_compl hW_cont hW_pos S
    (fun _ _ heq => weightedRegionProject_congr_compl W S f heq) U

theorem weightedRegionProject_residual_eq_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    (S : Finset (Link4D L)) {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    weightedRegionProject W S (weightedRegionResidual W S f) U = 0 := by
  unfold weightedRegionResidual
  rw [weightedRegionProject_sub hW_cont S hf (continuous_weightedRegionProject hW_cont hW_pos S hf) U,
    weightedRegionProject_idem hW_cont hW_pos S f U, sub_self]

/-- **Boundary-Reduced Weighted-Model Joint Patch-Shell Coercivity Predicate**:
Requires the `(J)` quadratic inequality under the local patch weights `Wfam z` **only** on
continuous globally `SU(N)` gauge-invariant observables `f` that depend solely on the `O(b³)`
retained 3D block-boundary interface links `patchRetainedBoundaryLinks L k z` and frozen exterior
links outside `patchShellLinks L k z` (independent of all `O(b⁴)` discarded 4D bulk interior links
`patchDiscardedInteriorLinks L k z`). -/
def HasWeightedBoundaryReducedJointPatchShellCoercivity
    (N : ℕ) (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (Wfam : BlockGrid4D k → GaugeConfig N L → ℝ) (θ : ℝ) : Prop :=
  ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
    Continuous f →
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U) →
    (∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
    ∀ U : GaugeConfig N L,
      θ * weightedRegionProject (Wfam z) (patchShellLinks L k z)
          (weightedPatchQuadY L k (Wfam z) z f) U ≤
        weightedRegionProject (Wfam z) (patchShellLinks L k z)
          (fun U' =>
            (weightedPatchOpX L k (Wfam z) z f U') ^ 2 +
              ((1 : ℝ) / 1000) * weightedPatchQuadX L k (Wfam z) z f U' +
              ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k (Wfam z) z f U') U

private theorem weighted_vs_wilson_project_sandwich
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β : ℝ) {κ : ℝ}
    {U : GaugeConfig N L} {C_ext : ℝ} (_hC : 0 < C_ext)
    (hsand : ∀ v : RegionSub R → SUN N,
      Real.exp (-κ) * C_ext * W (spliceRegionCfg R U v) ≤
          boltzmannWeight β (spliceRegionCfg R U v) ∧
        boltzmannWeight β (spliceRegionCfg R U v) ≤
          Real.exp κ * C_ext * W (spliceRegionCfg R U v))
    (w : RegionSub R → SUN N)
    {g : GaugeConfig N L → ℝ} (hg : Continuous g) (hnn : ∀ V, 0 ≤ g V) :
    let U' := spliceRegionCfg R U w
    Real.exp (-2 * κ) * weightedRegionProject W S g U' ≤ regionGibbsProject S β g U' ∧
      regionGibbsProject S β g U' ≤ Real.exp (2 * κ) * weightedRegionProject W S g U' := by
  intro U'
  have hsub_sand : ∀ v_S : RegionSub S → SUN N,
      Real.exp (-κ) * C_ext * W (spliceRegionCfg S U' v_S) ≤
          boltzmannWeight β (spliceRegionCfg S U' v_S) ∧
        boltzmannWeight β (spliceRegionCfg S U' v_S) ≤
          Real.exp κ * C_ext * W (spliceRegionCfg S U' v_S) := by
    intro v_S
    let v_R : RegionSub R → SUN N := fun e => spliceRegionCfg S U' v_S e.1
    have hsp_eq : spliceRegionCfg R U v_R = spliceRegionCfg S U' v_S := by
      funext e
      by_cases heR : e ∈ R
      · rw [spliceRegionCfg_apply_mem R U v_R heR]
      · have heS : e ∉ S := fun h => heR (hsub h)
        rw [spliceRegionCfg_apply_not_mem R U v_R heR,
          spliceRegionCfg_apply_not_mem S U' v_S heS]
        exact (spliceRegionCfg_apply_not_mem R U w heR).symm
    simpa only [hsp_eq] using hsand v_R
  have hw_int : Integrable (fun v_S : RegionSub S → SUN N =>
      W (spliceRegionCfg S U' v_S)) (regionHaar N S) :=
    (hW_cont.comp (continuous_spliceRegionCfg_right S U')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbw_int : Integrable (fun v_S : RegionSub S → SUN N =>
      boltzmannWeight β (spliceRegionCfg S U' v_S)) (regionHaar N S) :=
    ((continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_right S U')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgw_int : Integrable (fun v_S : RegionSub S → SUN N =>
      g (spliceRegionCfg S U' v_S) * W (spliceRegionCfg S U' v_S)) (regionHaar N S) :=
    (((hg.comp (continuous_spliceRegionCfg_right S U')).mul
      (hW_cont.comp (continuous_spliceRegionCfg_right S U')))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgbw_int : Integrable (fun v_S : RegionSub S → SUN N =>
      g (spliceRegionCfg S U' v_S) * boltzmannWeight β (spliceRegionCfg S U' v_S)) (regionHaar N S) :=
    (((hg.comp (continuous_spliceRegionCfg_right S U')).mul
      ((continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_right S U')))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hden_lo : Real.exp (-κ) * C_ext * weightedRegionDenom W S U' ≤ regionGibbsDenom S β U' := by
    unfold weightedRegionDenom regionGibbsDenom
    rw [← integral_const_mul]
    exact integral_mono (hw_int.const_mul _) hbw_int fun v_S => (hsub_sand v_S).1
  have hden_hi : regionGibbsDenom S β U' ≤ Real.exp κ * C_ext * weightedRegionDenom W S U' := by
    unfold weightedRegionDenom regionGibbsDenom
    rw [← integral_const_mul]
    exact integral_mono hbw_int (hw_int.const_mul _) fun v_S => (hsub_sand v_S).2
  have hnum_lo :
      Real.exp (-κ) * C_ext *
        (∫ v_S : RegionSub S → SUN N,
          g (spliceRegionCfg S U' v_S) * W (spliceRegionCfg S U' v_S) ∂(regionHaar N S)) ≤
      (∫ v_S : RegionSub S → SUN N,
        g (spliceRegionCfg S U' v_S) * boltzmannWeight β (spliceRegionCfg S U' v_S) ∂(regionHaar N S)) := by
    rw [← integral_const_mul]
    refine integral_mono (hgw_int.const_mul _) hgbw_int fun v_S => ?_
    have hm := mul_le_mul_of_nonneg_left (hsub_sand v_S).1 (hnn (spliceRegionCfg S U' v_S))
    linarith
  have hnum_hi :
      (∫ v_S : RegionSub S → SUN N,
        g (spliceRegionCfg S U' v_S) * boltzmannWeight β (spliceRegionCfg S U' v_S) ∂(regionHaar N S)) ≤
      Real.exp κ * C_ext *
        (∫ v_S : RegionSub S → SUN N,
          g (spliceRegionCfg S U' v_S) * W (spliceRegionCfg S U' v_S) ∂(regionHaar N S)) := by
    rw [← integral_const_mul]
    refine integral_mono hgbw_int (hgw_int.const_mul _) fun v_S => ?_
    have hm := mul_le_mul_of_nonneg_left (hsub_sand v_S).2 (hnn (spliceRegionCfg S U' v_S))
    linarith
  have hdenW_pos : 0 < weightedRegionDenom W S U' :=
    weightedRegionDenom_pos hW_cont hW_pos S U'
  have hdenB_pos : 0 < regionGibbsDenom S β U' :=
    regionGibbsDenom_pos S β U'
  set IW : ℝ := ∫ v_S : RegionSub S → SUN N,
      g (spliceRegionCfg S U' v_S) * W (spliceRegionCfg S U' v_S) ∂(regionHaar N S)
  set IB : ℝ := ∫ v_S : RegionSub S → SUN N,
      g (spliceRegionCfg S U' v_S) * boltzmannWeight β (spliceRegionCfg S U' v_S) ∂(regionHaar N S)
  set DW : ℝ := weightedRegionDenom W S U'
  set DB : ℝ := regionGibbsDenom S β U'
  have hnumW_nn : 0 ≤ IW :=
    integral_nonneg fun v_S => mul_nonneg (hnn _) (le_of_lt (hW_pos _))
  rw [weightedRegionProject_eq_div_denom]
  change Real.exp (-2 * κ) * (IW / DW) ≤ IB / DB ∧ IB / DB ≤ Real.exp (2 * κ) * (IW / DW)
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hdenW_pos hdenB_pos]
    have hm1 : (Real.exp (-2 * κ) * IW) * DB ≤ (Real.exp (-2 * κ) * IW) * (Real.exp κ * C_ext * DW) :=
      mul_le_mul_of_nonneg_left hden_hi (mul_nonneg (le_of_lt (Real.exp_pos (-2 * κ))) hnumW_nn)
    have hexp_eq :
        (Real.exp (-2 * κ) * IW) * (Real.exp κ * C_ext * DW) =
          (Real.exp (-κ) * C_ext * IW) * DW := by
      have he : Real.exp (-2 * κ) * Real.exp κ = Real.exp (-κ) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.exp (-2 * κ) * IW) * (Real.exp κ * C_ext * DW)
          = ((Real.exp (-2 * κ) * Real.exp κ) * C_ext * IW) * DW := by ring
        _ = (Real.exp (-κ) * C_ext * IW) * DW := by rw [he]
    have hm2 : (Real.exp (-κ) * C_ext * IW) * DW ≤ IB * DW :=
      mul_le_mul_of_nonneg_right hnum_lo (le_of_lt hdenW_pos)
    linarith
  · rw [← mul_div_assoc, div_le_div_iff₀ hdenB_pos hdenW_pos]
    have hm1 : IB * DW ≤ (Real.exp κ * C_ext * IW) * DW :=
      mul_le_mul_of_nonneg_right hnum_hi (le_of_lt hdenW_pos)
    have hm2 : (Real.exp (2 * κ) * IW) * (Real.exp (-κ) * C_ext * DW) ≤
        (Real.exp (2 * κ) * IW) * DB :=
      mul_le_mul_of_nonneg_left hden_lo
        (mul_nonneg (le_of_lt (Real.exp_pos (2 * κ))) hnumW_nn)
    have hexp_eq :
        (Real.exp (2 * κ) * IW) * (Real.exp (-κ) * C_ext * DW) =
          (Real.exp κ * C_ext * IW) * DW := by
      have he : Real.exp (2 * κ) * Real.exp (-κ) = Real.exp κ := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.exp (2 * κ) * IW) * (Real.exp (-κ) * C_ext * DW)
          = ((Real.exp (2 * κ) * Real.exp (-κ)) * C_ext * IW) * DW := by ring
        _ = (Real.exp κ * C_ext * IW) * DW := by rw [he]
    linarith

private theorem regionGibbsProject_superset_sq_weightedResidual_sub_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {U : GaugeConfig N L} {C_ext : ℝ} (hC : 0 < C_ext)
    (hsand : ∀ v : RegionSub R → SUN N,
      Real.exp (-κ) * C_ext * W (spliceRegionCfg R U v) ≤
          boltzmannWeight β (spliceRegionCfg R U v) ∧
        boltzmannWeight β (spliceRegionCfg R U v) ≤
          Real.exp κ * C_ext * W (spliceRegionCfg R U v))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    regionGibbsProject R β
        (fun U' => (regionGibbsResidual S β f U' - weightedRegionResidual W S f U') ^ 2) U ≤
      (Real.exp (4 * κ) - 1) ^ 2 *
        regionGibbsProject R β (fun U' => (weightedRegionResidual W S f U') ^ 2) U := by
  let h : GaugeConfig N L → ℝ := weightedRegionResidual W S f
  have hh_cont : Continuous h := continuous_weightedRegionResidual hW_cont hW_pos S hf
  have hpt : ∀ w : RegionSub R → SUN N,
      let U' := spliceRegionCfg R U w
      (regionGibbsResidual S β f U' - h U') ^ 2 ≤
        (Real.exp (4 * κ) - 1) ^ 2 *
          regionGibbsProject S β (fun V => (h V) ^ 2) U' := by
    intro w U'
    have hdiff_eq : regionGibbsResidual S β f U' - h U' = -regionGibbsProject S β h U' := by
      dsimp only [h]
      unfold regionGibbsResidual weightedRegionResidual
      have hcompl : regionGibbsProject S β (weightedRegionProject W S f) U' =
          weightedRegionProject W S f U' :=
        regionGibbsProject_of_compl S β
          (fun _ _ heq => weightedRegionProject_congr_compl W S f heq) U'
      rw [regionGibbsProject_sub S β hf (continuous_weightedRegionProject hW_cont hW_pos S hf) U',
        hcompl]
      ring
    have hzeroW : weightedRegionProject W S h U' = 0 :=
      weightedRegionProject_residual_eq_zero hW_cont hW_pos S hf U'
    have hs_pos := weighted_vs_wilson_project_sandwich hW_cont hW_pos hsub β hC hsand w
      (g := fun V => |h V| + h V) (hh_cont.abs.add hh_cont)
      (fun V => by have := neg_abs_le (h V); linarith)
    have hs_neg := weighted_vs_wilson_project_sandwich hW_cont hW_pos hsub β hC hsand w
      (g := fun V => |h V| - h V) (hh_cont.abs.sub hh_cont)
      (fun V => by have := le_abs_self (h V); linarith)
    have hs_abs := weighted_vs_wilson_project_sandwich hW_cont hW_pos hsub β hC hsand w
      (g := fun V => |h V|) hh_cont.abs (fun V => abs_nonneg _)
    dsimp only at hs_pos hs_neg hs_abs
    rw [regionGibbsProject_add S β (f := fun V => |h V|) (g := h) hh_cont.abs hh_cont U',
      weightedRegionProject_add hW_cont S (f := fun V => |h V|) (g := h) hh_cont.abs hh_cont U',
      hzeroW, add_zero] at hs_pos
    rw [regionGibbsProject_sub S β (f := fun V => |h V|) (g := h) hh_cont.abs hh_cont U',
      weightedRegionProject_sub hW_cont S (f := fun V => |h V|) (g := h) hh_cont.abs hh_cont U',
      hzeroW, sub_zero] at hs_neg
    have hW_le_B : weightedRegionProject W S (fun V => |h V|) U' ≤
        Real.exp (2 * κ) * regionGibbsProject S β (fun V => |h V|) U' := by
      set PW_abs : ℝ := weightedRegionProject W S (fun V => |h V|) U'
      have hm : Real.exp (2 * κ) * (Real.exp (-2 * κ) * PW_abs) ≤
          Real.exp (2 * κ) * regionGibbsProject S β (fun V => |h V|) U' :=
        mul_le_mul_of_nonneg_left hs_abs.1 (le_of_lt (Real.exp_pos (2 * κ)))
      have hc : Real.exp (2 * κ) * (Real.exp (-2 * κ) * PW_abs) = PW_abs := by
        calc Real.exp (2 * κ) * (Real.exp (-2 * κ) * PW_abs)
            = (Real.exp (2 * κ) * Real.exp (-2 * κ)) * PW_abs := by ring
          _ = Real.exp (2 * κ + (-2 * κ)) * PW_abs := by rw [← Real.exp_add]
          _ = PW_abs := by simp
      linarith
    have hcoef_nn : 0 ≤ Real.exp (2 * κ) - Real.exp (-2 * κ) := by
      have : Real.exp (-2 * κ) ≤ Real.exp (2 * κ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hcoef_prod : (Real.exp (2 * κ) - Real.exp (-2 * κ)) * Real.exp (2 * κ) =
        Real.exp (4 * κ) - 1 := by
      calc (Real.exp (2 * κ) - Real.exp (-2 * κ)) * Real.exp (2 * κ)
          = Real.exp (2 * κ) * Real.exp (2 * κ) - Real.exp (-2 * κ) * Real.exp (2 * κ) := by ring
        _ = Real.exp (2 * κ + 2 * κ) - Real.exp (-2 * κ + 2 * κ) := by
              rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp (4 * κ) - 1 := by
              have h4 : 2 * κ + 2 * κ = 4 * κ := by ring
              rw [h4]; simp
    have hup : regionGibbsProject S β h U' ≤
        (Real.exp (4 * κ) - 1) * regionGibbsProject S β (fun V => |h V|) U' := by
      have h1 : regionGibbsProject S β h U' ≤
          (Real.exp (2 * κ) - Real.exp (-2 * κ)) * weightedRegionProject W S (fun V => |h V|) U' := by
        linarith [hs_pos.2, hs_abs.1]
      have h2 := mul_le_mul_of_nonneg_left hW_le_B hcoef_nn
      rw [← mul_assoc, hcoef_prod] at h2
      linarith [h1, h2]
    have hdn : -regionGibbsProject S β h U' ≤
        (Real.exp (4 * κ) - 1) * regionGibbsProject S β (fun V => |h V|) U' := by
      have h1 : -regionGibbsProject S β h U' ≤
          (Real.exp (2 * κ) - Real.exp (-2 * κ)) * weightedRegionProject W S (fun V => |h V|) U' := by
        linarith [hs_neg.2, hs_abs.1]
      have h2 := mul_le_mul_of_nonneg_left hW_le_B hcoef_nn
      rw [← mul_assoc, hcoef_prod] at h2
      linarith [h1, h2]
    have habs_le : |regionGibbsProject S β h U'| ≤
        (Real.exp (4 * κ) - 1) * regionGibbsProject S β (fun V => |h V|) U' :=
      abs_le.mpr ⟨by linarith, hup⟩
    have he4_nn : 0 ≤ Real.exp (4 * κ) - 1 := by
      have : (1 : ℝ) ≤ Real.exp (4 * κ) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hpb_nn : 0 ≤ regionGibbsProject S β (fun V => |h V|) U' :=
      regionGibbsProject_nonneg S β U' fun _ => abs_nonneg _
    rw [hdiff_eq, neg_sq, ← sq_abs]
    calc
      |regionGibbsProject S β h U'| ^ 2
          ≤ ((Real.exp (4 * κ) - 1) * regionGibbsProject S β (fun V => |h V|) U') ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ = (Real.exp (4 * κ) - 1) ^ 2 * (regionGibbsProject S β (fun V => |h V|) U') ^ 2 := by ring
      _ ≤ (Real.exp (4 * κ) - 1) ^ 2 * regionGibbsProject S β (fun V => (h V) ^ 2) U' := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hj := sq_regionGibbsProject_le S β (h := fun V => |h V|) hh_cont.abs U'
            simpa only [sq_abs] using hj
  have hc_lhs : Continuous (fun U' => (regionGibbsResidual S β f U' - h U') ^ 2) :=
    ((continuous_regionGibbsResidual S β hf).sub hh_cont).pow 2
  have hc_rhs : Continuous (fun U' =>
      (Real.exp (4 * κ) - 1) ^ 2 * regionGibbsProject S β (fun V => (h V) ^ 2) U') :=
    continuous_const.mul (continuous_regionGibbsProject S β (hh_cont.pow 2))
  calc
    regionGibbsProject R β (fun U' => (regionGibbsResidual S β f U' - h U') ^ 2) U
        ≤ regionGibbsProject R β
            (fun U' => (Real.exp (4 * κ) - 1) ^ 2 *
              regionGibbsProject S β (fun V => (h V) ^ 2) U') U :=
          regionGibbsProject_mono R β hc_lhs hc_rhs U hpt
    _ = (Real.exp (4 * κ) - 1) ^ 2 * regionGibbsProject R β (fun V => (h V) ^ 2) U := by
          rw [regionGibbsProject_const_mul,
            regionGibbsProject_subset_right hsub β (f := fun V => (h V) ^ 2) (hh_cont.pow 2) U]

private theorem continuous_sq_fn {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous (fun x => (f x) ^ 2) :=
  hf.pow 2

private theorem continuous_add_fn {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x + g x) :=
  hf.add hg

private theorem continuous_sub_fn {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x - g x) :=
  hf.sub hg

private theorem sq_add_upper_alpha_m58 {α : ℝ} (hα : 0 < α) (u d : ℝ) :
    (u + d) ^ 2 ≤ (1 + α) * u ^ 2 + ((1 + α) / α) * d ^ 2 := by
  have hdiff :
      ((1 + α) * u ^ 2 + ((1 + α) / α) * d ^ 2) - (u + d) ^ 2 =
        (α * u - d) ^ 2 / α := by
    field_simp [ne_of_gt hα]; ring
  have hnn : 0 ≤ (α * u - d) ^ 2 / α := div_nonneg (sq_nonneg _) (le_of_lt hα)
  linarith

private theorem sq_add_lower_alpha_m58 {α : ℝ} (hα : 0 < α) (u d : ℝ) :
    (1 - α) * u ^ 2 - ((1 - α) / α) * d ^ 2 ≤ (u + d) ^ 2 := by
  have hdiff :
      (u + d) ^ 2 - ((1 - α) * u ^ 2 - ((1 - α) / α) * d ^ 2) =
        (α * u + d) ^ 2 / α := by
    field_simp [ne_of_gt hα]; ring
  have hnn : 0 ≤ (α * u + d) ^ 2 / α := div_nonneg (sq_nonneg _) (le_of_lt hα)
  linarith

private theorem weighted_finset_sq_sum_le_m58 {ι : Type*} (s : Finset ι)
    (w d : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * d i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (d i) ^ 2) := by
  have hlagrange :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (d i - d j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (d i - d j) ^ 2) =
        2 * ((∑ i ∈ s, w i) * (∑ j ∈ s, w j * (d j) ^ 2) - (∑ i ∈ s, w i * d i) ^ 2) := by
    have h1 : ∀ i ∈ s,
        (∑ j ∈ s, w i * w j * (d i - d j) ^ 2) =
          (w i * (d i) ^ 2) * (∑ j ∈ s, w j) +
            w i * (∑ j ∈ s, w j * (d j) ^ 2) -
            2 * (w i * d i) * (∑ j ∈ s, w j * d j) := by
      intro i _
      have hterm : ∀ j : ι,
          w i * w j * (d i - d j) ^ 2 =
            (w i * (d i) ^ 2) * w j + w i * (w j * (d j) ^ 2) -
              2 * (w i * d i) * (w j * d j) := fun _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : (∑ x ∈ s, 2 * (w x * d x)) = 2 * ∑ x ∈ s, w x * d x := by
      rw [Finset.mul_sum]
    rw [h2]
    ring
  linarith

private theorem sum_rad6WeightW_le_4651_m58 {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 12 < k μ) (z : BlockGrid4D k) :
    (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) ≤ 4651 := by
  classical
  let A_z : Finset (BlockGrid4D k) :=
    Finset.univ.filter (fun i : BlockGrid4D k => gridRangeDist (i - z) ≤ 5)
  have hsum_eq :
      (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) =
        ∑ i ∈ A_z, rad6WeightW (gridRangeDist (i - z)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not => ?_
    have hge6 : 6 ≤ gridRangeDist (i - z) := by
      have : ¬gridRangeDist (i - z) ≤ 5 := fun h => hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    exact rad6WeightW_eq_zero_of_ge_six hge6
  have hcard : A_z.card = 4651 := by
    have hbij : A_z.card =
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 5)).card := by
      refine Finset.card_bij (fun u _ => u - z)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => sub_left_injective h)
        (fun d hd => ⟨d + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hd).2⟩,
          add_sub_cancel_right d z⟩)
    rw [hbij, card_gridRangeDist_le 5 (fun μ => by have := hk μ; omega)]
    decide
  have hw_le1 : ∀ r : ℕ, rad6WeightW r ≤ 1 := fun r => by
    unfold rad6WeightW
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [rad6WeightWInt]
    | _ + 6 => norm_num [rad6WeightWInt]
  rw [hsum_eq]
  calc
    (∑ i ∈ A_z, rad6WeightW (gridRangeDist (i - z)))
        ≤ ∑ _i ∈ A_z, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw_le1 _
    _ = (A_z.card : ℝ) := by simp
    _ = 4651 := by rw [hcard]; norm_num

private theorem card_shellSix_eq_4380_m58 {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 12 < k μ) (z : BlockGrid4D k) :
    (Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) = 6)).card = 4380 := by
  classical
  let B6 := Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) ≤ 6)
  let B5 := Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) ≤ 5)
  let S6 := Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) = 6)
  have hdisj : Disjoint B5 S6 := by
    rw [Finset.disjoint_left]
    intro j hj5 hj6
    have h5 := (Finset.mem_filter.mp hj5).2
    have h6 := (Finset.mem_filter.mp hj6).2
    omega
  have hunion : B5 ∪ S6 = B6 := by
    ext j
    simp only [B5, S6, B6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hc6 : B6.card = 9031 := by
    have hbij : B6.card =
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 6)).card := by
      refine Finset.card_bij (fun u _ => u - z)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => sub_left_injective h)
        (fun d hd => ⟨d + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hd).2⟩,
          add_sub_cancel_right d z⟩)
    rw [hbij, card_gridRangeDist_le 6 hk]
    decide
  have hc5 : B5.card = 4651 := by
    have hbij : B5.card =
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 5)).card := by
      refine Finset.card_bij (fun u _ => u - z)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => sub_left_injective h)
        (fun d hd => ⟨d + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hd).2⟩,
          add_sub_cancel_right d z⟩)
    rw [hbij, card_gridRangeDist_le 5 (fun μ => by have := hk μ; omega)]
    decide
  have hcu : (B5 ∪ S6).card = B5.card + S6.card := Finset.card_union_of_disjoint hdisj
  rw [hunion, hc6, hc5] at hcu
  dsimp only [S6] at hcu
  omega

private theorem weighted_active_X_lower_bound
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 12 < k μ)
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    (β : ℝ) (z : BlockGrid4D k) {α ε : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 3)
    (hε_sq_le : ε ^ 2 ≤ α ^ 2 / 4665600)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L)
    (hd_le : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 6 →
      regionGibbsProject (patchShellLinks L k z) β
        (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U' -
          weightedRegionResidual W (overlapBlockLinks L k i) f U') ^ 2) U ≤
      ε ^ 2 * regionGibbsProject (patchShellLinks L k z) β
        (fun U' => (weightedRegionResidual W (overlapBlockLinks L k i) f U') ^ 2) U) :
    (1 - 2 * α) *
      (regionGibbsProject (patchShellLinks L k z) β
        (fun U' => (weightedPatchOpX L k W z f U') ^ 2) U +
        ((1 : ℝ) / 1000) *
          regionGibbsProject (patchShellLinks L k z) β (weightedPatchQuadX L k W z f) U) ≤
    regionGibbsProject (patchShellLinks L k z) β (fun U' => (patchOpX L k β z f U') ^ 2) U +
      ((1 : ℝ) / 1000) * regionGibbsProject (patchShellLinks L k z) β (patchQuadX L k β z f) U := by
  let Rz := patchShellLinks L k z
  let u (i : BlockGrid4D k) : GaugeConfig N L → ℝ :=
    weightedRegionResidual W (overlapBlockLinks L k i) f
  let v (i : BlockGrid4D k) : GaugeConfig N L → ℝ :=
    regionGibbsResidual (overlapBlockLinks L k i) β f
  let d (i : BlockGrid4D k) : GaugeConfig N L → ℝ := fun U' => v i U' - u i U'
  have hu_cont : ∀ i, Continuous (u i) :=
    fun i => continuous_weightedRegionResidual hW_cont hW_pos _ hf
  have hv_cont : ∀ i, Continuous (v i) :=
    fun i => continuous_regionGibbsResidual _ β hf
  have hd_cont : ∀ i, Continuous (d i) := fun i => (hv_cont i).sub (hu_cont i)
  have hW_X_cont : Continuous (weightedPatchOpX L k W z f) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hu_cont i)
  have hW_QX_cont : Continuous (weightedPatchQuadX L k W z f) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hu_cont i).pow 2)
  have hv_lower : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 6 →
      (1 - α - ((1 - α) / α) * ε ^ 2) *
        regionGibbsProject Rz β (fun U' => (u i U') ^ 2) U ≤
      regionGibbsProject Rz β (fun U' => (v i U') ^ 2) U := by
    intro i hi
    have hpt : ∀ U' : GaugeConfig N L,
        (1 - α) * (u i U') ^ 2 - ((1 - α) / α) * (d i U') ^ 2 ≤ (v i U') ^ 2 := by
      intro U'
      have heq : v i U' = u i U' + d i U' := by dsimp [d]; ring
      rw [heq]; exact sq_add_lower_alpha_m58 hα_pos (u i U') (d i U')
    have hmono := regionGibbsProject_mono Rz β
      (f := fun U' => (1 - α) * (u i U') ^ 2 - ((1 - α) / α) * (d i U') ^ 2)
      (g := fun U' => (v i U') ^ 2)
      ((continuous_const.mul ((hu_cont i).pow 2)).sub (continuous_const.mul ((hd_cont i).pow 2)))
      ((hv_cont i).pow 2) U fun _ => hpt _
    rw [regionGibbsProject_sub Rz β
          (f := fun U' => (1 - α) * (u i U') ^ 2)
          (g := fun U' => ((1 - α) / α) * (d i U') ^ 2)
          (continuous_const.mul ((hu_cont i).pow 2))
          (continuous_const.mul ((hd_cont i).pow 2)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
    have hca_nn : 0 ≤ (1 - α) / α := div_nonneg (by linarith) (le_of_lt hα_pos)
    have hmul := mul_le_mul_of_nonneg_left (hd_le i hi) hca_nn
    linarith
  have hXdiff_le :
      regionGibbsProject Rz β
        (fun U' => (patchOpX L k β z f U' - weightedPatchOpX L k W z f U') ^ 2) U ≤
      4651 * ε ^ 2 * regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U := by
    have hpt : ∀ U' : GaugeConfig N L,
        (patchOpX L k β z f U' - weightedPatchOpX L k W z f U') ^ 2 ≤
          4651 * ∑ i : BlockGrid4D k,
            rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2 := by
      intro U'
      have hsub_sum : patchOpX L k β z f U' - weightedPatchOpX L k W z f U' =
          ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * d i U' := by
        unfold patchOpX weightedPatchOpX
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [u, v, d]; ring
      rw [hsub_sum]
      have hcs := weighted_finset_sq_sum_le_m58 Finset.univ
        (fun i : BlockGrid4D k => rad6WeightW (gridRangeDist (i - z)))
        (fun i => d i U') (fun i _ => rad6WeightW_nonneg _)
      have hsum_nn : 0 ≤ ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)
      exact le_trans hcs (mul_le_mul_of_nonneg_right (sum_rad6WeightW_le_4651_m58 hk z) hsum_nn)
    have hsum_cont : Continuous (fun U' => ∑ i : BlockGrid4D k,
        rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((hd_cont i).pow 2)
    have hmono := regionGibbsProject_mono Rz β
      (f := fun U' => (patchOpX L k β z f U' - weightedPatchOpX L k W z f U') ^ 2)
      (g := fun U' => 4651 * ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2)
      (((continuous_patchOpX L k β z hf).sub hW_X_cont).pow 2)
      (continuous_const.mul hsum_cont) U fun _ => hpt _
    rw [regionGibbsProject_const_mul,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2)
        (fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hd_cont i))) U] at hmono
    have hterm_le :
        (∑ i : BlockGrid4D k,
          regionGibbsProject Rz β
            (fun U' => rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) U) ≤
        ε ^ 2 * regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U := by
      unfold weightedPatchQuadX
      rw [regionGibbsProject_finsetSum Rz β Finset.univ
            (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (u i U') ^ 2)
            (fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hu_cont i))) U,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
      by_cases hi5 : gridRangeDist (i - z) ≤ 5
      · have hdi := mul_le_mul_of_nonneg_left (hd_le i (by omega)) (rad6WeightW_nonneg (gridRangeDist (i - z)))
        linarith
      · rw [rad6WeightW_eq_zero_of_ge_six (by omega)]; simp
    have hmul4651 := mul_le_mul_of_nonneg_left hterm_le (by norm_num : (0 : ℝ) ≤ 4651)
    linarith
  have hX2_sq_lb :
      (1 - α) * regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k W z f U') ^ 2) U -
        ((1 - α) / α) * (4651 * ε ^ 2) *
          regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U ≤
      regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U := by
    have hpt : ∀ U' : GaugeConfig N L,
        (1 - α) * (weightedPatchOpX L k W z f U') ^ 2 -
          ((1 - α) / α) * (patchOpX L k β z f U' - weightedPatchOpX L k W z f U') ^ 2 ≤
        (patchOpX L k β z f U') ^ 2 := by
      intro U'
      have heq : patchOpX L k β z f U' =
          weightedPatchOpX L k W z f U' + (patchOpX L k β z f U' - weightedPatchOpX L k W z f U') := by ring
      conv_rhs => rw [heq]
      exact sq_add_lower_alpha_m58 hα_pos _ _
    have hmono := regionGibbsProject_mono Rz β
      (f := fun U' => (1 - α) * (weightedPatchOpX L k W z f U') ^ 2 -
        ((1 - α) / α) * (patchOpX L k β z f U' - weightedPatchOpX L k W z f U') ^ 2)
      (g := fun U' => (patchOpX L k β z f U') ^ 2)
      ((continuous_const.mul (hW_X_cont.pow 2)).sub
        (continuous_const.mul (((continuous_patchOpX L k β z hf).sub hW_X_cont).pow 2)))
      ((continuous_patchOpX L k β z hf).pow 2) U fun _ => hpt _
    rw [regionGibbsProject_sub Rz β
          (f := fun U' => (1 - α) * (weightedPatchOpX L k W z f U') ^ 2)
          (g := fun U' => ((1 - α) / α) * (patchOpX L k β z f U' - weightedPatchOpX L k W z f U') ^ 2)
          (continuous_const.mul (hW_X_cont.pow 2))
          (continuous_const.mul (((continuous_patchOpX L k β z hf).sub hW_X_cont).pow 2)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
    have hca_nn : 0 ≤ (1 - α) / α := div_nonneg (by linarith) (le_of_lt hα_pos)
    have hmul := mul_le_mul_of_nonneg_left hXdiff_le hca_nn
    linarith
  have hQX2_lb :
      (1 - α - ((1 - α) / α) * ε ^ 2) *
        regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U ≤
      regionGibbsProject Rz β (patchQuadX L k β z f) U := by
    unfold weightedPatchQuadX patchQuadX
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
          (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (u i U') ^ 2)
          (fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hu_cont i))) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (v i U') ^ 2)
        (fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hv_cont i))) U,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
    by_cases hi5 : gridRangeDist (i - z) ≤ 5
    · have hvi := mul_le_mul_of_nonneg_left (hv_lower i (by omega)) (rad6WeightW_nonneg (gridRangeDist (i - z)))
      linarith
    · rw [rad6WeightW_eq_zero_of_ge_six (by omega)]; simp
  have hX1_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k W z f U') ^ 2) U :=
    regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
  have hQX1_nn : 0 ≤ regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U :=
    regionGibbsProject_nonneg Rz β U fun _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)
  have hcoef_qx :
      ((1 - 2 * α) : ℝ) / 1000 ≤
        ((1 : ℝ) / 1000) * (1 - α - ((1 - α) / α) * ε ^ 2) -
          ((1 - α) / α) * (4651 * ε ^ 2) := by
    have hca_nn : 0 ≤ (1 - α) / α := div_nonneg (by linarith) (le_of_lt hα_pos)
    have hmul_e : ((1 - α) / α) * ε ^ 2 ≤ ((1 - α) / α) * (α ^ 2 / 4665600) :=
      mul_le_mul_of_nonneg_left hε_sq_le hca_nn
    have hsimp : ((1 - α) / α) * (α ^ 2 / 4665600) = (1 - α) * α / 4665600 := by
      have hne : α ≠ 0 := ne_of_gt hα_pos
      calc ((1 - α) / α) * (α ^ 2 / 4665600)
          = ((1 - α) * α) * (α / α) / 4665600 := by ring
        _ = (1 - α) * α / 4665600 := by rw [div_self hne, mul_one]
    rw [hsimp] at hmul_e
    have ha_nn : 0 ≤ α * α := mul_self_nonneg α
    linarith
  have hx1_mul : (1 - 2 * α) * regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k W z f U') ^ 2) U ≤
      (1 - α) * regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k W z f U') ^ 2) U :=
    mul_le_mul_of_nonneg_right (by linarith) hX1_nn
  have hqx1_mul : (((1 - 2 * α) : ℝ) / 1000) * regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U ≤
      (((1 : ℝ) / 1000) * (1 - α - ((1 - α) / α) * ε ^ 2) - ((1 - α) / α) * (4651 * ε ^ 2)) *
        regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U :=
    mul_le_mul_of_nonneg_right hcoef_qx hQX1_nn
  linarith [hX2_sq_lb, hQX2_lb, hx1_mul, hqx1_mul]

private theorem sq_sub_le_double_pair_real {b a r d : ℝ} (h : b - r = d) :
    (b - a) ^ 2 ≤ ((r - a) ^ 2 + (r - a) ^ 2) + (d ^ 2 + d ^ 2) := by
  have h1 : b - a = (r - a) + d := by linarith
  rw [h1]
  nlinarith [sq_nonneg ((r - a) - d)]

private theorem quad_add_two_two_real {X t1 t2 e2 A U0 : ℝ}
    (hm : X ≤ (t1 + t1) + (t2 + t2)) (h1 : t1 ≤ e2 * A) (h2 : t2 ≤ e2 * U0) :
    X ≤ 2 * e2 * A + 2 * e2 * U0 := by
  linarith

private theorem pair_lb_combine_real {α ε A D B U0 : ℝ}
    (hα_pos : 0 < α) (hε_sq : ε ^ 2 ≤ α ^ 2 / 4665600)
    (hA_nn : 0 ≤ A) (hD_nn : 0 ≤ D) (hU0_nn : 0 ≤ U0)
    (hmono : (1 - α) * A - ((1 - α) / α) * D ≤ B)
    (hD_le : D ≤ 2 * ε ^ 2 * A + 2 * ε ^ 2 * U0) :
    (1 - 2 * α) * A - (4 * ε ^ 2 / α) * U0 ≤ B := by
  have hca_le1 : (1 - α) / α ≤ 1 / α :=
    div_le_div_of_nonneg_right (sub_le_self 1 (le_of_lt hα_pos)) (le_of_lt hα_pos)
  have hm1 : ((1 - α) / α) * D ≤ (1 / α) * (2 * ε ^ 2 * A + 2 * ε ^ 2 * U0) :=
    le_trans (mul_le_mul_of_nonneg_right hca_le1 hD_nn)
      (mul_le_mul_of_nonneg_left hD_le (le_of_lt (one_div_pos.mpr hα_pos)))
  have hrew : (1 / α) * (2 * ε ^ 2 * A + 2 * ε ^ 2 * U0) =
      (2 * ε ^ 2 / α) * A + (2 * ε ^ 2 / α) * U0 := by ring
  rw [hrew] at hm1
  have h2e_le_a : 2 * ε ^ 2 / α ≤ α := by
    have h1 : 2 * ε ^ 2 / α ≤ 2 * (α ^ 2 / 4665600) / α :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_sq (by norm_num)) (le_of_lt hα_pos)
    have h2 : 2 * (α ^ 2 / 4665600) / α = 2 * α / 4665600 := by
      have hne : α ≠ 0 := ne_of_gt hα_pos
      field_simp [hne]
    rw [h2] at h1
    linarith
  have hmA : (1 - 2 * α) * A ≤ (1 - α - 2 * ε ^ 2 / α) * A :=
    mul_le_mul_of_nonneg_right (by linarith) hA_nn
  have h24 : 2 * ε ^ 2 / α ≤ 4 * ε ^ 2 / α :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) (le_of_lt hα_pos)
  have hU_le : (2 * ε ^ 2 / α) * U0 ≤ (4 * ε ^ 2 / α) * U0 :=
    mul_le_mul_of_nonneg_right h24 hU0_nn
  linarith

private theorem mul_s6_reorder_real (c k y p : ℝ) :
    (c * k) * (y * p) = c * (y * (k * p)) := by ring

private theorem weight_mul_sub_le_real {y c A k U0 B : ℝ}
    (hy : 0 ≤ y) (h : c * A - k * U0 ≤ B) :
    c * (y * A) - y * (k * U0) ≤ y * B := by
  have hm := mul_le_mul_of_nonneg_left h hy
  linarith

private theorem shell_coef_combine_real {α ε M Y S : ℝ}
    (hα_pos : 0 < α) (hε_sq : ε ^ 2 ≤ α ^ 2 / 4665600) (hY_nn : 0 ≤ Y)
    (hsum : (1 - 2 * α) * M - (4380 * (4 * ε ^ 2 / α)) * Y ≤ S) :
    (1 - 2 * α) * ((5922871 : ℝ) / 8682000) * M - (α / 100) * Y ≤
      ((5922871 : ℝ) / 8682000) * S := by
  have hcoef_shell : ((5922871 : ℝ) / 8682000) * (4380 * (4 * ε ^ 2 / α)) ≤ α / 100 := by
    have h1 : 4 * ε ^ 2 / α ≤ 4 * (α ^ 2 / 4665600) / α :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_sq (by norm_num)) (le_of_lt hα_pos)
    have h2 : 4 * (α ^ 2 / 4665600) / α = 4 * α / 4665600 := by
      have hne : α ≠ 0 := ne_of_gt hα_pos
      field_simp [hne]
    rw [h2] at h1
    linarith
  have hm_mix := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 5922871 / 8682000)
  have hm_c := mul_le_mul_of_nonneg_right hcoef_shell hY_nn
  linarith

private theorem weighted_shell_mixed_lower_bound
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 12 < k μ)
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    (β : ℝ) (z : BlockGrid4D k) {κ α : ℝ} (hκ : 0 ≤ κ) (hα_pos : 0 < α)
    (hε_sq_le : (Real.exp (4 * κ) - 1) ^ 2 ≤ α ^ 2 / 4665600)
    {U : GaugeConfig N L} {C_ext : ℝ} (hC : 0 < C_ext)
    (hsand : ∀ v : RegionSub (patchShellLinks L k z) → SUN N,
      Real.exp (-κ) * C_ext * W (spliceRegionCfg (patchShellLinks L k z) U v) ≤
          boltzmannWeight β (spliceRegionCfg (patchShellLinks L k z) U v) ∧
        boltzmannWeight β (spliceRegionCfg (patchShellLinks L k z) U v) ≤
          Real.exp κ * C_ext * W (spliceRegionCfg (patchShellLinks L k z) U v))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    let Rz := patchShellLinks L k z
    (1 - 2 * α) * ((5922871 : ℝ) / 8682000) *
        regionGibbsProject Rz β (weightedPatchShellMixedQuad L k W z f) U -
      (α / 100) * regionGibbsProject Rz β (weightedPatchQuadY L k W z f) U ≤
    ((5922871 : ℝ) / 8682000) *
      regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
  classical
  intro Rz
  set ε : ℝ := Real.exp (4 * κ) - 1
  let u (i : BlockGrid4D k) : GaugeConfig N L → ℝ :=
    weightedRegionResidual W (overlapBlockLinks L k i) f
  let v (i : BlockGrid4D k) : GaugeConfig N L → ℝ :=
    regionGibbsResidual (overlapBlockLinks L k i) β f
  let d (i : BlockGrid4D k) : GaugeConfig N L → ℝ := fun U' => v i U' - u i U'
  have hu_cont : ∀ i, Continuous (u i) :=
    fun i => continuous_weightedRegionResidual hW_cont hW_pos _ hf
  have hv_cont : ∀ i, Continuous (v i) :=
    fun i => continuous_regionGibbsResidual _ β hf
  have hd_cont : ∀ i, Continuous (d i) := fun i => (hv_cont i).sub (hu_cont i)
  have hpair_lb : ∀ (i j : BlockGrid4D k),
      gridRangeDist (i - z) ≤ 4 → gridRangeDist (j - z) = 6 →
      (1 - 2 * α) *
        regionGibbsProject Rz β
          (fun U' => (weightedRegionResidual W (overlapBlockLinks L k j) (u i) U') ^ 2) U -
        (4 * ε ^ 2 / α) * regionGibbsProject Rz β (fun U' => (u i U') ^ 2) U ≤
      regionGibbsProject Rz β
        (fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β (v i) U') ^ 2) U := by
    intro i j hi4 hj6
    let a : GaugeConfig N L → ℝ := weightedRegionResidual W (overlapBlockLinks L k j) (u i)
    let b : GaugeConfig N L → ℝ := regionGibbsResidual (overlapBlockLinks L k j) β (v i)
    have ha_cont : Continuous a := continuous_weightedRegionResidual hW_cont hW_pos _ (hu_cont i)
    have hb_cont : Continuous b := continuous_regionGibbsResidual _ β (hv_cont i)
    let t1 : GaugeConfig N L → ℝ := fun U' =>
      (regionGibbsResidual (overlapBlockLinks L k j) β (u i) U' - a U') ^ 2
    let t2 : GaugeConfig N L → ℝ := fun U' =>
      (regionGibbsResidual (overlapBlockLinks L k j) β (d i) U') ^ 2
    have hdiff_pt : ∀ U' : GaugeConfig N L,
        (b U' - a U') ^ 2 ≤ (t1 U' + t1 U') + (t2 U' + t2 U') := by
      intro U'
      have hlin : b U' - regionGibbsResidual (overlapBlockLinks L k j) β (u i) U' =
          regionGibbsResidual (overlapBlockLinks L k j) β (d i) U' := by
        dsimp only [b, d]
        unfold regionGibbsResidual
        rw [regionGibbsProject_sub _ β (hv_cont i) (hu_cont i) U']
        ring
      exact sq_sub_le_double_pair_real hlin
    have hc_t1 : Continuous t1 :=
      continuous_sq_fn (continuous_sub_fn (continuous_regionGibbsResidual _ β (hu_cont i)) ha_cont)
    have hc_t2 : Continuous t2 :=
      continuous_sq_fn (continuous_regionGibbsResidual _ β (hd_cont i))
    have hmono_d := regionGibbsProject_mono Rz β
      (f := fun U' => (b U' - a U') ^ 2)
      (g := fun U' => (t1 U' + t1 U') + (t2 U' + t2 U'))
      (continuous_sq_fn (continuous_sub_fn hb_cont ha_cont))
      (continuous_add_fn (continuous_add_fn hc_t1 hc_t1) (continuous_add_fn hc_t2 hc_t2)) U
      fun _ => hdiff_pt _
    rw [regionGibbsProject_add Rz β
          (f := fun U' => t1 U' + t1 U')
          (g := fun U' => t2 U' + t2 U')
          (continuous_add_fn hc_t1 hc_t1) (continuous_add_fn hc_t2 hc_t2) U,
      regionGibbsProject_add Rz β (f := t1) (g := t1) hc_t1 hc_t1 U,
      regionGibbsProject_add Rz β (f := t2) (g := t2) hc_t2 hc_t2 U] at hmono_d
    have hj_sub : overlapBlockLinks L k j ⊆ Rz := subset_patchShellLinks (by omega)
    have hi_sub : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
    have ht1_le : regionGibbsProject Rz β t1 U ≤
        ε ^ 2 * regionGibbsProject Rz β (fun U' => (a U') ^ 2) U :=
      regionGibbsProject_superset_sq_weightedResidual_sub_le hW_cont hW_pos hj_sub β hκ hC hsand (hu_cont i)
    have ht2_le : regionGibbsProject Rz β t2 U ≤
        ε ^ 2 * regionGibbsProject Rz β (fun U' => (u i U') ^ 2) U :=
      le_trans (regionGibbsProject_superset_sq_residual_le hj_sub β (hd_cont i) U)
        (regionGibbsProject_superset_sq_weightedResidual_sub_le hW_cont hW_pos hi_sub β hκ hC hsand hf)
    have hdiff_le : regionGibbsProject Rz β (fun U' => (b U' - a U') ^ 2) U ≤
        2 * ε ^ 2 * regionGibbsProject Rz β (fun U' => (a U') ^ 2) U +
          2 * ε ^ 2 * regionGibbsProject Rz β (fun U' => (u i U') ^ 2) U :=
      quad_add_two_two_real hmono_d ht1_le ht2_le
    have hpt_lb : ∀ U' : GaugeConfig N L,
        (1 - α) * (a U') ^ 2 - ((1 - α) / α) * (b U' - a U') ^ 2 ≤ (b U') ^ 2 := by
      intro U'
      have heq : b U' = a U' + (b U' - a U') := add_sub_cancel (a U') (b U') |>.symm
      conv_rhs => rw [heq]
      exact sq_add_lower_alpha_m58 hα_pos _ _
    have hmono_b := regionGibbsProject_mono Rz β
      (f := fun U' => (1 - α) * (a U') ^ 2 - ((1 - α) / α) * (b U' - a U') ^ 2)
      (g := fun U' => (b U') ^ 2)
      (continuous_sub_fn (continuous_const_mul_fn _ (continuous_sq_fn ha_cont))
        (continuous_const_mul_fn _ (continuous_sq_fn (continuous_sub_fn hb_cont ha_cont))))
      (continuous_sq_fn hb_cont) U fun _ => hpt_lb _
    rw [regionGibbsProject_sub Rz β
          (f := fun U' => (1 - α) * (a U') ^ 2)
          (g := fun U' => ((1 - α) / α) * (b U' - a U') ^ 2)
          (continuous_const_mul_fn _ (continuous_sq_fn ha_cont))
          (continuous_const_mul_fn _ (continuous_sq_fn (continuous_sub_fn hb_cont ha_cont))) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono_b
    have hdiff_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (b U' - a U') ^ 2) U :=
      regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
    have ha_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (a U') ^ 2) U :=
      regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
    have hu_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (u i U') ^ 2) U :=
      regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
    exact pair_lb_combine_real hα_pos hε_sq_le ha_nn hdiff_nn hu_nn hmono_b hdiff_le
  let S6 := Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) = 6)
  have hS6_card : (S6.card : ℝ) = 4380 := by exact_mod_cast card_shellSix_eq_4380_m58 hk z
  have hsum_mix :
      (1 - 2 * α) * regionGibbsProject Rz β (weightedPatchShellMixedQuad L k W z f) U -
        (4380 * (4 * ε ^ 2 / α)) * regionGibbsProject Rz β (weightedPatchQuadY L k W z f) U ≤
      regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    unfold weightedPatchShellMixedQuad patchShellMixedQuad weightedPatchQuadY
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
          (fun i U' => ∑ j : BlockGrid4D k,
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (weightedRegionResidual W (overlapBlockLinks L k j) (u i) U') ^ 2)
          (fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_const_mul_fn _ (continuous_sq_fn (continuous_weightedRegionResidual hW_cont hW_pos _ (hu_cont i)))) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β (v i) U') ^ 2)
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const_mul_fn _ (continuous_sq_fn (continuous_regionGibbsResidual _ β (hv_cont i)))) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightY (gridRangeDist (i - z)) * (u i U') ^ 2)
        (fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hu_cont i))) U,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
          (fun j U' => (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (weightedRegionResidual W (overlapBlockLinks L k j) (u i) U') ^ 2)
          (fun j _ => continuous_const_mul_fn _ (continuous_sq_fn (continuous_weightedRegionResidual hW_cont hW_pos _ (hu_cont i)))) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun j U' => (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
          (regionGibbsResidual (overlapBlockLinks L k j) β (v i) U') ^ 2)
        (fun j _ => continuous_const_mul_fn _ (continuous_sq_fn (continuous_regionGibbsResidual _ β (hv_cont i)))) U,
      regionGibbsProject_const_mul]
    by_cases hi4 : gridRangeDist (i - z) ≤ 4
    · have hS6_eq1 :
          (∑ j : BlockGrid4D k,
            regionGibbsProject Rz β
              (fun U' => (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (weightedRegionResidual W (overlapBlockLinks L k j) (u i) U') ^ 2) U) =
          ∑ j ∈ S6, rad6WeightY (gridRangeDist (i - z)) *
            regionGibbsProject Rz β
              (fun U' => (weightedRegionResidual W (overlapBlockLinks L k j) (u i) U') ^ 2) U := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : BlockGrid4D k => gridRangeDist (j - z) = 6)]
        have hnot : (∑ j ∈ Finset.univ.filter (fun j : BlockGrid4D k => ¬gridRangeDist (j - z) = 6),
            regionGibbsProject Rz β
              (fun U' => (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (weightedRegionResidual W (overlapBlockLinks L k j) (u i) U') ^ 2) U) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne := (Finset.mem_filter.mp hj).2
          simp [hne, regionGibbsProject_const]
        rw [hnot, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have heq := (Finset.mem_filter.mp hj).2
        simp only [heq, ↓reduceIte]
        exact regionGibbsProject_const_mul Rz β _ _ U
      have hS6_eq2 :
          (∑ j : BlockGrid4D k,
            regionGibbsProject Rz β
              (fun U' => (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (regionGibbsResidual (overlapBlockLinks L k j) β (v i) U') ^ 2) U) =
          ∑ j ∈ S6, rad6WeightY (gridRangeDist (i - z)) *
            regionGibbsProject Rz β
              (fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β (v i) U') ^ 2) U := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : BlockGrid4D k => gridRangeDist (j - z) = 6)]
        have hnot : (∑ j ∈ Finset.univ.filter (fun j : BlockGrid4D k => ¬gridRangeDist (j - z) = 6),
            regionGibbsProject Rz β
              (fun U' => (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (regionGibbsResidual (overlapBlockLinks L k j) β (v i) U') ^ 2) U) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne := (Finset.mem_filter.mp hj).2
          simp [hne, regionGibbsProject_const]
        rw [hnot, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have heq := (Finset.mem_filter.mp hj).2
        simp only [heq, ↓reduceIte]
        exact regionGibbsProject_const_mul Rz β _ _ U
      rw [hS6_eq1, hS6_eq2, Finset.mul_sum]
      have hconst_s6 :
          (4380 * (4 * ε ^ 2 / α)) *
            (rad6WeightY (gridRangeDist (i - z)) * regionGibbsProject Rz β (fun U' => (u i U') ^ 2) U) =
          ∑ _j ∈ S6, rad6WeightY (gridRangeDist (i - z)) *
            ((4 * ε ^ 2 / α) * regionGibbsProject Rz β (fun U' => (u i U') ^ 2) U) := by
        rw [Finset.sum_const, nsmul_eq_mul, hS6_card]
        exact mul_s6_reorder_real 4380 (4 * ε ^ 2 / α) _ _
      rw [hconst_s6, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      exact weight_mul_sub_le_real (rad6WeightY_nonneg (gridRangeDist (i - z)))
        (hpair_lb i j hi4 (Finset.mem_filter.mp hj).2)
    · have hy0 : rad6WeightY (gridRangeDist (i - z)) = 0 :=
        rad6WeightY_eq_zero_of_ge_five (by omega)
      simp [hy0, regionGibbsProject_const]
  have hYW_nn : 0 ≤ regionGibbsProject Rz β (weightedPatchQuadY L k W z f) U :=
    regionGibbsProject_nonneg Rz β U fun _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
  exact shell_coef_combine_real hα_pos hε_sq_le hYW_nn hsum_mix

private theorem weighted_transfer_real_combine
    {θ₁ α κ Yβ YW YW_β RW_β RW_W Rβ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 3)
    (hθ_pos : 0 < ((1 - 2 * α) * θ₁ - α / 50) / (1 + 4 * α))
    (he4_le : Real.exp (4 * κ) ≤ 1 + α / 2160)
    (hYW_nn : 0 ≤ YW)
    (hYβ_le : Yβ ≤ (1 + 2 * α) * Real.exp (2 * κ) * YW)
    (hrhs_rad : Real.exp (-2 * κ) * RW_W ≤ RW_β)
    (hYW_rad : YW_β ≤ Real.exp (2 * κ) * YW)
    (hJW : θ₁ * YW ≤ RW_W)
    (hstep1 : (1 - 2 * α) * RW_β - (α / 100) * YW_β ≤ Rβ) :
    (((1 - 2 * α) * θ₁ - α / 50) / (1 + 4 * α)) * Yβ ≤ Rβ := by
  set θ_out : ℝ := ((1 - 2 * α) * θ₁ - α / 50) / (1 + 4 * α)
  have hcoef_mul :
      (θ_out * ((1 + 2 * α) * Real.exp (2 * κ))) * Real.exp (2 * κ) ≤
        ((1 - 2 * α) * Real.exp (-2 * κ) * θ₁ - (α / 100) * Real.exp (2 * κ)) * Real.exp (2 * κ) := by
    have he_neg : Real.exp (-2 * κ) * Real.exp (2 * κ) = 1 := by
      rw [← Real.exp_add]; simp
    have he_pos : Real.exp (2 * κ) * Real.exp (2 * κ) = Real.exp (4 * κ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrew_r :
        ((1 - 2 * α) * Real.exp (-2 * κ) * θ₁ - (α / 100) * Real.exp (2 * κ)) * Real.exp (2 * κ) =
        (1 - 2 * α) * θ₁ - (α / 100) * Real.exp (4 * κ) := by
      calc ((1 - 2 * α) * Real.exp (-2 * κ) * θ₁ - (α / 100) * Real.exp (2 * κ)) * Real.exp (2 * κ)
          = (1 - 2 * α) * θ₁ * (Real.exp (-2 * κ) * Real.exp (2 * κ)) -
              (α / 100) * (Real.exp (2 * κ) * Real.exp (2 * κ)) := by ring
        _ = (1 - 2 * α) * θ₁ - (α / 100) * Real.exp (4 * κ) := by rw [he_neg, he_pos]; ring
    have hrew_l :
        (θ_out * ((1 + 2 * α) * Real.exp (2 * κ))) * Real.exp (2 * κ) =
        θ_out * ((1 + 2 * α) * Real.exp (4 * κ)) := by
      calc (θ_out * ((1 + 2 * α) * Real.exp (2 * κ))) * Real.exp (2 * κ)
          = θ_out * ((1 + 2 * α) * (Real.exp (2 * κ) * Real.exp (2 * κ))) := by ring
        _ = θ_out * ((1 + 2 * α) * Real.exp (4 * κ)) := by rw [he_pos]
    rw [hrew_l, hrew_r]
    have hden_le : (1 + 2 * α) * Real.exp (4 * κ) ≤ 1 + 4 * α := by
      have hm := mul_le_mul_of_nonneg_left he4_le (by linarith : (0 : ℝ) ≤ 1 + 2 * α)
      have ha2 : α * α ≤ (1 / 3) * α := mul_le_mul_of_nonneg_right hα_le (le_of_lt hα_pos)
      linarith
    have hnum_ge : (1 - 2 * α) * θ₁ - α / 50 ≤ (1 - 2 * α) * θ₁ - (α / 100) * Real.exp (4 * κ) := by
      have he4_2 : Real.exp (4 * κ) ≤ 2 := by linarith
      have hm := mul_le_mul_of_nonneg_left he4_2 (by positivity : (0 : ℝ) ≤ α / 100)
      linarith
    calc
      θ_out * ((1 + 2 * α) * Real.exp (4 * κ))
          ≤ θ_out * (1 + 4 * α) := mul_le_mul_of_nonneg_left hden_le (le_of_lt hθ_pos)
      _ = (1 - 2 * α) * θ₁ - α / 50 := by
            dsimp only [θ_out]
            exact div_mul_cancel₀ _ (ne_of_gt (by linarith))
      _ ≤ (1 - 2 * α) * θ₁ - (α / 100) * Real.exp (4 * κ) := hnum_ge
  have hcoef :
      θ_out * ((1 + 2 * α) * Real.exp (2 * κ)) ≤
        (1 - 2 * α) * Real.exp (-2 * κ) * θ₁ - (α / 100) * Real.exp (2 * κ) :=
    le_of_mul_le_mul_right hcoef_mul (Real.exp_pos (2 * κ))
  have hs2 : ((1 - 2 * α) * Real.exp (-2 * κ) * θ₁) * YW ≤ (1 - 2 * α) * RW_β := by
    calc ((1 - 2 * α) * Real.exp (-2 * κ) * θ₁) * YW
        = ((1 - 2 * α) * Real.exp (-2 * κ)) * (θ₁ * YW) := by ring
      _ ≤ ((1 - 2 * α) * Real.exp (-2 * κ)) * RW_W :=
          mul_le_mul_of_nonneg_left hJW (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))
      _ = (1 - 2 * α) * (Real.exp (-2 * κ) * RW_W) := by ring
      _ ≤ (1 - 2 * α) * RW_β := mul_le_mul_of_nonneg_left hrhs_rad (by linarith)
  have hs3 : (α / 100) * YW_β ≤ ((α / 100) * Real.exp (2 * κ)) * YW := by
    calc (α / 100) * YW_β ≤ (α / 100) * (Real.exp (2 * κ) * YW) :=
          mul_le_mul_of_nonneg_left hYW_rad (by positivity)
      _ = ((α / 100) * Real.exp (2 * κ)) * YW := by ring
  have hs4 : θ_out * Yβ ≤ (θ_out * ((1 + 2 * α) * Real.exp (2 * κ))) * YW := by
    calc θ_out * Yβ ≤ θ_out * ((1 + 2 * α) * Real.exp (2 * κ) * YW) :=
          mul_le_mul_of_nonneg_left hYβ_le (le_of_lt hθ_pos)
      _ = (θ_out * ((1 + 2 * α) * Real.exp (2 * κ))) * YW := by ring
  have hs5 := mul_le_mul_of_nonneg_right hcoef hYW_nn
  linarith [hstep1, hs2, hs3, hs4, hs5]

/-- **Sweep-Free Boundary-Reduced Finite-Model Transfer Theorem for `(J)`**:
If a patch-indexed positive continuous weight family `Wfam` (such as `posTaylorPatchWeight` on the
`O(b³)` retained 3D interface) satisfies `HasWeightedBoundaryReducedJointPatchShellCoercivity` at
`θ₁ ≥ 0` and encloses `boltzmannWeight β` on each `9,031`-block patch `patchShellLinks L k z`
within two-sided log-ratio `κ ≥ 0` satisfying `2160 * (exp(4 * κ) - 1) ≤ α ≤ 1 / 3`, then whenever
`θ_out := ((1 - 2 * α) * θ₁ - α / 50) / (1 + 4 * α) ≤ 66 / 1000` (covering `θ_out = 57 / 1000`),
**full continuous 4D `SU(N)` `HasJointPatchShellCoercivity N L k β θ_out`** holds across **all**
continuous gauge-invariant observables on the entire 4D torus. -/
theorem hasJointPatchShellCoercivity_of_weightedBoundaryReducedEnclosure
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    (hk : ∀ μ : Fin 4, 12 < k μ)
    {Wfam : BlockGrid4D k → GaugeConfig N L → ℝ}
    (hW_cont : ∀ z, Continuous (Wfam z))
    (hW_pos : ∀ z V, 0 < Wfam z V)
    {β θ₁ κ α : ℝ} (hκ : 0 ≤ κ) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 3)
    (hε_small : 2160 * (Real.exp (4 * κ) - 1) ≤ α)
    (hθ_cap : ((1 - 2 * α) * θ₁ - α / 50) / (1 + 4 * α) ≤ (66 : ℝ) / 1000)
    (hsand : ∀ (z : BlockGrid4D k) (U : GaugeConfig N L),
      ∃ C_ext : ℝ, 0 < C_ext ∧
        ∀ v : RegionSub (patchShellLinks L k z) → SUN N,
          Real.exp (-κ) * C_ext * Wfam z (spliceRegionCfg (patchShellLinks L k z) U v) ≤
              boltzmannWeight β (spliceRegionCfg (patchShellLinks L k z) U v) ∧
            boltzmannWeight β (spliceRegionCfg (patchShellLinks L k z) U v) ≤
              Real.exp κ * C_ext * Wfam z (spliceRegionCfg (patchShellLinks L k z) U v))
    (hJW : HasWeightedBoundaryReducedJointPatchShellCoercivity N L k Wfam θ₁) :
    HasJointPatchShellCoercivity N L k β (((1 - 2 * α) * θ₁ - α / 50) / (1 + 4 * α)) := by
  set θ_out : ℝ := ((1 - 2 * α) * θ₁ - α / 50) / (1 + 4 * α)
  rw [hasJointPatchShellCoercivity_iff_boundaryReduced hscale β hθ_cap]
  intro z f hf hfg hf_bdy U
  set Rz := patchShellLinks L k z
  set W := Wfam z
  have hrhs_nn : 0 ≤ regionGibbsProject Rz β
      (fun U' =>
        (patchOpX L k β z f U') ^ 2 +
          ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
          ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U :=
    regionGibbsProject_nonneg Rz β U fun v => by
      have h1 := sq_nonneg (patchOpX L k β z f (spliceRegionCfg Rz U v))
      have h2 := patchQuadX_nonneg L k β z f (spliceRegionCfg Rz U v)
      have h3 := patchShellMixedQuad_nonneg L k β z f (spliceRegionCfg Rz U v)
      linarith
  have hYβ_nn : 0 ≤ regionGibbsProject Rz β (patchQuadY L k β z f) U :=
    regionGibbsProject_nonneg Rz β U fun v => patchQuadY_nonneg L k β z f (spliceRegionCfg Rz U v)
  by_cases hθ_le0 : θ_out ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hθ_le0 hYβ_nn) hrhs_nn
  have hθ_nonpos : 0 < θ_out := lt_of_not_ge hθ_le0
  have hnum_pos : 0 < (1 - 2 * α) * θ₁ - α / 50 := by
    dsimp only [θ_out] at hθ_nonpos
    exact (div_pos_iff_of_pos_right (by linarith)).mp hθ_nonpos
  rcases hsand z U with ⟨C_ext, hC, hsand_U⟩
  set ε : ℝ := Real.exp (4 * κ) - 1
  have hε_nn : 0 ≤ ε := by
    dsimp only [ε]
    have : (1 : ℝ) ≤ Real.exp (4 * κ) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hε_sq_le : ε ^ 2 ≤ α ^ 2 / 4665600 := by
    have h1 : (2160 * ε) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by positivity) hε_small 2
    linarith
  have hd_le : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 6 →
      regionGibbsProject Rz β
        (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U' -
          weightedRegionResidual W (overlapBlockLinks L k i) f U') ^ 2) U ≤
      ε ^ 2 * regionGibbsProject Rz β
        (fun U' => (weightedRegionResidual W (overlapBlockLinks L k i) f U') ^ 2) U :=
    fun i hi => regionGibbsProject_superset_sq_weightedResidual_sub_le
      (hW_cont z) (hW_pos z) (subset_patchShellLinks hi) β hκ hC hsand_U hf
  -- Identity splice `w₀` so `spliceRegionCfg Rz U w₀ = U`
  let w₀ : RegionSub Rz → SUN N := fun e => U e.1
  have hw₀ : spliceRegionCfg Rz U w₀ = U := by
    funext e
    by_cases he : e ∈ Rz
    · exact spliceRegionCfg_apply_mem Rz U w₀ he
    · exact spliceRegionCfg_apply_not_mem Rz U w₀ he
  -- Upper bound on `P_{Rz, β}(patchQuadY β)` in terms of `P_{Rz, W}(weightedPatchQuadY W)`
  have hu_cont : ∀ i, Continuous (weightedRegionResidual W (overlapBlockLinks L k i) f) :=
    fun i => continuous_weightedRegionResidual (hW_cont z) (hW_pos z) _ hf
  have hv_cont : ∀ i, Continuous (regionGibbsResidual (overlapBlockLinks L k i) β f) :=
    fun i => continuous_regionGibbsResidual _ β hf
  have hYW_cont : Continuous (weightedPatchQuadY L k W z f) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hu_cont i).pow 2)
  have hYβ_le_YW :
      regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        (1 + 2 * α) * Real.exp (2 * κ) *
          weightedRegionProject W Rz (weightedPatchQuadY L k W z f) U := by
    have hv_up : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 6 →
        regionGibbsProject Rz β (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U ≤
          (1 + 2 * α) * regionGibbsProject Rz β
            (fun U' => (weightedRegionResidual W (overlapBlockLinks L k i) f U') ^ 2) U := by
      intro i hi
      let u_i := weightedRegionResidual W (overlapBlockLinks L k i) f
      let v_i := regionGibbsResidual (overlapBlockLinks L k i) β f
      let d_i : GaugeConfig N L → ℝ := fun U' => v_i U' - u_i U'
      have hpt : ∀ U', (v_i U') ^ 2 ≤ (1 + α) * (u_i U') ^ 2 + ((1 + α) / α) * (d_i U') ^ 2 := by
        intro U'
        have heq : v_i U' = u_i U' + d_i U' := by dsimp [d_i]; ring
        rw [heq]; exact sq_add_upper_alpha_m58 hα_pos _ _
      have hmono := regionGibbsProject_mono Rz β
        (f := fun U' => (v_i U') ^ 2)
        (g := fun U' => (1 + α) * (u_i U') ^ 2 + ((1 + α) / α) * (d_i U') ^ 2)
        (continuous_sq_fn (hv_cont i))
        (continuous_add_fn (continuous_const_mul_fn _ (continuous_sq_fn (hu_cont i)))
          (continuous_const_mul_fn _ (continuous_sq_fn (continuous_sub_fn (hv_cont i) (hu_cont i)))))
        U fun _ => hpt _
      rw [regionGibbsProject_add Rz β
            (f := fun U' => (1 + α) * (u_i U') ^ 2)
            (g := fun U' => ((1 + α) / α) * (d_i U') ^ 2)
            (continuous_const_mul_fn _ (continuous_sq_fn (hu_cont i)))
            (continuous_const_mul_fn _ (continuous_sq_fn (continuous_sub_fn (hv_cont i) (hu_cont i)))) U,
        regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
      have hcoef : (1 + α) + ((1 + α) / α) * ε ^ 2 ≤ 1 + 2 * α := by
        have h1 : ((1 + α) / α) * ε ^ 2 ≤ ((1 + α) / α) * (α ^ 2 / 4665600) :=
          mul_le_mul_of_nonneg_left hε_sq_le (by positivity)
        have h2 : ((1 + α) / α) * (α ^ 2 / 4665600) = (1 + α) * α / 4665600 := by
          have hne : α ≠ 0 := ne_of_gt hα_pos
          field_simp [hne]
        rw [h2] at h1
        have ha2 : α * α ≤ (1 / 3) * α := mul_le_mul_of_nonneg_right hα_le (le_of_lt hα_pos)
        linarith
      have hu_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (u_i U') ^ 2) U :=
        regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left (hd_le i hi) (by positivity : (0 : ℝ) ≤ (1 + α) / α)
      have hm2 := mul_le_mul_of_nonneg_right hcoef hu_nn
      linarith
    have h1 : regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        (1 + 2 * α) * regionGibbsProject Rz β (weightedPatchQuadY L k W z f) U := by
      unfold patchQuadY weightedPatchQuadY
      rw [regionGibbsProject_finsetSum Rz β Finset.univ
            (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
            (fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hv_cont i))) U,
        regionGibbsProject_finsetSum Rz β Finset.univ
          (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
            (weightedRegionResidual W (overlapBlockLinks L k i) f U') ^ 2)
          (fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hu_cont i))) U,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
      by_cases hi4 : gridRangeDist (i - z) ≤ 4
      · have hm := mul_le_mul_of_nonneg_left (hv_up i (by omega)) (rad6WeightY_nonneg (gridRangeDist (i - z)))
        linarith
      · rw [rad6WeightY_eq_zero_of_ge_five (by omega)]; simp
    have h2 : regionGibbsProject Rz β (weightedPatchQuadY L k W z f) U ≤
        Real.exp (2 * κ) * weightedRegionProject W Rz (weightedPatchQuadY L k W z f) U := by
      have hs := (weighted_vs_wilson_project_sandwich (hW_cont z) (hW_pos z)
        (Finset.Subset.refl Rz) β hC hsand_U w₀ hYW_cont
        (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _))).2
      simpa only [hw₀] using hs
    have hm := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + 2 * α)
    linarith
  -- Lower bound on `P_{Rz, β}(rhs_β)` from active + shell bounds and Radon-Nikodym sandwich
  have hX_lb := weighted_active_X_lower_bound hk (hW_cont z) (hW_pos z) β z hα_pos hα_le
    hε_sq_le hf U hd_le
  have hMix_lb := weighted_shell_mixed_lower_bound hk (hW_cont z) (hW_pos z) β z hκ hα_pos
    hε_sq_le hC hsand_U hf
  let rhsW : GaugeConfig N L → ℝ := fun U' =>
    (weightedPatchOpX L k W z f U') ^ 2 +
      ((1 : ℝ) / 1000) * weightedPatchQuadX L k W z f U' +
      ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k W z f U'
  have hrhsW_cont : Continuous rhsW := by
    have c1 : Continuous (weightedPatchOpX L k W z f) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hu_cont i)
    have c2 : Continuous (weightedPatchQuadX L k W z f) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((hu_cont i).pow 2)
    have c3 : Continuous (weightedPatchShellMixedQuad L k W z f) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_weightedRegionResidual (hW_cont z) (hW_pos z) _ (hu_cont i)).pow 2)
    exact ((c1.pow 2).add (continuous_const.mul c2)).add (continuous_const.mul c3)
  have hrhsW_rad :
      Real.exp (-2 * κ) * weightedRegionProject W Rz rhsW U ≤
        regionGibbsProject Rz β rhsW U := by
    have hs := (weighted_vs_wilson_project_sandwich (hW_cont z) (hW_pos z)
      (Finset.Subset.refl Rz) β hC hsand_U w₀ hrhsW_cont (fun V => by
        dsimp only [rhsW]
        have a1 := sq_nonneg (weightedPatchOpX L k W z f V)
        have a2 : 0 ≤ weightedPatchQuadX L k W z f V :=
          Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)
        have a3 : 0 ≤ weightedPatchShellMixedQuad L k W z f V :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (by split_ifs <;> simp [rad6WeightY_nonneg]) (sq_nonneg _)
        linarith)).1
    simpa only [hw₀] using hs
  have hYW_rad_up :
      regionGibbsProject Rz β (weightedPatchQuadY L k W z f) U ≤
        Real.exp (2 * κ) * weightedRegionProject W Rz (weightedPatchQuadY L k W z f) U := by
    have hs := (weighted_vs_wilson_project_sandwich (hW_cont z) (hW_pos z)
      (Finset.Subset.refl Rz) β hC hsand_U w₀ hYW_cont
      (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _))).2
    simpa only [hw₀] using hs
  have hrhsβ_lin :
      regionGibbsProject Rz β
        (fun U' =>
          (patchOpX L k β z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U =
      regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U +
        ((5922871 : ℝ) / 8682000) * regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    rw [regionGibbsProject_add Rz β
          (f := fun U' => (patchOpX L k β z f U') ^ 2 + ((1 : ℝ) / 1000) * patchQuadX L k β z f U')
          (g := fun U' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U')
          (continuous_add_fn (continuous_sq_fn (continuous_patchOpX L k β z hf))
            (continuous_const_mul_fn _ (continuous_patchQuadX L k β z hf)))
          (continuous_const_mul_fn _ (continuous_patchShellMixedQuad L k β z hf)) U,
      regionGibbsProject_add Rz β
        (f := fun U' => (patchOpX L k β z f U') ^ 2)
        (g := fun U' => ((1 : ℝ) / 1000) * patchQuadX L k β z f U')
        (continuous_sq_fn (continuous_patchOpX L k β z hf))
        (continuous_const_mul_fn _ (continuous_patchQuadX L k β z hf)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul]
  have hrhsW_lin :
      regionGibbsProject Rz β rhsW U =
      regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k W z f U') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U +
        ((5922871 : ℝ) / 8682000) * regionGibbsProject Rz β (weightedPatchShellMixedQuad L k W z f) U := by
    have c1 : Continuous (fun U' => (weightedPatchOpX L k W z f U') ^ 2) :=
      continuous_sq_fn (continuous_finsetSum _ fun i _ => continuous_const_mul_fn _ (hu_cont i))
    have c2 : Continuous (weightedPatchQuadX L k W z f) :=
      continuous_finsetSum _ fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hu_cont i))
    have c3 : Continuous (weightedPatchShellMixedQuad L k W z f) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const_mul_fn _ (continuous_sq_fn (continuous_weightedRegionResidual (hW_cont z) (hW_pos z) _ (hu_cont i)))
    dsimp only [rhsW]
    rw [regionGibbsProject_add Rz β
          (f := fun U' => (weightedPatchOpX L k W z f U') ^ 2 + ((1 : ℝ) / 1000) * weightedPatchQuadX L k W z f U')
          (g := fun U' => ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k W z f U')
          (continuous_add_fn c1 (continuous_const_mul_fn _ c2)) (continuous_const_mul_fn _ c3) U,
      regionGibbsProject_add Rz β
        (f := fun U' => (weightedPatchOpX L k W z f U') ^ 2)
        (g := fun U' => ((1 : ℝ) / 1000) * weightedPatchQuadX L k W z f U')
        c1 (continuous_const_mul_fn _ c2) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul]
  have hJW_at_f := hJW z f hf hfg hf_bdy U
  have hYW_nn : 0 ≤ weightedRegionProject W Rz (weightedPatchQuadY L k W z f) U :=
    weightedRegionProject_nonneg (hW_cont z) (hW_pos z) Rz
      (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)) U
  -- Combine `hJW_at_f` with `hrhsW_rad`, `hYW_rad_up`, and `hYβ_le_YW`
  have he4_le : Real.exp (4 * κ) ≤ 1 + α / 2160 := by
    have : Real.exp (4 * κ) = 1 + ε := by dsimp [ε]; ring
    linarith
  have hX_folded :
      (1 - 2 * α) *
        (regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k W z f U') ^ 2) U +
          ((1 : ℝ) / 1000) * regionGibbsProject Rz β (weightedPatchQuadX L k W z f) U) ≤
      regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U := hX_lb
  have hMix_folded :
      (1 - 2 * α) * ((5922871 : ℝ) / 8682000) *
          regionGibbsProject Rz β (weightedPatchShellMixedQuad L k W z f) U -
        (α / 100) * regionGibbsProject Rz β (weightedPatchQuadY L k W z f) U ≤
      ((5922871 : ℝ) / 8682000) *
        regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := hMix_lb
  have hJW_folded : θ₁ * weightedRegionProject W Rz (weightedPatchQuadY L k W z f) U ≤
      weightedRegionProject W Rz rhsW U := hJW_at_f
  have hstep1 :
      (1 - 2 * α) * regionGibbsProject Rz β rhsW U -
        (α / 100) * regionGibbsProject Rz β (weightedPatchQuadY L k W z f) U ≤
      regionGibbsProject Rz β
        (fun U' =>
          (patchOpX L k β z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U := by
    rw [hrhsβ_lin, hrhsW_lin]
    linarith [hX_folded, hMix_folded]
  exact weighted_transfer_real_combine hα_pos hα_le hθ_nonpos he4_le hYW_nn
    hYβ_le_YW hrhsW_rad hYW_rad_up hJW_folded hstep1



/-- **Concrete `O(b³)` Finite-Anchor + Shifted-Taylor 3D-Interface Reduction for Continuous 4D
`SU(N)` `(J)`**:
On any canonical 4D torus `L` (`24 ≤ b`, `40 * b ≤ L ν`) at coupling `0 ≤ β` with Taylor degree
`4 * e * β ≤ m + 1`, mesh `h > 0`, and any finite `(h / 2)`-anchor dictionary `𝒜 : Finset (SUN N)`
on `SUN N`, if the **4D-volume-independent** error budget
`κ = 24 * β * N * (255982518000 * b ^ 3) * h + (280900224 * b ^ 4) * (1 / 2)^m`
satisfies `2160 * (exp(4 * κ) - 1) ≤ 1 / 40` and `HasWeightedBoundaryReducedJointPatchShellCoercivity`
holds at `θ₁ = 7 / 100` for `posTaylorAnchorInterfaceWeight`, then **exact continuous 4D `SU(N)`
`HasJointPatchShellCoercivity` holds at `θ = 57 / 1000`** across the entire 4D torus. -/
theorem hasJointPatchShellCoercivity_of_finiteAnchorInterfaceTaylorModel
    {N : ℕ} (hN : 1 ≤ N) {b : ℕ} (hb : 24 ≤ b)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ ν : Fin 4, 40 * b ≤ L ν)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hdeg : 4 * Real.exp 1 * β ≤ (m : ℝ) + 1)
    {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ i j : Fin N, ‖(g.1 - a.1) i j‖ ≤ h / 2)
    (hκ_small :
      2160 * (Real.exp (4 * (24 * β * (N : ℝ) * (255982518000 * (b : ℝ) ^ 3) * h +
        (280900224 * (b : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ m))) - 1) ≤ (1 : ℝ) / 40)
    (hJW : HasWeightedBoundaryReducedJointPatchShellCoercivity N L (canonicalBlockGridCount b L)
      (fun z => posTaylorAnchorInterfaceWeight
        (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
        (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
        𝒜 h β m) ((7 : ℝ) / 100)) :
    HasJointPatchShellCoercivity N L (canonicalBlockGridCount b L) β ((57 : ℝ) / 1000) := by
  rcases canonicalBlockGridCount_properties hb hL with ⟨hk40, _hdvd, h20, hup⟩
  have hk12 : ∀ μ : Fin 4, 12 < canonicalBlockGridCount b L μ :=
    fun μ => lt_of_lt_of_le (by norm_num) (hk40 μ)
  set κ_max : ℝ := 24 * β * (N : ℝ) * (255982518000 * (b : ℝ) ^ 3) * h +
    (280900224 * (b : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ m)
  have hκ_nn : 0 ≤ κ_max := by positivity
  have hwiden : ∀ {κ₁ κ₂ C w bw : ℝ}, κ₁ ≤ κ₂ → 0 ≤ C → 0 ≤ w →
      Real.exp (-κ₁) * C * w ≤ bw → bw ≤ Real.exp κ₁ * C * w →
      Real.exp (-κ₂) * C * w ≤ bw ∧ bw ≤ Real.exp κ₂ * C * w := by
    intro κ₁ κ₂ C w bw hle hC_nn hw_nn hlo hhi
    have hCw : 0 ≤ C * w := mul_nonneg hC_nn hw_nn
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hle)) hCw
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hCw
  have hsand_all : ∀ (z : BlockGrid4D (canonicalBlockGridCount b L)) (U : GaugeConfig N L),
      ∃ C_ext : ℝ, 0 < C_ext ∧
        ∀ v : RegionSub (patchShellLinks L (canonicalBlockGridCount b L) z) → SUN N,
          Real.exp (-κ_max) * C_ext *
              posTaylorAnchorInterfaceWeight
                (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
                (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
                𝒜 h β m (spliceRegionCfg (patchShellLinks L (canonicalBlockGridCount b L) z) U v) ≤
              boltzmannWeight β (spliceRegionCfg (patchShellLinks L (canonicalBlockGridCount b L) z) U v) ∧
            boltzmannWeight β (spliceRegionCfg (patchShellLinks L (canonicalBlockGridCount b L) z) U v) ≤
              Real.exp κ_max * C_ext *
                posTaylorAnchorInterfaceWeight
                  (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
                  (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
                  𝒜 h β m (spliceRegionCfg (patchShellLinks L (canonicalBlockGridCount b L) z) U v) := by
    intro z U
    rcases boltzmannWeight_posTaylorAnchorInterfaceWeight_splice_sandwich hN
        (patchShellLinks L (canonicalBlockGridCount b L) z)
        (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z) hh hcover hβ hdeg U with
      ⟨C_ext, hC, hs⟩
    refine ⟨C_ext, hC, fun v => ?_⟩
    have hret_le : ((patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z).card : ℝ) ≤
        255982518000 * (b : ℝ) ^ 3 := by
      exact_mod_cast card_patchRetainedBoundaryLinks_canonical_le_cubic hb hL z
    have hinc_le : ((regionIncidentPlaquettes
          (patchShellLinks L (canonicalBlockGridCount b L) z)).card : ℝ) ≤
        280900224 * (b : ℝ) ^ 4 := by
      exact_mod_cast card_regionIncidentPlaquettes_patchShellLinks_le (by omega) hk12 hup z
    have hm1 : 24 * β * (N : ℝ) *
          ((patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z).card : ℝ) * h ≤
        24 * β * (N : ℝ) * (255982518000 * (b : ℝ) ^ 3) * h :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hret_le (by positivity)) (le_of_lt hh)
    have hm2 : ((regionIncidentPlaquettes
          (patchShellLinks L (canonicalBlockGridCount b L) z)).card : ℝ) * ((1 / 2 : ℝ) ^ m) ≤
        (280900224 * (b : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_right hinc_le (by positivity)
    rcases hs v with ⟨hlo, hhi⟩
    exact hwiden (add_le_add hm1 hm2) (le_of_lt hC)
      (le_of_lt (posTaylorAnchorInterfaceWeight_pos hN _ _ hh hcover hβ m _)) hlo hhi
  have h60 : HasJointPatchShellCoercivity N L (canonicalBlockGridCount b L) β
      (((1 - 2 * ((1 : ℝ) / 40)) * ((7 : ℝ) / 100) - ((1 : ℝ) / 40) / 50) /
        (1 + 4 * ((1 : ℝ) / 40))) :=
    hasJointPatchShellCoercivity_of_weightedBoundaryReducedEnclosure
      h20 hk12
      (fun z => continuous_posTaylorAnchorInterfaceWeight _ _ hh hcover β m)
      (fun z V => posTaylorAnchorInterfaceWeight_pos hN _ _ hh hcover hβ m V)
      hκ_nn (by norm_num) (by norm_num) hκ_small (by norm_num) hsand_all hJW
  exact h60.mono_theta (by norm_num)

/-- Canonical-net specialization of `hasJointPatchShellCoercivity_of_finiteAnchorInterfaceTaylorModel`
using `canonicalFiniteSUNAnchorNet N h : Finset (SUN N)` directly with **no net-existence
assumption**. -/
theorem hasJointPatchShellCoercivity_of_canonicalAnchorInterfaceTaylorModel
    {N : ℕ} (hN : 1 ≤ N) {b : ℕ} (hb : 24 ≤ b)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ ν : Fin 4, 40 * b ≤ L ν)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hdeg : 4 * Real.exp 1 * β ≤ (m : ℝ) + 1)
    {h : ℝ} (hh : 0 < h)
    (hκ_small :
      2160 * (Real.exp (4 * (24 * β * (N : ℝ) * (255982518000 * (b : ℝ) ^ 3) * h +
        (280900224 * (b : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ m))) - 1) ≤ (1 : ℝ) / 40)
    (hJW : HasWeightedBoundaryReducedJointPatchShellCoercivity N L (canonicalBlockGridCount b L)
      (fun z => posTaylorAnchorInterfaceWeight
        (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
        (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
        (canonicalFiniteSUNAnchorNet N h) h β m) ((7 : ℝ) / 100)) :
    HasJointPatchShellCoercivity N L (canonicalBlockGridCount b L) β ((57 : ℝ) / 1000) :=
  hasJointPatchShellCoercivity_of_finiteAnchorInterfaceTaylorModel
    hN hb hL hβ hdeg hh (canonicalFiniteSUNAnchorNet_covers N hh) hκ_small hJW

/-- **End-to-End Continuum 4D `SU(N)` Osterwalder–Schrader Mass-Gap Master Bridge from Concrete
`O(b³)` Finite-Anchor + Shifted-Taylor 3D-Interface `(J)` Certificates and `S_3`-Bounded Open-Box
`(U)`**:
Eliminates any existential continuous discretization map assumption by instantiating
`canonicalFiniteSUNAnchorNet N (h_mesh_ret k) : Finset (SUN N)` on the `O(b³)` retained 3D
block-boundary interface `patchRetainedBoundaryLinks`, while preserving exact continuous `SU(N)`
Haar integration on all `O(b⁴)` discarded 4D bulk interior links, and bridging directly into
`exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank`. -/
theorem exists_continuum_osQuotient_massGap_of_finiteAnchorInterface_and_openBoxSmoothedRank
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk c_uv : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk) (hc_pos : 0 < c_uv)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (m_tay : ℕ → ℕ) (h_mesh_ret : ℕ → ℝ)
    (hfinite_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      let b_k : ℕ := Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2
      0 ≤ βseq k ∧
      4 * Real.exp 1 * βseq k ≤ (m_tay k : ℝ) + 1 ∧
      0 < h_mesh_ret k ∧
      2160 * (Real.exp (4 * (24 * βseq k * (N : ℝ) * (255982518000 * (b_k : ℝ) ^ 3) * h_mesh_ret k +
        (280900224 * (b_k : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ (m_tay k)))) - 1) ≤ (1 : ℝ) / 40 ∧
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        let kgrid := canonicalBlockGridCount b_k L'
        HasWeightedBoundaryReducedJointPatchShellCoercivity N L' kgrid
          (fun z => posTaylorAnchorInterfaceWeight
            (regionIncidentPlaquettes (patchShellLinks L' kgrid z))
            (patchRetainedBoundaryLinks L' kgrid z)
            (canonicalFiniteSUNAnchorNet N (h_mesh_ret k))
            (h_mesh_ret k) (βseq k) (m_tay k)) ((7 : ℝ) / 100))
    (B_int_seq : ∀ k, ι → Finset (Link4D (Lseq k)))
    (B_plaq_seq : ∀ k, ι → Finset (Plaquette4D (Lseq k)))
    (hB_plaq : ∀ k α, ∀ p ∈ B_plaq_seq k α, ∀ e ∈ boundaryFinset p,
      IsClosedPosHalfLink (2 * mseq k) e)
    (dtseq : ℕ → ι → ℝ)
    (Sseq : ℕ → ι → ℕ)
    (p₀_seq : ∀ k, ι → Plaquette4D (Lseq k))
    (hp₀ : ∀ k α, ∀ e ∈ boundaryFinset (p₀_seq k α),
      IsClosedPosHalfLink (2 * mseq k) e)
    (εseq : ℕ → ι → ℝ) (hε_pos : ∀ k α, 0 < εseq k α)
    (hU_witness : ∀ᶠ k in atTop,
      c_uv ≤ osCorrelator N (Lseq k) (βseq k)
        (smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α₀)
          (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
            (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)))
        (mseq k)) :
    let q_J : ℝ := jointPatchShellTargetContraction
    let Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ := fun k α =>
      smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α)
        (openBoxFlowPlaquetteDefect hN (B_int_seq k α) (B_plaq_seq k α)
          (dtseq k α) (Sseq k α) (p₀_seq k α))
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => Fseq k α₀
      | some α => Fseq k α
    c_uv ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        0 < (-Real.log q_J) / d_blk ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        c_uv ^ 2 ≤ Γ none none 0 ∧
        Γ none none 0 ≤ 1 ∧
        c_uv ≤ Γ none none 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        (∀ n : ℕ,
          osQuotientShift hΓ hbd n (osChannelClass hΓ none) ≠ 0 ∧
            c_uv ^ (2 * n + 2) ≤
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ none)) ∧
            c_uv ^ (n + 2) ≤ Γ none none n ∧
            Γ none none n ≤ Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          (-Real.log q_J) / d_blk ≤ m_gap ∧
            m_gap ≤ (-Real.log c_uv) / δ ∧
            Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) ∧
        (∀ Ψ : OSQuotientSpace hΓ,
          0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
        (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
          ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
            Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
              Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            osQuotientNormSq hΓ Ψ *
              Real.exp (-2 * ((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) := by
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
  let bseq : ℕ → ℕ := fun k => ℓseq k / 2
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN hΛ hd βseq hβ_top with ⟨_, hℓ_phys⟩
  have hb24_ev : ∀ᶠ k in atTop, 48 ≤ ℓseq k := by
    filter_upwards [ha0.eventually (gt_mem_nhds (div_pos hd (by norm_num : (0 : ℝ) < 48))),
      hβ_top.eventually_gt_atTop 0] with k hka hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have h48_lt : (48 : ℝ) < d_blk / twoLoopLatticeSpacing N Λ_L (βseq k) := by
      rw [lt_div_iff₀ ha_pos]
      have hmul := mul_lt_mul_of_pos_left hka (by norm_num : (0 : ℝ) < 48)
      have hcancel : (48 : ℝ) * (d_blk / 48) = d_blk := by ring
      linarith
    have hceil : (48 : ℝ) < (ℓseq k : ℝ) := lt_of_lt_of_le h48_lt (Nat.le_ceil _)
    exact le_of_lt (Nat.cast_lt.mp hceil)
  have hmacro_J : ∃ D_phys' D_time' : ℝ, 0 < D_phys' ∧ 0 < D_time' ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time' ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys' ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasJointPatchShellCoercivity N L'
          (canonicalBlockGridCount (bseq k) L') (βseq k) ((57 : ℝ) / 1000) := by
    rcases hfinite_J with ⟨D_phys, D_time, hDp_pos, hDt_pos, hfin_ev⟩
    refine ⟨max D_phys (40 * d_blk), max D_time (20 * d_blk),
      lt_of_lt_of_le hDp_pos (le_max_left _ _),
      lt_of_lt_of_le hDt_pos (le_max_left _ _), ?_⟩
    filter_upwards [hfin_ev, hb24_ev,
      hℓ_phys.eventually (gt_mem_nhds (by linarith : d_blk < 2 * d_blk)),
      hβ_top.eventually_gt_atTop 0] with k hfin hℓ48 hℓ_ub hβk
    intro L' _ M' heven' hDt' hDp'
    rcases hfin with ⟨hβ_nn, hdeg, hh_pos, hκ_sm, hL'_wit⟩
    have hJW := hL'_wit L' M' heven'
      (le_trans (le_max_left _ _) hDt')
      (fun i => le_trans (le_max_left _ _) (hDp' i))
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hb24 : 24 ≤ bseq k := by dsimp only [bseq]; omega
    have h40b_phys :
        ((40 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ 40 * d_blk := by
      have h2b_le : 2 * bseq k ≤ ℓseq k := Nat.mul_div_le (ℓseq k) 2
      have hnat_le : (40 * bseq k : ℕ) ≤ 20 * ℓseq k := by omega
      have hcast_le : ((40 * bseq k : ℕ) : ℝ) ≤ 20 * (ℓseq k : ℝ) := by exact_mod_cast hnat_le
      have hmul_le := mul_le_mul_of_nonneg_right hcast_le (le_of_lt ha_pos)
      linarith
    have hL'_40b : ∀ ν : Fin 4, 40 * bseq k ≤ L' ν := by
      intro ν
      refine Fin.cases ?_ ?_ ν
      · have h20 : 20 * d_blk ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
          le_trans (le_max_right _ _) hDt'
        have hL0 : (L' 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
            2 * ((M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
          rw [heven']; push_cast; ring
        have hle : ((40 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
            (L' 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by linarith
        exact_mod_cast le_of_mul_le_mul_right hle ha_pos
      · intro i
        have h40 : 40 * d_blk ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
          le_trans (le_max_right _ _) (hDp' i)
        have hle : ((40 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
            (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by linarith
        exact_mod_cast le_of_mul_le_mul_right hle ha_pos
    exact hasJointPatchShellCoercivity_of_canonicalAnchorInterfaceTaylorModel
      hN hb24 hL'_40b hβ_nn hdeg hh_pos hκ_sm hJW
  exact exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank
    hN hΛ hδ hd hc_pos α₀ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh hmacro_J
    B_int_seq B_plaq_seq hB_plaq dtseq Sseq p₀_seq hp₀ εseq hε_pos hU_witness

end TruthMines.YangMills4DMassGap
