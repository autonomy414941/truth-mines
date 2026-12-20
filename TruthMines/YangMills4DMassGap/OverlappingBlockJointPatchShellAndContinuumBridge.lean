module

public import TruthMines.YangMills4DMassGap.JointPatchShellDetectabilityAndBoxFlowContinuumBridge

/-!
# Overlapping-Block Joint Patch-Shell Coercivity (`(J)`), Exact Radius-6 `ℤ_5` Positive-Square Reduction, 30-Neighbor Detectability Contraction, and Bounded-Window Continuum Mass-Gap Bridge (`(J) + (U)`)

Formalizes the overlapping-block finite-patch + shell spectral reduction `(J)` and its paired
bounded-window continuum Osterwalder–Schrader mass-gap bridge `(J) + (U)` on four-dimensional
`SU(N)` Wilson lattice gauge theory (`TruthMines.YangMills4DMassGap`):

1. **General-Region 4D `SU(N)` Conditional Gibbs Projections & Plaquette-Disjoint Fubini Commutation**
   (`plaquetteLinks`, `ArePlaquetteDisjoint`, `spliceRegionCfg`, `regionGibbsProject`,
   `regionGibbsResidual`, `regionGibbsProject_subset_left`, `regionGibbsProject_subset_right`,
   `regionGibbsProject_gaugeTransform`, `wilsonExpectation_regionGibbsProject`,
   `regionGibbsProject_zero_comm`, `regionGibbsProject_comm_of_plaquetteDisjoint`,
   `regionGibbsResidual_comm_of_plaquetteDisjoint`):
   Constructs the exact conditional Wilson Gibbs expectation `P_S = regionGibbsProject S β` and
   fluctuation projection `Q_S = I - P_S = regionGibbsResidual S β` for arbitrary link subsets
   `S : Finset (Link4D L)` at all couplings `β ∈ ℝ`, proving continuity, subset tower absorption,
   conditional and global `L²(μ_β)` self-adjointness, global `SU(N)` gauge equivariance, universal
   product-Haar commutation at `β = 0`, and exact Fubini commutation `[P_{S₁}, P_{S₂}] = 0` and
   `[Q_{S₁}, Q_{S₂}] = 0` across all `β ∈ ℝ` whenever `S₁` and `S₂` share no 4D plaquettes.
2. **4D Periodic Range-Metric Overlapping Block Geometry (`overlapBlockLinks`)**
   (`BlockGrid4D`, `liftRange`, `gridRangeDist`, `overlapBlockLinks`,
   `exists_mem_overlapBlockLinks`, `arePlaquetteDisjoint_overlapBlockLinks_of_two_le`,
   `card_gridRangeDist_le`, `card_gridRangeDist_eq_one`,
   `not_both_foldedBoundarySpatialCollars_of_mem_overlapBlockLinks`):
   Defines the 4D periodic block grid `Γ_k = ∏_{μ=0}^3 (ℤ / k_μ ℤ)` with cyclic range metric
   `gridRangeDist` and overlapping link blocks `B_i` of normalized range radius `9/10`, proving
   `100%` link coverage on all tori, zero shared plaquettes whenever `gridRangeDist (i - j) ≥ 2`
   and `20 * k μ ≤ L μ`, exact ball cardinality `(R + 1)^5 - R^5` (`30` nearest neighbors at
   `r = 1`, `4,651` active + `4,380` shell centers at radius `6`), and disjointness of every block
   from at least one of any two folded spatial collars separated by `ℓ` when `9 * L 0 < 5 * k 0 * ℓ`.
3. **Radius-6 `996`-Tuple `ℤ_5` Positive-Square Identity & Auxiliary Global Gap**
   (`z5Kernel`, `z5Kernel_quadForm_eq_four_squares`, `z5Kernel_quadForm_nonneg`,
   `all996_nat_verified`, `HasJointPatchShellCoercivity`,
   `hasJointPatchShellCoercivity_zero_coupling`,
   `auxBlockHamiltonian_sq_ge_of_jointPatchShell`):
   Proves positive semidefiniteness of the `ℤ_5` character kernel `(1, -4/5, 3/10, 3/10, -4/5)` via
   an exact rational 4-square `LDLᵀ` identity, machine-checks all `996` distant displacement classes
   (`2 ≤ r ≤ 10`) in GMP `Nat` arithmetic with zero `native_decide`, verifies unconditional
   all-torus `4D SU(N)` satisfiability of `(J)` at `β = 0` (`θ = 1/4 > 57/1000`), and deduces the
   global auxiliary gap `𝔼_β[(H f)²] ≥ γ(θ) 𝔼_β[f (H f)]` (`γ = 947339 / 534125884 > 0` at
   `θ = 57/1000 > d_0 = 44455583 / 788232500`).
4. **Finite-Volume Spectral-Gap Bootstrap & 30-Neighbor Ordered Detectability Contraction**
   (`auxBlockHamiltonian_dirichlet_ge_of_sq_ge`,
   `hasSpatialBoundarySliceCovarianceDecay_of_jointPatchShell`,
   `hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell`):
   Bootstraps `H² ≥ γ H` on mean-zero observables to `⟨u, H u⟩ ≥ γ ‖u‖²` via monotone bounded
   moment ratios of `|\Gamma_k| I - H` combined with 100%-coverage product-Haar Efron–Stein
   positivity, then applies the arbitrary-order 30-neighbor block sweep `T = P_{z_m} ⋯ P_{z_1}`
   separating two folded spatial collars to obtain universal two-collar contraction
   `q(θ) = (1 + γ(θ) / 900)^{-1/2}` (`q_J = √(480713295600 / 480714242939) < 1` at `θ = 57/1000`)
   and full 4D centered gauge-invariant slab covariance decay.
5. **Paired `(J) + (U)` Continuum 4D `SU(N)` Osterwalder–Schrader Mass-Gap Sandwich**
   (`exists_subseq_continuum_osQuotient_massGap_of_jointPatchShell_and_boundedWindow`):
   Combines macroscopic overlapping-block Joint Patch-Shell coercivity `(J)` at physical block scale
   `b_phys = d_blk / 2 > 0` with a renormalization-free (`Z ≡ 1`) unit-variance bounded positive-time
   window witness `(U)` (`Var_β(W_k) ≤ 1`, `C_{W_k}(m_k) ≥ c_uv > 0` at `m_k a(β_k) → δ > 0`),
   unconditionally discharging `huv_os` with zero temporal-extent schedule beyond `L_{k,μ} a(β_k) → ∞`
   and establishing a non-trivial continuum `OSQuotientSpace hΓ` (`c_uv² ≤ ‖Ψ₀‖² ≤ 1`), universal
   all-sector exponential contraction at physical mass gap `(-ln q_J) / d_blk > 0`, all-time
   positive continuum survival `c_uv^(n + 2) ≤ Γ none none n`, and the two-sided physical mass-gap
   inequality `0 < (-ln q_J) / d_blk ≤ (-ln c_uv) / δ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: General-Region 4D `SU(N)` Conditional Gibbs Projection and Plaquette-Disjoint Fubini Commutation -/

/-- The four directed boundary links of an oriented 4D elementary plaquette `p = (x, μ, ν)`. -/
def plaquetteLinks {L : Fin 4 → ℕ} (p : Plaquette4D L) : Finset (Link4D L) :=
  {(p.1.1, p.1.2.1), (shiftSite p.1.1 p.1.2.1, p.1.2.2),
   (shiftSite p.1.1 p.1.2.2, p.1.2.1), (p.1.1, p.1.2.2)}

theorem plaquetteHolonomy_congr_plaquetteLinks {N : ℕ} {L : Fin 4 → ℕ}
    {U₁ U₂ : GaugeConfig N L} (p : Plaquette4D L)
    (heq : ∀ e ∈ plaquetteLinks p, U₁ e = U₂ e) :
    plaquetteHolonomy U₁ p = plaquetteHolonomy U₂ p := by
  unfold plaquetteHolonomy
  rw [heq (p.1.1, p.1.2.1) (by simp [plaquetteLinks]),
    heq (shiftSite p.1.1 p.1.2.1, p.1.2.2) (by simp [plaquetteLinks]),
    heq (shiftSite p.1.1 p.1.2.2, p.1.2.1) (by simp [plaquetteLinks]),
    heq (p.1.1, p.1.2.2) (by simp [plaquetteLinks])]

/-- Every 4D link `e : Link4D L` lies on the boundary of at least one elementary plaquette. -/
theorem exists_mem_plaquetteLinks {L : Fin 4 → ℕ} (e : Link4D L) :
    ∃ p : Plaquette4D L, e ∈ plaquetteLinks p := by
  rcases e with ⟨x, μ⟩
  by_cases hμ0 : μ = 0
  · subst hμ0
    refine ⟨⟨(x, 0, 1), show (0 : Fin 4) < 1 by decide⟩, ?_⟩
    simp [plaquetteLinks]
  · have h0μ : (0 : Fin 4) < μ := Fin.pos_iff_ne_zero.mpr hμ0
    refine ⟨⟨(x, 0, μ), h0μ⟩, ?_⟩
    simp [plaquetteLinks]

/-- Two link sets `S₁, S₂` are **plaquette-disjoint** if no 4D plaquette has boundary links in
both `S₁` and `S₂`. -/
def ArePlaquetteDisjoint {L : Fin 4 → ℕ} (S₁ S₂ : Finset (Link4D L)) : Prop :=
  ∀ p : Plaquette4D L,
    ¬((∃ e ∈ plaquetteLinks p, e ∈ S₁) ∧ (∃ e ∈ plaquetteLinks p, e ∈ S₂))

theorem ArePlaquetteDisjoint.symm {L : Fin 4 → ℕ} {S₁ S₂ : Finset (Link4D L)}
    (h : ArePlaquetteDisjoint S₁ S₂) : ArePlaquetteDisjoint S₂ S₁ :=
  fun p ⟨h₂, h₁⟩ => h p ⟨h₁, h₂⟩

theorem ArePlaquetteDisjoint.disjoint_links {L : Fin 4 → ℕ} {S₁ S₂ : Finset (Link4D L)}
    (h : ArePlaquetteDisjoint S₁ S₂) : Disjoint S₁ S₂ := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rcases exists_mem_plaquetteLinks e with ⟨p, hep⟩
  exact h p ⟨⟨e, hep, he₁⟩, ⟨e, hep, he₂⟩⟩

/-- Subtype of links belonging to `S`. -/
abbrev RegionSub {L : Fin 4 → ℕ} (S : Finset (Link4D L)) := { e : Link4D L // e ∈ S }

/-- Product `SU(N)` Haar probability measure on links in `S`. -/
noncomputable def regionHaar (N : ℕ) {L : Fin 4 → ℕ} (S : Finset (Link4D L)) :
    Measure (RegionSub S → SUN N) :=
  Measure.pi fun _ : RegionSub S => sunHaar N

instance instIsProbabilityMeasureRegionHaar (N : ℕ) {L : Fin 4 → ℕ} (S : Finset (Link4D L)) :
    IsProbabilityMeasure (regionHaar N S) := by
  unfold regionHaar; infer_instance

instance instIsOpenPosMeasureRegionHaar (N : ℕ) {L : Fin 4 → ℕ} (S : Finset (Link4D L)) :
    (regionHaar N S).IsOpenPosMeasure := by
  unfold regionHaar; infer_instance

/-- Splices link values `v` on `S` into exterior configuration `U` on `Sᶜ`. -/
def spliceRegionCfg {N : ℕ} {L : Fin 4 → ℕ} (S : Finset (Link4D L))
    (U : GaugeConfig N L) (v : RegionSub S → SUN N) : GaugeConfig N L :=
  fun e => if h : e ∈ S then v ⟨e, h⟩ else U e

theorem spliceRegionCfg_apply_mem {N : ℕ} {L : Fin 4 → ℕ} (S : Finset (Link4D L))
    (U : GaugeConfig N L) (v : RegionSub S → SUN N) {e : Link4D L} (he : e ∈ S) :
    spliceRegionCfg S U v e = v ⟨e, he⟩ := by
  simp [spliceRegionCfg, he]

theorem spliceRegionCfg_apply_not_mem {N : ℕ} {L : Fin 4 → ℕ} (S : Finset (Link4D L))
    (U : GaugeConfig N L) (v : RegionSub S → SUN N) {e : Link4D L} (he : e ∉ S) :
    spliceRegionCfg S U v e = U e := by
  simp [spliceRegionCfg, he]

theorem spliceRegionCfg_self {N : ℕ} {L : Fin 4 → ℕ} (S : Finset (Link4D L))
    (U : GaugeConfig N L) :
    spliceRegionCfg S U (fun e => U e.1) = U := by
  funext e
  by_cases he : e ∈ S <;> simp [spliceRegionCfg, he]

theorem spliceRegionCfg_congr_compl {N : ℕ} {L : Fin 4 → ℕ} (S : Finset (Link4D L))
    {U₁ U₂ : GaugeConfig N L} (heq : ∀ e : Link4D L, e ∉ S → U₁ e = U₂ e)
    (v : RegionSub S → SUN N) :
    spliceRegionCfg S U₁ v = spliceRegionCfg S U₂ v := by
  funext e
  by_cases he : e ∈ S
  · simp [spliceRegionCfg, he]
  · simp [spliceRegionCfg, he, heq e he]

theorem spliceRegionCfg_overwrite {N : ℕ} {L : Fin 4 → ℕ}
    {S₁ S₂ : Finset (Link4D L)} (hsub : S₁ ⊆ S₂)
    (U : GaugeConfig N L) (v₁ : RegionSub S₁ → SUN N) (v₂ : RegionSub S₂ → SUN N) :
    spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂ = spliceRegionCfg S₂ U v₂ := by
  refine spliceRegionCfg_congr_compl S₂ (fun e he₂ => ?_) v₂
  have he₁ : e ∉ S₁ := fun h => he₂ (hsub h)
  exact spliceRegionCfg_apply_not_mem S₁ U v₁ he₁

theorem spliceRegionCfg_comm {N : ℕ} {L : Fin 4 → ℕ}
    {S₁ S₂ : Finset (Link4D L)} (hdisj : Disjoint S₁ S₂)
    (U : GaugeConfig N L) (v₁ : RegionSub S₁ → SUN N) (v₂ : RegionSub S₂ → SUN N) :
    spliceRegionCfg S₁ (spliceRegionCfg S₂ U v₂) v₁ =
      spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂ := by
  funext e
  by_cases h₁ : e ∈ S₁
  · have h₂ : e ∉ S₂ := Finset.disjoint_left.mp hdisj h₁
    simp [spliceRegionCfg, h₁, h₂]
  · by_cases h₂ : e ∈ S₂ <;> simp [spliceRegionCfg, h₁, h₂]

theorem continuous_spliceRegionCfg_uncurry (N : ℕ) {L : Fin 4 → ℕ} (S : Finset (Link4D L)) :
    Continuous (fun p : GaugeConfig N L × (RegionSub S → SUN N) =>
      spliceRegionCfg S p.1 p.2) := by
  refine continuous_pi fun e => ?_
  by_cases he : e ∈ S
  · have hfn : (fun p : GaugeConfig N L × (RegionSub S → SUN N) =>
        spliceRegionCfg S p.1 p.2 e) = fun p => p.2 ⟨e, he⟩ := by
      funext p; exact spliceRegionCfg_apply_mem S p.1 p.2 he
    rw [hfn]; exact (continuous_apply (⟨e, he⟩ : RegionSub S)).comp continuous_snd
  · have hfn : (fun p : GaugeConfig N L × (RegionSub S → SUN N) =>
        spliceRegionCfg S p.1 p.2 e) = fun p => p.1 e := by
      funext p; exact spliceRegionCfg_apply_not_mem S p.1 p.2 he
    rw [hfn]; exact (continuous_apply e).comp continuous_fst

theorem continuous_spliceRegionCfg_right {N : ℕ} {L : Fin 4 → ℕ} (S : Finset (Link4D L))
    (U : GaugeConfig N L) :
    Continuous (fun v : RegionSub S → SUN N => spliceRegionCfg S U v) :=
  (continuous_spliceRegionCfg_uncurry N S).comp (continuous_const.prodMk continuous_id)

/-- Conditional Boltzmann partition denominator integrating over link variables in `S`. -/
noncomputable def regionGibbsDenom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  ∫ v : RegionSub S → SUN N, boltzmannWeight β (spliceRegionCfg S U v) ∂(regionHaar N S)

theorem regionGibbsDenom_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (U : GaugeConfig N L) :
    0 < regionGibbsDenom S β U := by
  unfold regionGibbsDenom
  let g : (RegionSub S → SUN N) → ℝ := fun v => boltzmannWeight β (spliceRegionCfg S U v)
  have hg_cont : Continuous g :=
    (continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_right S U)
  have hg_nn : 0 ≤ g := fun v => le_of_lt (boltzmannWeight_pos β _)
  have hg_ne : g (fun _ => 1) ≠ 0 := ne_of_gt (boltzmannWeight_pos β _)
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hg_nn hg_ne

theorem continuous_regionGibbsDenom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) :
    Continuous (regionGibbsDenom (N := N) S β) := by
  have hunc : Continuous (fun p : GaugeConfig N L × (RegionSub S → SUN N) =>
      boltzmannWeight β (spliceRegionCfg S p.1 p.2)) :=
    (continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_uncurry N S)
  have hc := continuous_parametric_integral_of_continuous
    (μ := regionHaar N S)
    (f := fun (U : GaugeConfig N L) (v : RegionSub S → SUN N) =>
      boltzmannWeight β (spliceRegionCfg S U v))
    hunc (s := Set.univ) isCompact_univ
  unfold regionGibbsDenom
  simpa only [Measure.restrict_univ] using hc

/-- **General-Region Conditional Wilson Gibbs Projection (`P_S = regionGibbsProject S β`)**:
Exact conditional expectation `𝔼_β[f | U_{Sᶜ}]` resampling link variables in `S` from the 4D
`SU(N)` Wilson Boltzmann law given the frozen exterior `U|_{Sᶜ}`. -/
noncomputable def regionGibbsProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (∫ v : RegionSub S → SUN N,
      f (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v) ∂(regionHaar N S)) /
    regionGibbsDenom S β U

/-- **General-Region Conditional Gibbs Fluctuation Residual (`Q_S = I - P_S`)**. -/
noncomputable def regionGibbsResidual {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  f U - regionGibbsProject S β f U

theorem continuous_regionGibbsProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (regionGibbsProject S β f) := by
  have hunc : Continuous (fun p : GaugeConfig N L × (RegionSub S → SUN N) =>
      f (spliceRegionCfg S p.1 p.2) * boltzmannWeight β (spliceRegionCfg S p.1 p.2)) :=
    (hf.comp (continuous_spliceRegionCfg_uncurry N S)).mul
      ((continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_uncurry N S))
  have hc := continuous_parametric_integral_of_continuous
    (μ := regionHaar N S)
    (f := fun (U : GaugeConfig N L) (v : RegionSub S → SUN N) =>
      f (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v))
    hunc (s := Set.univ) isCompact_univ
  have hnum : Continuous (fun U : GaugeConfig N L =>
      ∫ v : RegionSub S → SUN N,
        f (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v) ∂(regionHaar N S)) := by
    simpa only [Measure.restrict_univ] using hc
  unfold regionGibbsProject
  exact hnum.div (continuous_regionGibbsDenom S β)
    fun U => ne_of_gt (regionGibbsDenom_pos S β U)

theorem continuous_regionGibbsResidual {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (regionGibbsResidual S β f) :=
  hf.sub (continuous_regionGibbsProject S β hf)

theorem regionGibbsProject_congr_compl {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (f : GaugeConfig N L → ℝ)
    {U₁ U₂ : GaugeConfig N L} (heq : ∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) :
    regionGibbsProject S β f U₁ = regionGibbsProject S β f U₂ := by
  have hs : ∀ v : RegionSub S → SUN N,
      spliceRegionCfg S U₁ v = spliceRegionCfg S U₂ v :=
    spliceRegionCfg_congr_compl S heq
  unfold regionGibbsProject regionGibbsDenom
  simp_rw [hs]

theorem regionGibbsProject_const {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (c : ℝ) (U : GaugeConfig N L) :
    regionGibbsProject S β (fun _ => c) U = c := by
  unfold regionGibbsProject
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c (ne_of_gt (regionGibbsDenom_pos S β U))

theorem regionGibbsProject_const_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (c : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    regionGibbsProject S β (fun U' => c * f U') U = c * regionGibbsProject S β f U := by
  unfold regionGibbsProject
  have hfn : (fun v : RegionSub S → SUN N =>
      (c * f (spliceRegionCfg S U v)) * boltzmannWeight β (spliceRegionCfg S U v)) =
      fun v => c * (f (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v)) := by
    funext v; ring
  rw [hfn, integral_const_mul, mul_div_assoc]

theorem regionGibbsProject_add {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) (U : GaugeConfig N L) :
    regionGibbsProject S β (fun U' => f U' + g U') U =
      regionGibbsProject S β f U + regionGibbsProject S β g U := by
  unfold regionGibbsProject
  have hbw : Continuous (fun v : RegionSub S → SUN N =>
      boltzmannWeight β (spliceRegionCfg S U v)) :=
    (continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_right S U)
  have hfi : Integrable (fun v : RegionSub S → SUN N =>
      f (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v)) (regionHaar N S) :=
    ((hf.comp (continuous_spliceRegionCfg_right S U)).mul hbw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun v : RegionSub S → SUN N =>
      g (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v)) (regionHaar N S) :=
    ((hg.comp (continuous_spliceRegionCfg_right S U)).mul hbw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfn : (fun v : RegionSub S → SUN N =>
      (f (spliceRegionCfg S U v) + g (spliceRegionCfg S U v)) *
        boltzmannWeight β (spliceRegionCfg S U v)) =
      fun v => f (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v) +
        g (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v) := by
    funext v; ring
  rw [hfn, integral_add hfi hgi, add_div]

theorem regionGibbsProject_sub {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) (U : GaugeConfig N L) :
    regionGibbsProject S β (fun U' => f U' - g U') U =
      regionGibbsProject S β f U - regionGibbsProject S β g U := by
  have hrew : (fun U' => f U' - g U') = fun U' => f U' + ((-1 : ℝ) * g U') := by
    funext U'; ring
  rw [hrew,
    regionGibbsProject_add S β (f := f) (g := fun U' => (-1 : ℝ) * g U')
      hf (continuous_const.mul hg) U,
    regionGibbsProject_const_mul]
  ring

theorem regionGibbsProject_finsetSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → GaugeConfig N L → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) (U : GaugeConfig N L) :
    regionGibbsProject S β (fun U' => ∑ i ∈ s, f i U') U =
      ∑ i ∈ s, regionGibbsProject S β (f i) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact regionGibbsProject_const S β 0 U
  | @insert a s ha ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : Continuous (fun U' => ∑ i ∈ s, f i U') :=
        continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hrew : (fun U' => ∑ i ∈ insert a s, f i U') =
          fun U' => f a U' + ∑ i ∈ s, f i U' := by
        funext U'; exact Finset.sum_insert ha
      rw [hrew, regionGibbsProject_add S β hfa hfs,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

theorem regionGibbsProject_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ}
    (U : GaugeConfig N L) (hnn : ∀ v : RegionSub S → SUN N, 0 ≤ f (spliceRegionCfg S U v)) :
    0 ≤ regionGibbsProject S β f U := by
  unfold regionGibbsProject
  exact div_nonneg
    (integral_nonneg fun v =>
      mul_nonneg (hnn v) (le_of_lt (boltzmannWeight_pos β _)))
    (le_of_lt (regionGibbsDenom_pos S β U))

theorem regionGibbsProject_mono {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) (U : GaugeConfig N L)
    (hle : ∀ v : RegionSub S → SUN N,
      f (spliceRegionCfg S U v) ≤ g (spliceRegionCfg S U v)) :
    regionGibbsProject S β f U ≤ regionGibbsProject S β g U := by
  have hnn : 0 ≤ regionGibbsProject S β (fun U' => g U' - f U') U :=
    regionGibbsProject_nonneg S β U fun v => sub_nonneg.mpr (hle v)
  rw [regionGibbsProject_sub S β hg hf U] at hnn
  linarith

theorem regionGibbsProject_of_compl {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {g : GaugeConfig N L → ℝ}
    (hg_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) → g U₁ = g U₂)
    (U : GaugeConfig N L) :
    regionGibbsProject S β g U = g U := by
  have hconst : (fun v : RegionSub S → SUN N =>
      g (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v)) =
      fun v => g U * boltzmannWeight β (spliceRegionCfg S U v) := by
    funext v
    rw [hg_compl (spliceRegionCfg S U v) U
      (fun e he => spliceRegionCfg_apply_not_mem S U v he)]
  unfold regionGibbsProject
  rw [hconst, integral_const_mul]
  exact mul_div_cancel_right₀ (g U) (ne_of_gt (regionGibbsDenom_pos S β U))

theorem regionGibbsProject_mul_left_of_compl {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {g : GaugeConfig N L → ℝ} (f : GaugeConfig N L → ℝ)
    (hg_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) → g U₁ = g U₂)
    (U : GaugeConfig N L) :
    regionGibbsProject S β (fun U' => g U' * f U') U =
      g U * regionGibbsProject S β f U := by
  have hpull : (fun v : RegionSub S → SUN N =>
      (g (spliceRegionCfg S U v) * f (spliceRegionCfg S U v)) *
        boltzmannWeight β (spliceRegionCfg S U v)) =
      fun v => g U *
        (f (spliceRegionCfg S U v) * boltzmannWeight β (spliceRegionCfg S U v)) := by
    funext v
    rw [hg_compl (spliceRegionCfg S U v) U
      (fun e he => spliceRegionCfg_apply_not_mem S U v he), mul_assoc]
  unfold regionGibbsProject
  rw [hpull, integral_const_mul, mul_div_assoc]

/-- Left subset tower absorption: if `S₁ ⊆ S₂`, then `P_{S₂} f` already depends only on `S₂ᶜ ⊆ S₁ᶜ`,
so `P_{S₁} (P_{S₂} f) = P_{S₂} f`. -/
theorem regionGibbsProject_subset_left {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S₁ S₂ : Finset (Link4D L)} (hsub : S₁ ⊆ S₂) (β : ℝ)
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    regionGibbsProject S₁ β (regionGibbsProject S₂ β f) U =
      regionGibbsProject S₂ β f U :=
  regionGibbsProject_of_compl S₁ β
    (fun _ _ heq => regionGibbsProject_congr_compl S₂ β f
      fun e he₂ => heq e fun he₁ => he₂ (hsub he₁)) U

theorem regionGibbsProject_idem {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    regionGibbsProject S β (regionGibbsProject S β f) U = regionGibbsProject S β f U :=
  regionGibbsProject_subset_left (Finset.Subset.refl S) β f U

theorem regionGibbsProject_residual_eq_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (U : GaugeConfig N L) :
    regionGibbsProject S β (regionGibbsResidual S β f) U = 0 := by
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub S β hf (continuous_regionGibbsProject S β hf),
    regionGibbsProject_idem]
  ring

theorem regionGibbsResidual_project_eq_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    regionGibbsResidual S β (regionGibbsProject S β f) U = 0 := by
  unfold regionGibbsResidual
  rw [regionGibbsProject_idem]
  ring

theorem regionGibbsResidual_idem {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (U : GaugeConfig N L) :
    regionGibbsResidual S β (regionGibbsResidual S β f) U = regionGibbsResidual S β f U := by
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub S β hf (continuous_regionGibbsProject S β hf),
    regionGibbsProject_idem]
  ring

/-- Global `SU(N)` gauge equivariance of `regionGibbsProject`: if `f` is gauge-invariant, so is
`regionGibbsProject S β f`. -/
theorem regionGibbsProject_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ}
    (hf_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      f (gaugeTransform γ U) = f U)
    (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    regionGibbsProject S β f (gaugeTransform γ U) = regionGibbsProject S β f U := by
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
        f (spliceRegionCfg S U v) *
          boltzmannWeight β (spliceRegionCfg S U v) ∂(regionHaar N S)) := by
    rw [← hmp.integral_comp' (fun w =>
      f (spliceRegionCfg S (gaugeTransform γ U) w) *
        boltzmannWeight β (spliceRegionCfg S (gaugeTransform γ U) w))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [Function.comp_apply]
    rw [hsplice v, hf_gauge γ, boltzmannWeight, wilsonAction_gaugeTransform, ← boltzmannWeight]
  unfold regionGibbsProject
  rw [hnum, hden]

theorem regionGibbsResidual_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ}
    (hf_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      f (gaugeTransform γ U) = f U)
    (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    regionGibbsResidual S β f (gaugeTransform γ U) = regionGibbsResidual S β f U := by
  unfold regionGibbsResidual
  rw [hf_gauge, regionGibbsProject_gaugeTransform S β hf_gauge]

/-- Right subset tower absorption (`S₁ ⊆ S₂`): resampling `S₁` first and then the larger region
`S₂` equals resampling `S₂` directly (`P_{S₂} (P_{S₁} f) = P_{S₂} f`). -/
private theorem continuous_piEquivPiSubtypeProd_symm
    {ι : Type*} {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (P : ι → Prop) [DecidablePred P] :
    Continuous ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) P).symm) := by
  refine continuous_pi fun e => ?_
  by_cases h : P e
  · have hfn : (fun q : ({ i : ι // P i } → X) × ({ i : ι // ¬P i } → X) =>
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) P).symm q e) =
        fun q => q.1 ⟨e, h⟩ := by
      funext q
      change (Equiv.piEquivPiSubtypeProd P (fun _ : ι => X)).symm q e = q.1 ⟨e, h⟩
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, h]
    rw [hfn]
    exact (continuous_apply (⟨e, h⟩ : { i : ι // P i })).comp continuous_fst
  · have hfn : (fun q : ({ i : ι // P i } → X) × ({ i : ι // ¬P i } → X) =>
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) P).symm q e) =
        fun q => q.2 ⟨e, h⟩ := by
      funext q
      change (Equiv.piEquivPiSubtypeProd P (fun _ : ι => X)).symm q e = q.2 ⟨e, h⟩
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, h]
    rw [hfn]
    exact (continuous_apply (⟨e, h⟩ : { i : ι // ¬P i })).comp continuous_snd

theorem regionGibbsProject_subset_right {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S₁ S₂ : Finset (Link4D L)} (hsub : S₁ ⊆ S₂) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject S₂ β (regionGibbsProject S₁ β f) U =
      regionGibbsProject S₂ β f U := by
  classical
  let P : RegionSub S₂ → Prop := fun e => e.1 ∈ S₁
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RegionSub S₂ => SUN N) P
  have heqv_cont : Continuous eqv.symm := continuous_piEquivPiSubtypeProd_symm P
  let μ₁ := Measure.pi fun _ : { e : RegionSub S₂ // P e } => sunHaar N
  let μ₂ := Measure.pi fun _ : { e : RegionSub S₂ // ¬P e } => sunHaar N
  have hmp_split : MeasurePreserving eqv (regionHaar N S₂) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : RegionSub S₂ => sunHaar N) P
  let embEquiv : { e : RegionSub S₂ // P e } ≃ RegionSub S₁ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hsub y.2⟩, y.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun y => by cases y; rfl }
  let reindex : (RegionSub S₁ → SUN N) ≃ᵐ ({ e : RegionSub S₂ // P e } → SUN N) :=
    MeasurableEquiv.piCongrLeft (fun _ => SUN N) embEquiv.symm
  have hmp_re : MeasurePreserving reindex (regionHaar N S₁) μ₁ :=
    measurePreserving_piCongrLeft (fun _ : { e : RegionSub S₂ // P e } => sunHaar N) embEquiv.symm
  have hsplice_eq : ∀ (w₁ : { e : RegionSub S₂ // P e } → SUN N)
      (w₂ : { e : RegionSub S₂ // ¬P e } → SUN N) (v₁ : RegionSub S₁ → SUN N),
      spliceRegionCfg S₁ (spliceRegionCfg S₂ U (eqv.symm (w₁, w₂))) v₁ =
        spliceRegionCfg S₂ U (eqv.symm (reindex v₁, w₂)) := by
    intro w₁ w₂ v₁
    funext e
    by_cases he₂ : e ∈ S₂
    · by_cases he₁ : e ∈ S₁
      · rw [spliceRegionCfg_apply_mem S₁ _ _ he₁, spliceRegionCfg_apply_mem S₂ _ _ he₂]
        change v₁ ⟨e, he₁⟩ =
          (Equiv.piEquivPiSubtypeProd P (fun _ : RegionSub S₂ => SUN N)).symm
            (reindex v₁, w₂) ⟨e, he₂⟩
        have hPe : P ⟨e, he₂⟩ := he₁
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, hPe, reindex,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, embEquiv]
      · rw [spliceRegionCfg_apply_not_mem S₁ _ _ he₁,
          spliceRegionCfg_apply_mem S₂ _ _ he₂, spliceRegionCfg_apply_mem S₂ _ _ he₂]
        have hPe : ¬P ⟨e, he₂⟩ := he₁
        change (Equiv.piEquivPiSubtypeProd P (fun _ : RegionSub S₂ => SUN N)).symm
            (w₁, w₂) ⟨e, he₂⟩ =
          (Equiv.piEquivPiSubtypeProd P (fun _ : RegionSub S₂ => SUN N)).symm
            (reindex v₁, w₂) ⟨e, he₂⟩
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, hPe]
    · have he₁ : e ∉ S₁ := fun h => he₂ (hsub h)
      rw [spliceRegionCfg_apply_not_mem S₁ _ _ he₁,
        spliceRegionCfg_apply_not_mem S₂ _ _ he₂,
        spliceRegionCfg_apply_not_mem S₂ _ _ he₂]
  have hcont_P1 : Continuous (regionGibbsProject S₁ β f) :=
    continuous_regionGibbsProject S₁ β hf
  have hnum_eq :
      (∫ v₂ : RegionSub S₂ → SUN N,
        regionGibbsProject S₁ β f (spliceRegionCfg S₂ U v₂) *
          boltzmannWeight β (spliceRegionCfg S₂ U v₂) ∂(regionHaar N S₂)) =
      (∫ v₂ : RegionSub S₂ → SUN N,
        f (spliceRegionCfg S₂ U v₂) *
          boltzmannWeight β (spliceRegionCfg S₂ U v₂) ∂(regionHaar N S₂)) := by
    have hL_cont : Continuous (fun v₂ : RegionSub S₂ → SUN N =>
        regionGibbsProject S₁ β f (spliceRegionCfg S₂ U v₂) *
          boltzmannWeight β (spliceRegionCfg S₂ U v₂)) :=
      (hcont_P1.comp (continuous_spliceRegionCfg_right S₂ U)).mul
        ((continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_right S₂ U))
    have hR_cont : Continuous (fun v₂ : RegionSub S₂ → SUN N =>
        f (spliceRegionCfg S₂ U v₂) *
          boltzmannWeight β (spliceRegionCfg S₂ U v₂)) :=
      (hf.comp (continuous_spliceRegionCfg_right S₂ U)).mul
        ((continuous_boltzmannWeight β).comp (continuous_spliceRegionCfg_right S₂ U))
    rw [← hmp_split.symm.integral_comp' (fun v₂ =>
        regionGibbsProject S₁ β f (spliceRegionCfg S₂ U v₂) *
          boltzmannWeight β (spliceRegionCfg S₂ U v₂)),
      ← hmp_split.symm.integral_comp' (fun v₂ =>
        f (spliceRegionCfg S₂ U v₂) * boltzmannWeight β (spliceRegionCfg S₂ U v₂))]
    have hL_int : Integrable (fun q : ({ e : RegionSub S₂ // P e } → SUN N) ×
        ({ e : RegionSub S₂ // ¬P e } → SUN N) =>
        regionGibbsProject S₁ β f (spliceRegionCfg S₂ U (eqv.symm q)) *
          boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm q))) (μ₁.prod μ₂) :=
      (hL_cont.comp heqv_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hR_int : Integrable (fun q : ({ e : RegionSub S₂ // P e } → SUN N) ×
        ({ e : RegionSub S₂ // ¬P e } → SUN N) =>
        f (spliceRegionCfg S₂ U (eqv.symm q)) *
          boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm q))) (μ₁.prod μ₂) :=
      (hR_cont.comp heqv_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ q, regionGibbsProject S₁ β f (spliceRegionCfg S₂ U (eqv.symm q)) *
        boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm q)) ∂(μ₁.prod μ₂)) =
      (∫ q, f (spliceRegionCfg S₂ U (eqv.symm q)) *
        boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm q)) ∂(μ₁.prod μ₂))
    rw [integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w₂ => ?_)
    set cNum : ℝ := ∫ u₁ : { e : RegionSub S₂ // P e } → SUN N,
      f (spliceRegionCfg S₂ U (eqv.symm (u₁, w₂))) *
        boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm (u₁, w₂))) ∂μ₁
    set cDen : ℝ := ∫ u₁ : { e : RegionSub S₂ // P e } → SUN N,
      boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm (u₁, w₂))) ∂μ₁
    have hconst_w₁ : ∀ w₁ : { e : RegionSub S₂ // P e } → SUN N,
        regionGibbsProject S₁ β f (spliceRegionCfg S₂ U (eqv.symm (w₁, w₂))) = cNum / cDen := by
      intro w₁
      unfold regionGibbsProject regionGibbsDenom
      have hn :
          (∫ v₁ : RegionSub S₁ → SUN N,
            f (spliceRegionCfg S₁ (spliceRegionCfg S₂ U (eqv.symm (w₁, w₂))) v₁) *
              boltzmannWeight β
                (spliceRegionCfg S₁ (spliceRegionCfg S₂ U (eqv.symm (w₁, w₂))) v₁)
            ∂(regionHaar N S₁)) = cNum := by
        simp_rw [hsplice_eq w₁ w₂]
        exact hmp_re.integral_comp'
          (fun u₁ => f (spliceRegionCfg S₂ U (eqv.symm (u₁, w₂))) *
            boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm (u₁, w₂))))
      have hd :
          (∫ v₁ : RegionSub S₁ → SUN N,
            boltzmannWeight β
              (spliceRegionCfg S₁ (spliceRegionCfg S₂ U (eqv.symm (w₁, w₂))) v₁)
            ∂(regionHaar N S₁)) = cDen := by
        simp_rw [hsplice_eq w₁ w₂]
        exact hmp_re.integral_comp'
          (fun u₁ => boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm (u₁, w₂))))
      rw [hn, hd]
    have hden_w₂_pos : 0 < cDen := by
      have hd : cDen =
          regionGibbsDenom S₁ β (spliceRegionCfg S₂ U (eqv.symm (fun _ => 1, w₂))) := by
        unfold regionGibbsDenom
        dsimp only [cDen]
        rw [← hmp_re.integral_comp'
          (fun u₁ => boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm (u₁, w₂))))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v₁ => ?_)
        dsimp only [Function.comp_apply]
        rw [← hsplice_eq (fun _ => 1) w₂ v₁]
      rw [hd]
      exact regionGibbsDenom_pos S₁ β _
    dsimp only
    have hrew_int :
        (∫ x : { e : RegionSub S₂ // P e } → SUN N,
          regionGibbsProject S₁ β f (spliceRegionCfg S₂ U (eqv.symm (x, w₂))) *
            boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm (x, w₂))) ∂μ₁) =
        (∫ x : { e : RegionSub S₂ // P e } → SUN N,
          (cNum / cDen) *
            boltzmannWeight β (spliceRegionCfg S₂ U (eqv.symm (x, w₂))) ∂μ₁) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hconst_w₁ x])
    rw [hrew_int, integral_const_mul]
    exact div_mul_cancel₀ cNum (ne_of_gt hden_w₂_pos)
  exact congrArg (· / regionGibbsDenom S₂ β U) hnum_eq

/-- At `S = Finset.univ`, `regionGibbsProject Finset.univ β f U = wilsonExpectation N L β f`. -/
theorem regionGibbsProject_univ_eq_wilsonExpectation {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    regionGibbsProject (Finset.univ : Finset (Link4D L)) β f U =
      wilsonExpectation N L β f := by
  let univEquiv : RegionSub (Finset.univ : Finset (Link4D L)) ≃ Link4D L :=
    { toFun := fun e => e.1
      invFun := fun e => ⟨e, Finset.mem_univ e⟩
      left_inv := fun e => by cases e; rfl
      right_inv := fun _ => rfl }
  let cfgEquiv : (RegionSub (Finset.univ : Finset (Link4D L)) → SUN N) ≃ᵐ GaugeConfig N L :=
    MeasurableEquiv.piCongrLeft (fun _ => SUN N) univEquiv
  have hmp : MeasurePreserving cfgEquiv
      (regionHaar N (Finset.univ : Finset (Link4D L))) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) univEquiv
  have hsp : ∀ v : RegionSub (Finset.univ : Finset (Link4D L)) → SUN N,
      spliceRegionCfg (Finset.univ : Finset (Link4D L)) U v = cfgEquiv v := by
    intro v
    funext e
    simp [spliceRegionCfg, cfgEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, univEquiv]
  unfold regionGibbsProject regionGibbsDenom wilsonExpectation partitionFunction
  simp_rw [hsp]
  rw [hmp.integral_comp' (fun V : GaugeConfig N L => f V * boltzmannWeight β V),
    hmp.integral_comp' (fun V : GaugeConfig N L => boltzmannWeight β V)]

/-- Global Gibbs expectation invariance: `𝔼_β[P_S f] = 𝔼_β[f]` for every `S` and continuous `f`. -/
theorem wilsonExpectation_regionGibbsProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (regionGibbsProject S β f) = wilsonExpectation N L β f := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (regionGibbsProject S β f) U₀,
    regionGibbsProject_subset_right (Finset.subset_univ S) β hf U₀,
    regionGibbsProject_univ_eq_wilsonExpectation β f U₀]

theorem wilsonExpectation_sub_cont {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U - g U) =
      wilsonExpectation N L β f - wilsonExpectation N L β g := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => f U - g U) U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β f U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β g U₀]
  exact regionGibbsProject_sub Finset.univ β hf hg U₀

theorem wilsonExpectation_regionGibbsResidual_eq_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (regionGibbsResidual S β f) = 0 := by
  unfold regionGibbsResidual
  rw [wilsonExpectation_sub_cont β hf (continuous_regionGibbsProject S β hf),
    wilsonExpectation_regionGibbsProject S β hf, sub_self]

/-- Conditional self-adjointness and idempotence inside any superset `S ⊆ R`:
`P_R ((P_S f) * g) = P_R ((P_S f) * (P_S g)) = P_R (f * (P_S g))`. -/
theorem regionGibbsProject_mul_project_of_subset {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) (U : GaugeConfig N L) :
    regionGibbsProject R β (fun U' => regionGibbsProject S β f U' * g U') U =
      regionGibbsProject R β
        (fun U' => regionGibbsProject S β f U' * regionGibbsProject S β g U') U := by
  have hcont_PSf : Continuous (regionGibbsProject S β f) := continuous_regionGibbsProject S β hf
  have htower := regionGibbsProject_subset_right hsub β
    (f := fun U' => regionGibbsProject S β f U' * g U') (hcont_PSf.mul hg) U
  rw [← htower]
  have hpull : regionGibbsProject S β
        (fun U'' => regionGibbsProject S β f U'' * g U'') =
      fun U' => regionGibbsProject S β f U' * regionGibbsProject S β g U' := by
    funext U'
    exact regionGibbsProject_mul_left_of_compl S β g
      (fun _ _ heq => regionGibbsProject_congr_compl S β f heq) U'
  rw [hpull]

theorem regionGibbsProject_mul_residual_of_subset {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) (U : GaugeConfig N L) :
    regionGibbsProject R β (fun U' => regionGibbsResidual S β f U' * g U') U =
      regionGibbsProject R β
        (fun U' => regionGibbsResidual S β f U' * regionGibbsResidual S β g U') U := by
  have hPf : Continuous (regionGibbsProject S β f) := continuous_regionGibbsProject S β hf
  have hPg : Continuous (regionGibbsProject S β g) := continuous_regionGibbsProject S β hg
  have hQf : Continuous (regionGibbsResidual S β f) := continuous_regionGibbsResidual S β hf
  have h2 : (fun U' => regionGibbsResidual S β f U' * regionGibbsResidual S β g U') =
      fun U' => regionGibbsResidual S β f U' * g U' -
        (regionGibbsProject S β g U' * f U' -
          regionGibbsProject S β g U' * regionGibbsProject S β f U') := by
    funext U'; unfold regionGibbsResidual; ring
  have hvan : regionGibbsProject R β
      (fun U' => regionGibbsProject S β g U' * f U' -
        regionGibbsProject S β g U' * regionGibbsProject S β f U') U = 0 := by
    rw [regionGibbsProject_sub R β
      (f := fun U' => regionGibbsProject S β g U' * f U')
      (g := fun U' => regionGibbsProject S β g U' * regionGibbsProject S β f U')
      (hPg.mul hf) (hPg.mul hPf) U,
      regionGibbsProject_mul_project_of_subset hsub β hg hf U, sub_self]
  rw [h2,
    regionGibbsProject_sub R β
      (f := fun U' => regionGibbsResidual S β f U' * g U')
      (g := fun U' => regionGibbsProject S β g U' * f U' -
        regionGibbsProject S β g U' * regionGibbsProject S β f U')
      (hQf.mul hg) ((hPg.mul hf).sub (hPg.mul hPf)) U,
    hvan, sub_zero]

/-- Global `L²(μ_β)` self-adjointness and idempotence of `P_S` and `Q_S`, plus Pythagoras
`𝔼_β[f²] = 𝔼_β[(P_S f)²] + 𝔼_β[(Q_S f)²]`. -/
theorem wilsonExpectation_mul_regionGibbsProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => regionGibbsProject S β f U * g U) =
      wilsonExpectation N L β
        (fun U => regionGibbsProject S β f U * regionGibbsProject S β g U) := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β _ U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β
      (fun U => regionGibbsProject S β f U * regionGibbsProject S β g U) U₀]
  exact regionGibbsProject_mul_project_of_subset (Finset.subset_univ S) β hf hg U₀

theorem wilsonExpectation_mul_regionGibbsResidual {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => regionGibbsResidual S β f U * g U) =
      wilsonExpectation N L β
        (fun U => regionGibbsResidual S β f U * regionGibbsResidual S β g U) := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β _ U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β
      (fun U => regionGibbsResidual S β f U * regionGibbsResidual S β g U) U₀]
  exact regionGibbsProject_mul_residual_of_subset (Finset.subset_univ S) β hf hg U₀

theorem wilsonExpectation_regionGibbsResidual_symm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => regionGibbsResidual S β f U * g U) =
      wilsonExpectation N L β (fun U => f U * regionGibbsResidual S β g U) := by
  rw [wilsonExpectation_mul_regionGibbsResidual S β hf hg]
  have hsym := wilsonExpectation_mul_regionGibbsResidual S β hg hf
  have h1 : (fun U => f U * regionGibbsResidual S β g U) =
      fun U => regionGibbsResidual S β g U * f U := by funext _; ring
  have h2 : (fun U => regionGibbsResidual S β f U * regionGibbsResidual S β g U) =
      fun U => regionGibbsResidual S β g U * regionGibbsResidual S β f U := by funext _; ring
  rw [h1, hsym, h2]

theorem wilsonExpectation_sq_eq_regionGibbs_pythagoras {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (fun U => (f U) ^ 2) =
      wilsonExpectation N L β (fun U => (regionGibbsProject S β f U) ^ 2) +
        wilsonExpectation N L β (fun U => (regionGibbsResidual S β f U) ^ 2) := by
  have hPf : Continuous (regionGibbsProject S β f) := continuous_regionGibbsProject S β hf
  have hQf : Continuous (regionGibbsResidual S β f) := continuous_regionGibbsResidual S β hf
  have horth : wilsonExpectation N L β
      (fun U => regionGibbsResidual S β f U * regionGibbsProject S β f U) = 0 := by
    rw [wilsonExpectation_mul_regionGibbsResidual S β hf hPf]
    simp_rw [regionGibbsResidual_project_eq_zero, mul_zero]
    have h0 : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 := by funext _; ring
    rw [h0, wilsonExpectation_const_mul, zero_mul]
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => (f U) ^ 2) U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => (regionGibbsProject S β f U) ^ 2) U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => (regionGibbsResidual S β f U) ^ 2) U₀]
  have hexp : (fun U => (f U) ^ 2) =
      fun U => ((regionGibbsProject S β f U) ^ 2 + (regionGibbsResidual S β f U) ^ 2) +
        2 * (regionGibbsResidual S β f U * regionGibbsProject S β f U) := by
    funext U; unfold regionGibbsResidual; ring
  rw [hexp,
    regionGibbsProject_add Finset.univ β
      (f := fun U => (regionGibbsProject S β f U) ^ 2 + (regionGibbsResidual S β f U) ^ 2)
      (g := fun U => 2 * (regionGibbsResidual S β f U * regionGibbsProject S β f U))
      ((hPf.pow 2).add (hQf.pow 2)) (continuous_const.mul (hQf.mul hPf)) U₀,
    regionGibbsProject_add Finset.univ β
      (f := fun U => (regionGibbsProject S β f U) ^ 2)
      (g := fun U => (regionGibbsResidual S β f U) ^ 2)
      (hPf.pow 2) (hQf.pow 2) U₀,
    regionGibbsProject_const_mul,
    regionGibbsProject_univ_eq_wilsonExpectation β
      (fun U => regionGibbsResidual S β f U * regionGibbsProject S β f U) U₀,
    horth, mul_zero, add_zero]

/-- At `β = 0` (product Haar measure), `boltzmannWeight 0 U = 1` and `P_{S₁} (P_{S₂} f) = P_{S₁ ∪ S₂} f`,
so **all** region projections `P_{S₁}, P_{S₂}` and residuals `Q_{S₁}, Q_{S₂}` commute even when
`S₁` and `S₂` overlap! -/
theorem boltzmannWeight_zero_eq_one {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) : boltzmannWeight 0 U = 1 := by
  simp [boltzmannWeight, wilsonAction]

theorem regionGibbsDenom_zero_eq_one {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (U : GaugeConfig N L) : regionGibbsDenom S 0 U = 1 := by
  unfold regionGibbsDenom
  simp [boltzmannWeight_zero_eq_one]

theorem regionGibbsProject_zero_eq_union {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S₁ S₂ : Finset (Link4D L)) {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (U : GaugeConfig N L) :
    regionGibbsProject S₁ 0 (regionGibbsProject S₂ 0 f) U =
      regionGibbsProject (S₁ ∪ S₂) 0 f U := by
  classical
  let P : RegionSub (S₁ ∪ S₂) → Prop := fun e => e.1 ∈ S₂
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RegionSub (S₁ ∪ S₂) => SUN N) P
  have heqv_cont : Continuous eqv.symm := continuous_piEquivPiSubtypeProd_symm P
  let μA := Measure.pi fun _ : { e : RegionSub (S₁ ∪ S₂) // P e } => sunHaar N
  let μB := Measure.pi fun _ : { e : RegionSub (S₁ ∪ S₂) // ¬P e } => sunHaar N
  have hmp_split : MeasurePreserving eqv (regionHaar N (S₁ ∪ S₂)) (μA.prod μB) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : RegionSub (S₁ ∪ S₂) => sunHaar N) P
  let embA : { e : RegionSub (S₁ ∪ S₂) // P e } ≃ RegionSub S₂ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, Finset.mem_union_right S₁ y.2⟩, y.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun y => by cases y; rfl }
  let reA : (RegionSub S₂ → SUN N) ≃ᵐ ({ e : RegionSub (S₁ ∪ S₂) // P e } → SUN N) :=
    MeasurableEquiv.piCongrLeft (fun _ => SUN N) embA.symm
  have hmpA : MeasurePreserving reA (regionHaar N S₂) μA :=
    measurePreserving_piCongrLeft (fun _ : { e : RegionSub (S₁ ∪ S₂) // P e } => sunHaar N)
      embA.symm
  let Q : RegionSub S₁ → Prop := fun e => e.1 ∉ S₂
  let eqv₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RegionSub S₁ => SUN N) Q
  have heqv₁_cont : Continuous eqv₁.symm := continuous_piEquivPiSubtypeProd_symm Q
  let μQ := Measure.pi fun _ : { e : RegionSub S₁ // Q e } => sunHaar N
  let μNQ := Measure.pi fun _ : { e : RegionSub S₁ // ¬Q e } => sunHaar N
  have hmp₁ : MeasurePreserving eqv₁ (regionHaar N S₁) (μQ.prod μNQ) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : RegionSub S₁ => sunHaar N) Q
  have : IsProbabilityMeasure μNQ := by dsimp only [μNQ]; infer_instance
  let embB : { e : RegionSub (S₁ ∪ S₂) // ¬P e } ≃ { e : RegionSub S₁ // Q e } :=
    { toFun := fun x =>
        ⟨⟨x.1.1, (Finset.mem_union.mp x.1.2).resolve_right x.2⟩, x.2⟩
      invFun := fun y =>
        ⟨⟨y.1.1, Finset.mem_union_left S₂ y.1.2⟩, y.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun y => by cases y; rfl }
  let reB : ({ e : RegionSub S₁ // Q e } → SUN N) ≃ᵐ
      ({ e : RegionSub (S₁ ∪ S₂) // ¬P e } → SUN N) :=
    MeasurableEquiv.piCongrLeft (fun _ => SUN N) embB.symm
  have hmpB : MeasurePreserving reB μQ μB :=
    measurePreserving_piCongrLeft (fun _ : { e : RegionSub (S₁ ∪ S₂) // ¬P e } => sunHaar N)
      embB.symm
  have hsp : ∀ (q₁ : { e : RegionSub S₁ // Q e } → SUN N)
      (q₂ : { e : RegionSub S₁ // ¬Q e } → SUN N) (v₂ : RegionSub S₂ → SUN N),
      spliceRegionCfg S₂ (spliceRegionCfg S₁ U (eqv₁.symm (q₁, q₂))) v₂ =
        spliceRegionCfg (S₁ ∪ S₂) U (eqv.symm (reA v₂, reB q₁)) := by
    intro q₁ q₂ v₂
    funext e
    by_cases he₂ : e ∈ S₂
    · have heu : e ∈ S₁ ∪ S₂ := Finset.mem_union_right S₁ he₂
      rw [spliceRegionCfg_apply_mem S₂ _ _ he₂, spliceRegionCfg_apply_mem (S₁ ∪ S₂) _ _ heu]
      have hPe : P ⟨e, heu⟩ := he₂
      change v₂ ⟨e, he₂⟩ =
        (Equiv.piEquivPiSubtypeProd P (fun _ : RegionSub (S₁ ∪ S₂) => SUN N)).symm
          (reA v₂, reB q₁) ⟨e, heu⟩
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hPe, reA,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, embA]
    · by_cases he₁ : e ∈ S₁
      · have heu : e ∈ S₁ ∪ S₂ := Finset.mem_union_left S₂ he₁
        rw [spliceRegionCfg_apply_not_mem S₂ _ _ he₂,
          spliceRegionCfg_apply_mem S₁ _ _ he₁,
          spliceRegionCfg_apply_mem (S₁ ∪ S₂) _ _ heu]
        have hQe : Q ⟨e, he₁⟩ := he₂
        have hPe : ¬P ⟨e, heu⟩ := he₂
        change (Equiv.piEquivPiSubtypeProd Q (fun _ : RegionSub S₁ => SUN N)).symm
            (q₁, q₂) ⟨e, he₁⟩ =
          (Equiv.piEquivPiSubtypeProd P (fun _ : RegionSub (S₁ ∪ S₂) => SUN N)).symm
            (reA v₂, reB q₁) ⟨e, heu⟩
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, hQe, hPe, reB,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, embB]
      · have heu : e ∉ S₁ ∪ S₂ := by simp [he₁, he₂]
        rw [spliceRegionCfg_apply_not_mem S₂ _ _ he₂,
          spliceRegionCfg_apply_not_mem S₁ _ _ he₁,
          spliceRegionCfg_apply_not_mem (S₁ ∪ S₂) _ _ heu]
  unfold regionGibbsProject
  simp only [boltzmannWeight_zero_eq_one, regionGibbsDenom_zero_eq_one, mul_one, div_one]
  have hcont_inner : Continuous (fun v₁ : RegionSub S₁ → SUN N =>
      ∫ v₂ : RegionSub S₂ → SUN N,
        f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₂)) := by
    have hc : Continuous (regionGibbsProject S₂ 0 f) := continuous_regionGibbsProject S₂ 0 hf
    have hrew : (fun v₁ : RegionSub S₁ → SUN N =>
        ∫ v₂ : RegionSub S₂ → SUN N,
          f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₂)) =
        fun v₁ => regionGibbsProject S₂ 0 f (spliceRegionCfg S₁ U v₁) := by
      funext v₁
      simp [regionGibbsProject, boltzmannWeight_zero_eq_one, regionGibbsDenom_zero_eq_one]
    rw [hrew]
    exact hc.comp (continuous_spliceRegionCfg_right S₁ U)
  rw [← hmp₁.symm.integral_comp' (fun v₁ =>
      ∫ v₂ : RegionSub S₂ → SUN N,
        f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₂))]
  have hint₁ : Integrable (fun q : ({ e : RegionSub S₁ // Q e } → SUN N) ×
      ({ e : RegionSub S₁ // ¬Q e } → SUN N) =>
      ∫ v₂ : RegionSub S₂ → SUN N,
        f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U (eqv₁.symm q)) v₂) ∂(regionHaar N S₂))
      (μQ.prod μNQ) :=
    (hcont_inner.comp heqv₁_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ q, (∫ v₂ : RegionSub S₂ → SUN N,
      f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U (eqv₁.symm q)) v₂) ∂(regionHaar N S₂))
      ∂(μQ.prod μNQ)) = _
  rw [integral_prod _ hint₁]
  simp_rw [hsp]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [← hmp_split.symm.integral_comp' (fun w => f (spliceRegionCfg (S₁ ∪ S₂) U w))]
  have hintU : Integrable (fun p : ({ e : RegionSub (S₁ ∪ S₂) // P e } → SUN N) ×
      ({ e : RegionSub (S₁ ∪ S₂) // ¬P e } → SUN N) =>
      f (spliceRegionCfg (S₁ ∪ S₂) U (eqv.symm p))) (μA.prod μB) :=
    ((hf.comp (continuous_spliceRegionCfg_right (S₁ ∪ S₂) U)).comp
      heqv_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ q₁, (∫ v₂ : RegionSub S₂ → SUN N,
      f (spliceRegionCfg (S₁ ∪ S₂) U (eqv.symm (reA v₂, reB q₁))) ∂(regionHaar N S₂)) ∂μQ) =
    (∫ p, f (spliceRegionCfg (S₁ ∪ S₂) U (eqv.symm p)) ∂(μA.prod μB))
  rw [integral_prod_symm _ hintU,
    ← hmpB.integral_comp' (fun wB => ∫ wA, f (spliceRegionCfg (S₁ ∪ S₂) U (eqv.symm (wA, wB))) ∂μA)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q₁ => ?_)
  dsimp only [Function.comp_apply]
  exact hmpA.integral_comp'
    (fun wA => f (spliceRegionCfg (S₁ ∪ S₂) U (eqv.symm (wA, reB q₁))))

theorem regionGibbsProject_zero_comm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S₁ S₂ : Finset (Link4D L)) {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (U : GaugeConfig N L) :
    regionGibbsProject S₁ 0 (regionGibbsProject S₂ 0 f) U =
      regionGibbsProject S₂ 0 (regionGibbsProject S₁ 0 f) U := by
  rw [regionGibbsProject_zero_eq_union S₁ S₂ hf U,
    regionGibbsProject_zero_eq_union S₂ S₁ hf U, Finset.union_comm]

theorem regionGibbsResidual_zero_comm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S₁ S₂ : Finset (Link4D L)) {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (U : GaugeConfig N L) :
    regionGibbsResidual S₁ 0 (regionGibbsResidual S₂ 0 f) U =
      regionGibbsResidual S₂ 0 (regionGibbsResidual S₁ 0 f) U := by
  have hP₁ : Continuous (regionGibbsProject S₁ 0 f) := continuous_regionGibbsProject S₁ 0 hf
  have hP₂ : Continuous (regionGibbsProject S₂ 0 f) := continuous_regionGibbsProject S₂ 0 hf
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub S₁ 0 hf hP₂, regionGibbsProject_sub S₂ 0 hf hP₁,
    regionGibbsProject_zero_comm S₁ S₂ hf U]
  ring

/-- **All-Coupling (`β ∈ ℝ`) Exact Plaquette-Disjoint Fubini Commutation**:
Whenever `S₁` and `S₂` share no 4D plaquettes (`ArePlaquetteDisjoint S₁ S₂`), the Wilson Boltzmann
weight factorizes across `v₁ : S₁ → SU(N)` and `v₂ : S₂ → SU(N)`, so
`P_{S₁} (P_{S₂} f) U = P_{S₂} (P_{S₁} f) U` and `Q_{S₁} (Q_{S₂} f) U = Q_{S₂} (Q_{S₁} f) U`
pointwise for every `U : GaugeConfig N L`, every `β ∈ ℝ`, and every continuous `f`. -/
theorem regionGibbsProject_comm_of_plaquetteDisjoint {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S₁ S₂ : Finset (Link4D L)} (hdisj : ArePlaquetteDisjoint S₁ S₂)
    (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject S₁ β (regionGibbsProject S₂ β f) U =
      regionGibbsProject S₂ β (regionGibbsProject S₁ β f) U := by
  classical
  have hlink : Disjoint S₁ S₂ := hdisj.disjoint_links
  let touch (S : Finset (Link4D L)) : Finset (Plaquette4D L) :=
    Finset.univ.filter fun p => ∃ e ∈ plaquetteLinks p, e ∈ S
  let pTerm (V : GaugeConfig N L) (p : Plaquette4D L) : ℝ :=
    1 - ((plaquetteHolonomy V p).1.trace.re) / (N : ℝ)
  let W₁ (v₁ : RegionSub S₁ → SUN N) : ℝ :=
    Real.exp (-(β * ∑ p ∈ touch S₁, pTerm (spliceRegionCfg S₁ U v₁) p))
  let W₂ (v₂ : RegionSub S₂ → SUN N) : ℝ :=
    Real.exp (-(β * ∑ p ∈ touch S₂, pTerm (spliceRegionCfg S₂ U v₂) p))
  let W₀ : ℝ :=
    Real.exp (-(β * ∑ p ∈ Finset.univ.filter (fun p => p ∉ touch S₁ ∧ p ∉ touch S₂),
      pTerm U p))
  have hdisj_touch : Disjoint (touch S₁) (touch S₂) := by
    rw [Finset.disjoint_filter]
    intro p _ h₁ h₂
    exact hdisj p ⟨h₁, h₂⟩
  have hfac : ∀ (v₁ : RegionSub S₁ → SUN N) (v₂ : RegionSub S₂ → SUN N),
      boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) =
        W₁ v₁ * W₂ v₂ * W₀ := by
    intro v₁ v₂
    set V := spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂
    let s₀ := Finset.univ.filter (fun p : Plaquette4D L => p ∉ touch S₁ ∧ p ∉ touch S₂)
    have hdisj₀ : Disjoint (touch S₁ ∪ touch S₂) s₀ := by
      rw [Finset.disjoint_left]
      intro p hp12 hp0
      have h0 := (Finset.mem_filter.mp hp0).2
      rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · exact h0.1 hp1
      · exact h0.2 hp2
    have hunion : (touch S₁ ∪ touch S₂) ∪ s₀ = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s₀]
      tauto
    have h1_congr : ∑ p ∈ touch S₁, pTerm V p =
        ∑ p ∈ touch S₁, pTerm (spliceRegionCfg S₁ U v₁) p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : p ∉ touch S₂ := Finset.disjoint_left.mp hdisj_touch hp
      have hno2 : ∀ e ∈ plaquetteLinks p, e ∉ S₂ := by
        intro e hep he2
        exact hp2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨e, hep, he2⟩⟩)
      dsimp only [pTerm, V]
      rw [plaquetteHolonomy_congr_plaquetteLinks p
        (fun e hep => spliceRegionCfg_apply_not_mem S₂ _ _ (hno2 e hep))]
    have h2_congr : ∑ p ∈ touch S₂, pTerm V p =
        ∑ p ∈ touch S₂, pTerm (spliceRegionCfg S₂ U v₂) p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p ∉ touch S₁ := Finset.disjoint_right.mp hdisj_touch hp
      have hno1 : ∀ e ∈ plaquetteLinks p, e ∉ S₁ := by
        intro e hep he1
        exact hp1 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨e, hep, he1⟩⟩)
      dsimp only [pTerm, V]
      rw [← spliceRegionCfg_comm hlink U v₁ v₂,
        plaquetteHolonomy_congr_plaquetteLinks p
          (fun e hep => spliceRegionCfg_apply_not_mem S₁ _ _ (hno1 e hep))]
    have h0_congr : ∑ p ∈ s₀, pTerm V p = ∑ p ∈ s₀, pTerm U p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      dsimp only [pTerm, V]
      refine congrArg (fun H : SUN N => 1 - H.1.trace.re / (N : ℝ))
        (plaquetteHolonomy_congr_plaquetteLinks p fun e hep => ?_)
      have he2 : e ∉ S₂ := fun h => hp2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨e, hep, h⟩⟩)
      have he1 : e ∉ S₁ := fun h => hp1 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨e, hep, h⟩⟩)
      rw [spliceRegionCfg_apply_not_mem S₂ _ _ he2, spliceRegionCfg_apply_not_mem S₁ _ _ he1]
    have hact : wilsonAction β V =
        β * ∑ p ∈ touch S₁, pTerm (spliceRegionCfg S₁ U v₁) p +
          β * ∑ p ∈ touch S₂, pTerm (spliceRegionCfg S₂ U v₂) p +
          β * ∑ p ∈ s₀, pTerm U p := by
      unfold wilsonAction
      change β * ∑ p : Plaquette4D L, pTerm V p = _
      rw [← hunion, Finset.sum_union hdisj₀, Finset.sum_union hdisj_touch,
        h1_congr, h2_congr, h0_congr]
      ring
    unfold boltzmannWeight
    dsimp only [W₁, W₂, W₀, s₀]
    rw [hact, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hW₁_cont : Continuous W₁ := by
    dsimp only [W₁, pTerm]
    refine Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)).neg)
    exact continuous_const.sub
      ((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy p).comp
          (continuous_spliceRegionCfg_right S₁ U)).subtype_val.matrix_trace)).div_const _)
  have hW₂_cont : Continuous W₂ := by
    dsimp only [W₂, pTerm]
    refine Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)).neg)
    exact continuous_const.sub
      ((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy p).comp
          (continuous_spliceRegionCfg_right S₂ U)).subtype_val.matrix_trace)).div_const _)
  set Z₁ : ℝ := ∫ v₁, W₁ v₁ ∂(regionHaar N S₁)
  set Z₂ : ℝ := ∫ v₂, W₂ v₂ ∂(regionHaar N S₂)
  have hW₀_pos : 0 < W₀ := Real.exp_pos _
  let u₁₀ : RegionSub S₁ → SUN N := fun e => U e.1
  let u₂₀ : RegionSub S₂ → SUN N := fun e => U e.1
  have hW₁₀_pos : 0 < W₁ u₁₀ := Real.exp_pos _
  have hW₂₀_pos : 0 < W₂ u₂₀ := Real.exp_pos _
  have hZ₁_pos : 0 < Z₁ :=
    hW₁_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _)
      (fun _ => le_of_lt (Real.exp_pos _)) (ne_of_gt hW₁₀_pos)
  have hZ₂_pos : 0 < Z₂ :=
    hW₂_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _)
      (fun _ => le_of_lt (Real.exp_pos _)) (ne_of_gt hW₂₀_pos)
  have hP₂_at : ∀ v₁ : RegionSub S₁ → SUN N,
      regionGibbsProject S₂ β f (spliceRegionCfg S₁ U v₁) =
        (∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂ ∂(regionHaar N S₂)) /
          Z₂ := by
    intro v₁
    unfold regionGibbsProject regionGibbsDenom
    have hn : (∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
          boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₂)) =
        (W₁ v₁ * W₀) * ∫ v₂,
          f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂ ∂(regionHaar N S₂) := by
      have hfn : (fun v₂ => f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
            boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)) =
          fun v₂ => (W₁ v₁ * W₀) *
            (f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂) := by
        funext v₂; rw [hfac v₁ v₂]; ring
      rw [hfn, integral_const_mul]
    have hd : (∫ v₂, boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)
          ∂(regionHaar N S₂)) = (W₁ v₁ * W₀) * Z₂ := by
      have hfn : (fun v₂ => boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)) =
          fun v₂ => (W₁ v₁ * W₀) * W₂ v₂ := by
        funext v₂; rw [hfac v₁ v₂]; ring
      rw [hfn, integral_const_mul]
    rw [hn, hd, mul_div_mul_left _ _ (ne_of_gt (mul_pos (Real.exp_pos _) hW₀_pos))]
  have hP₁_at : ∀ v₂ : RegionSub S₂ → SUN N,
      regionGibbsProject S₁ β f (spliceRegionCfg S₂ U v₂) =
        (∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁ ∂(regionHaar N S₁)) /
          Z₁ := by
    intro v₂
    unfold regionGibbsProject regionGibbsDenom
    have hcomm_v : ∀ v₁ : RegionSub S₁ → SUN N,
        spliceRegionCfg S₁ (spliceRegionCfg S₂ U v₂) v₁ =
          spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂ :=
      fun v₁ => spliceRegionCfg_comm hlink U v₁ v₂
    simp_rw [hcomm_v]
    have hn : (∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
          boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₁)) =
        (W₂ v₂ * W₀) * ∫ v₁,
          f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁ ∂(regionHaar N S₁) := by
      have hfn : (fun v₁ => f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
            boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)) =
          fun v₁ => (W₂ v₂ * W₀) *
            (f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁) := by
        funext v₁; rw [hfac v₁ v₂]; ring
      rw [hfn, integral_const_mul]
    have hd : (∫ v₁, boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)
          ∂(regionHaar N S₁)) = (W₂ v₂ * W₀) * Z₁ := by
      have hfn : (fun v₁ => boltzmannWeight β (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)) =
          fun v₁ => (W₂ v₂ * W₀) * W₁ v₁ := by
        funext v₁; rw [hfac v₁ v₂]; ring
      rw [hfn, integral_const_mul]
    rw [hn, hd, mul_div_mul_left _ _ (ne_of_gt (mul_pos (Real.exp_pos _) hW₀_pos))]
  have hbw₁ : ∀ v₁ : RegionSub S₁ → SUN N,
      boltzmannWeight β (spliceRegionCfg S₁ U v₁) = (W₂ u₂₀ * W₀) * W₁ v₁ := by
    intro v₁
    have hs₂ : spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) u₂₀ = spliceRegionCfg S₁ U v₁ := by
      rw [← spliceRegionCfg_comm hlink U v₁ u₂₀, spliceRegionCfg_self S₂ U]
    rw [← hs₂, hfac v₁ u₂₀]; ring
  have hbw₂ : ∀ v₂ : RegionSub S₂ → SUN N,
      boltzmannWeight β (spliceRegionCfg S₂ U v₂) = (W₁ u₁₀ * W₀) * W₂ v₂ := by
    intro v₂
    have hs₁ : spliceRegionCfg S₂ (spliceRegionCfg S₁ U u₁₀) v₂ = spliceRegionCfg S₂ U v₂ := by
      rw [spliceRegionCfg_self S₁ U]
    rw [← hs₁, hfac u₁₀ v₂]; ring
  have hLHS :
      regionGibbsProject S₁ β (regionGibbsProject S₂ β f) U =
        (∫ v₁, (∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
          (W₁ v₁ * W₂ v₂) ∂(regionHaar N S₂)) ∂(regionHaar N S₁)) / (Z₁ * Z₂) := by
    have hnum1 :
        (∫ v₁, regionGibbsProject S₂ β f (spliceRegionCfg S₁ U v₁) *
          boltzmannWeight β (spliceRegionCfg S₁ U v₁) ∂(regionHaar N S₁)) =
        ((W₂ u₂₀ * W₀) / Z₂) *
          ∫ v₁, (∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
            (W₁ v₁ * W₂ v₂) ∂(regionHaar N S₂)) ∂(regionHaar N S₁) := by
      have hfn : (fun v₁ : RegionSub S₁ → SUN N =>
          regionGibbsProject S₂ β f (spliceRegionCfg S₁ U v₁) *
            boltzmannWeight β (spliceRegionCfg S₁ U v₁)) =
          fun v₁ => ((W₂ u₂₀ * W₀) / Z₂) *
            ∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
              ∂(regionHaar N S₂) := by
        funext v₁
        rw [hP₂_at v₁, hbw₁ v₁]
        have hmul : W₁ v₁ * ∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂
              ∂(regionHaar N S₂) =
            ∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
              ∂(regionHaar N S₂) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v₂ => by ring)
        rw [← hmul]; ring
      rw [hfn, integral_const_mul]
    have hden1 : regionGibbsDenom S₁ β U = (W₂ u₂₀ * W₀) * Z₁ := by
      unfold regionGibbsDenom
      simp_rw [hbw₁]
      exact integral_const_mul _ _
    change (∫ v₁, regionGibbsProject S₂ β f (spliceRegionCfg S₁ U v₁) *
        boltzmannWeight β (spliceRegionCfg S₁ U v₁) ∂(regionHaar N S₁)) /
      regionGibbsDenom S₁ β U = _
    rw [hnum1, hden1]
    field_simp [ne_of_gt hZ₁_pos, ne_of_gt hZ₂_pos, ne_of_gt hW₂₀_pos, ne_of_gt hW₀_pos]
  have hRHS :
      regionGibbsProject S₂ β (regionGibbsProject S₁ β f) U =
        (∫ v₂, (∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
          (W₁ v₁ * W₂ v₂) ∂(regionHaar N S₁)) ∂(regionHaar N S₂)) / (Z₁ * Z₂) := by
    have hnum2 :
        (∫ v₂, regionGibbsProject S₁ β f (spliceRegionCfg S₂ U v₂) *
          boltzmannWeight β (spliceRegionCfg S₂ U v₂) ∂(regionHaar N S₂)) =
        ((W₁ u₁₀ * W₀) / Z₁) *
          ∫ v₂, (∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
            (W₁ v₁ * W₂ v₂) ∂(regionHaar N S₁)) ∂(regionHaar N S₂) := by
      have hfn : (fun v₂ : RegionSub S₂ → SUN N =>
          regionGibbsProject S₁ β f (spliceRegionCfg S₂ U v₂) *
            boltzmannWeight β (spliceRegionCfg S₂ U v₂)) =
          fun v₂ => ((W₁ u₁₀ * W₀) / Z₁) *
            ∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
              ∂(regionHaar N S₁) := by
        funext v₂
        rw [hP₁_at v₂, hbw₂ v₂]
        have hmul : W₂ v₂ * ∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁
              ∂(regionHaar N S₁) =
            ∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
              ∂(regionHaar N S₁) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v₁ => by ring)
        rw [← hmul]; ring
      rw [hfn, integral_const_mul]
    have hden2 : regionGibbsDenom S₂ β U = (W₁ u₁₀ * W₀) * Z₂ := by
      unfold regionGibbsDenom
      simp_rw [hbw₂]
      exact integral_const_mul _ _
    change (∫ v₂, regionGibbsProject S₁ β f (spliceRegionCfg S₂ U v₂) *
        boltzmannWeight β (spliceRegionCfg S₂ U v₂) ∂(regionHaar N S₂)) /
      regionGibbsDenom S₂ β U = _
    rw [hnum2, hden2]
    field_simp [ne_of_gt hZ₁_pos, ne_of_gt hZ₂_pos, ne_of_gt hW₁₀_pos, ne_of_gt hW₀_pos]
  let F : (RegionSub S₁ → SUN N) → (RegionSub S₂ → SUN N) → ℝ :=
    fun v₁ v₂ => f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
  have hjoint_cont : Continuous (Function.uncurry F) := by
    have hsp12 : Continuous (fun q : (RegionSub S₁ → SUN N) × (RegionSub S₂ → SUN N) =>
        spliceRegionCfg S₂ (spliceRegionCfg S₁ U q.1) q.2) :=
      (continuous_spliceRegionCfg_uncurry N S₂).comp
        (((continuous_spliceRegionCfg_right S₁ U).comp continuous_fst).prodMk continuous_snd)
    exact (hf.comp hsp12).mul ((hW₁_cont.comp continuous_fst).mul (hW₂_cont.comp continuous_snd))
  have hswap := integral_integral_swap
    (μ := regionHaar N S₁) (ν := regionHaar N S₂) (f := F)
    (hjoint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hLHS, hRHS]
  exact congrArg (· / (Z₁ * Z₂)) hswap

theorem regionGibbsResidual_comm_of_plaquetteDisjoint {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S₁ S₂ : Finset (Link4D L)} (hdisj : ArePlaquetteDisjoint S₁ S₂)
    (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsResidual S₁ β (regionGibbsResidual S₂ β f) U =
      regionGibbsResidual S₂ β (regionGibbsResidual S₁ β f) U := by
  have hP₁ : Continuous (regionGibbsProject S₁ β f) := continuous_regionGibbsProject S₁ β hf
  have hP₂ : Continuous (regionGibbsProject S₂ β f) := continuous_regionGibbsProject S₂ β hf
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub S₁ β hf hP₂, regionGibbsProject_sub S₂ β hf hP₁,
    regionGibbsProject_comm_of_plaquetteDisjoint hdisj β hf U]
  ring

theorem regionGibbsProject_residual_comm_of_plaquetteDisjoint
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S₁ S₂ : Finset (Link4D L)} (hdisj : ArePlaquetteDisjoint S₁ S₂)
    (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsResidual S₁ β (regionGibbsProject S₂ β f) U =
      regionGibbsProject S₂ β (regionGibbsResidual S₁ β f) U := by
  have hP₁ : Continuous (regionGibbsProject S₁ β f) := continuous_regionGibbsProject S₁ β hf
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub S₂ β hf hP₁,
    regionGibbsProject_comm_of_plaquetteDisjoint hdisj β hf U]

/-! ## Section 2: 4D Periodic Range-Metric Overlapping Block Geometry (`overlapBlockLinks`) -/

/-- Periodic 4D coarse block-center grid `Γ_k = ∏_{μ=0}^3 (ℤ / k_μ ℤ)`. -/
abbrev BlockGrid4D (k : Fin 4 → ℕ) := (μ : Fin 4) → ZMod (k μ)

/-- Extends a 4D integer displacement `m : Fin 4 → ℤ` to 5 homogeneous coordinates
`(0, m 0, m 1, m 2, m 3) : Fin 5 → ℤ`. -/
def extCoord5 (m : Fin 4 → ℤ) : Fin 5 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => m 0
  | ⟨2, _⟩ => m 1
  | ⟨3, _⟩ => m 2
  | ⟨4, _⟩ => m 3

@[simp] theorem extCoord5_zero (m : Fin 4 → ℤ) : extCoord5 m 0 = 0 := rfl
@[simp] theorem extCoord5_succ (m : Fin 4 → ℤ) (μ : Fin 4) :
    extCoord5 m μ.succ = m μ := by
  fin_cases μ <;> rfl

/-- Maximum of `(0, m 0, m 1, m 2, m 3)`. -/
def liftMax (m : Fin 4 → ℤ) : ℤ :=
  max 0 (max (m 0) (max (m 1) (max (m 2) (m 3))))

/-- Minimum of `(0, m 0, m 1, m 2, m 3)`. -/
def liftMin (m : Fin 4 → ℤ) : ℤ :=
  min 0 (min (m 0) (min (m 1) (min (m 2) (m 3))))

theorem liftMin_le_extCoord5 (m : Fin 4 → ℤ) (α : Fin 5) :
    liftMin m ≤ extCoord5 m α := by
  fin_cases α <;> dsimp [liftMin, extCoord5] <;> omega

theorem extCoord5_le_liftMax (m : Fin 4 → ℤ) (α : Fin 5) :
    extCoord5 m α ≤ liftMax m := by
  fin_cases α <;> dsimp [liftMax, extCoord5] <;> omega

theorem exists_extCoord5_eq_liftMin (m : Fin 4 → ℤ) :
    ∃ α : Fin 5, extCoord5 m α = liftMin m := by
  by_cases h0 : 0 = liftMin m
  · exact ⟨0, h0⟩
  by_cases h1 : m 0 = liftMin m
  · exact ⟨1, h1⟩
  by_cases h2 : m 1 = liftMin m
  · exact ⟨2, h2⟩
  by_cases h3 : m 2 = liftMin m
  · exact ⟨3, h3⟩
  refine ⟨4, ?_⟩
  dsimp [liftMin, extCoord5] at *
  omega

theorem exists_extCoord5_eq_liftMax (m : Fin 4 → ℤ) :
    ∃ α : Fin 5, extCoord5 m α = liftMax m := by
  by_cases h0 : 0 = liftMax m
  · exact ⟨0, h0⟩
  by_cases h1 : m 0 = liftMax m
  · exact ⟨1, h1⟩
  by_cases h2 : m 1 = liftMax m
  · exact ⟨2, h2⟩
  by_cases h3 : m 2 = liftMax m
  · exact ⟨3, h3⟩
  refine ⟨4, ?_⟩
  dsimp [liftMax, extCoord5] at *
  omega

theorem liftMin_nonpos (m : Fin 4 → ℤ) : liftMin m ≤ 0 :=
  liftMin_le_extCoord5 m 0

theorem liftMax_nonneg (m : Fin 4 → ℤ) : 0 ≤ liftMax m :=
  extCoord5_le_liftMax m 0

/-- Range norm `r(m) = max(0, m_0, m_1, m_2, m_3) - min(0, m_0, m_1, m_2, m_3) ∈ ℕ` on `ℤ⁴`. -/
def liftRange (m : Fin 4 → ℤ) : ℕ :=
  Int.toNat (liftMax m - liftMin m)

theorem liftRange_coe (m : Fin 4 → ℤ) :
    (liftRange m : ℤ) = liftMax m - liftMin m := by
  unfold liftRange
  have h0 : 0 ≤ liftMax m - liftMin m := by
    have h1 := liftMin_nonpos m
    have h2 := liftMax_nonneg m
    omega
  exact Int.toNat_of_nonneg h0

theorem abs_le_liftRange (m : Fin 4 → ℤ) (μ : Fin 4) :
    |m μ| ≤ (liftRange m : ℤ) := by
  have hmin := liftMin_le_extCoord5 m μ.succ
  have hmax := extCoord5_le_liftMax m μ.succ
  have h0min := liftMin_nonpos m
  have h0max := liftMax_nonneg m
  have hrc := liftRange_coe m
  simp only [extCoord5_succ] at hmin hmax
  rw [abs_le]
  omega

theorem liftRange_zero : liftRange (fun _ => 0) = 0 := by decide

theorem liftRange_eq_zero_iff (m : Fin 4 → ℤ) :
    liftRange m = 0 ↔ m = 0 := by
  constructor
  · intro h
    funext μ
    have habs := abs_le_liftRange m μ
    rw [h, Nat.cast_zero, abs_nonpos_iff] at habs
    exact habs
  · rintro rfl
    exact liftRange_zero

theorem liftRange_neg (m : Fin 4 → ℤ) :
    liftRange (-m) = liftRange m := by
  have hmax : liftMax (-m) = -liftMin m := by
    dsimp [liftMax, liftMin]; omega
  have hmin : liftMin (-m) = -liftMax m := by
    dsimp [liftMax, liftMin]; omega
  apply Nat.cast_injective (R := ℤ)
  rw [liftRange_coe, liftRange_coe, hmax, hmin]
  ring

theorem liftRange_add_le (m₁ m₂ : Fin 4 → ℤ) :
    liftRange (m₁ + m₂) ≤ liftRange m₁ + liftRange m₂ := by
  have hmax : liftMax (m₁ + m₂) ≤ liftMax m₁ + liftMax m₂ := by
    rcases exists_extCoord5_eq_liftMax (m₁ + m₂) with ⟨α, hα⟩
    rw [← hα]
    have hex : extCoord5 (m₁ + m₂) α = extCoord5 m₁ α + extCoord5 m₂ α := by
      fin_cases α <;> simp [extCoord5]
    rw [hex]
    exact add_le_add (extCoord5_le_liftMax m₁ α) (extCoord5_le_liftMax m₂ α)
  have hmin : liftMin m₁ + liftMin m₂ ≤ liftMin (m₁ + m₂) := by
    rcases exists_extCoord5_eq_liftMin (m₁ + m₂) with ⟨α, hα⟩
    rw [← hα]
    have hex : extCoord5 (m₁ + m₂) α = extCoord5 m₁ α + extCoord5 m₂ α := by
      fin_cases α <;> simp [extCoord5]
    rw [hex]
    exact add_le_add (liftMin_le_extCoord5 m₁ α) (liftMin_le_extCoord5 m₂ α)
  have hcoe : ((liftRange (m₁ + m₂) : ℕ) : ℤ) ≤ ((liftRange m₁ + liftRange m₂ : ℕ) : ℤ) := by
    rw [Nat.cast_add, liftRange_coe, liftRange_coe, liftRange_coe]
    omega
  exact Int.ofNat_le.mp hcoe

/-- Periodic range metric on `BlockGrid4D k = ∏_{μ=0}^3 (ℤ / k_μ ℤ)`, defined as the minimum of
`liftRange m` over all periodic integer lifts `m : Fin 4 → ℤ` of `d`. -/
noncomputable def gridRangeDist {k : Fin 4 → ℕ} (d : BlockGrid4D k) : ℕ :=
  sInf { r : ℕ | ∃ m : Fin 4 → ℤ, (∀ μ : Fin 4, (m μ : ZMod (k μ)) = d μ) ∧ liftRange m = r }

theorem exists_lift_gridRangeDist {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (d : BlockGrid4D k) :
    ∃ m : Fin 4 → ℤ,
      (∀ μ : Fin 4, (m μ : ZMod (k μ)) = d μ) ∧ liftRange m = gridRangeDist d := by
  let S : Set ℕ :=
    { r : ℕ | ∃ m : Fin 4 → ℤ, (∀ μ : Fin 4, (m μ : ZMod (k μ)) = d μ) ∧ liftRange m = r }
  have hne : S.Nonempty := by
    refine ⟨liftRange (fun μ => ((d μ).val : ℤ)), fun μ => ((d μ).val : ℤ), ?_, rfl⟩
    intro μ
    dsimp only
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact Nat.sInf_mem hne

theorem gridRangeDist_le_of_lift {k : Fin 4 → ℕ} (d : BlockGrid4D k)
    (m : Fin 4 → ℤ) (hm : ∀ μ : Fin 4, (m μ : ZMod (k μ)) = d μ) :
    gridRangeDist d ≤ liftRange m :=
  Nat.sInf_le ⟨m, hm, rfl⟩

@[simp] theorem gridRangeDist_zero {k : Fin 4 → ℕ} :
    gridRangeDist (0 : BlockGrid4D k) = 0 :=
  Nat.eq_zero_of_le_zero
    (le_trans (gridRangeDist_le_of_lift 0 (fun _ => 0) (fun _ => by simp))
      (by rw [liftRange_zero]))

theorem gridRangeDist_eq_zero_iff {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (d : BlockGrid4D k) :
    gridRangeDist d = 0 ↔ d = 0 := by
  constructor
  · intro h
    rcases exists_lift_gridRangeDist d with ⟨m, hm, hr⟩
    rw [h] at hr
    have hm0 : m = 0 := (liftRange_eq_zero_iff m).mp hr
    funext μ
    rw [← hm μ, hm0]
    simp
  · rintro rfl
    exact gridRangeDist_zero

theorem gridRangeDist_neg {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (d : BlockGrid4D k) :
    gridRangeDist (-d) = gridRangeDist d := by
  rcases exists_lift_gridRangeDist d with ⟨m, hm, hr⟩
  rcases exists_lift_gridRangeDist (-d) with ⟨m', hm', hr'⟩
  have h1 : gridRangeDist (-d) ≤ gridRangeDist d := by
    rw [← hr, ← liftRange_neg m]
    exact gridRangeDist_le_of_lift (-d) (-m) fun μ => by simp [hm μ]
  have h2 : gridRangeDist d ≤ gridRangeDist (-d) := by
    rw [← hr', ← liftRange_neg m']
    exact gridRangeDist_le_of_lift d (-m') fun μ => by simp [hm' μ]
  omega

theorem gridRangeDist_add_le {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (d₁ d₂ : BlockGrid4D k) :
    gridRangeDist (d₁ + d₂) ≤ gridRangeDist d₁ + gridRangeDist d₂ := by
  rcases exists_lift_gridRangeDist d₁ with ⟨m₁, hm₁, hr₁⟩
  rcases exists_lift_gridRangeDist d₂ with ⟨m₂, hm₂, hr₂⟩
  rw [← hr₁, ← hr₂]
  refine le_trans (gridRangeDist_le_of_lift (d₁ + d₂) (m₁ + m₂) fun μ => ?_)
    (liftRange_add_le m₁ m₂)
  simp [hm₁ μ, hm₂ μ]

/-- Centered integer lift of `d : BlockGrid4D k` into `(-k_μ / 2, k_μ / 2]`. -/
def centeredGridLift {k : Fin 4 → ℕ} (d : BlockGrid4D k) (μ : Fin 4) : ℤ :=
  if 2 * (d μ).val ≤ k μ then ((d μ).val : ℤ) else ((d μ).val : ℤ) - (k μ : ℤ)

theorem centeredGridLift_cast {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (d : BlockGrid4D k) (μ : Fin 4) :
    (centeredGridLift d μ : ZMod (k μ)) = d μ := by
  unfold centeredGridLift
  split_ifs
  · simp
  · simp

/-- Uniqueness of short periodic lifts: whenever `2 * liftRange m < k μ` for all `μ : Fin 4`,
`m` coincides with `centeredGridLift (fun μ => (m μ : ZMod (k μ)))` and achieves `gridRangeDist`
uniquely. -/
theorem eq_centeredGridLift_of_two_mul_liftRange_lt {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (d : BlockGrid4D k) (m : Fin 4 → ℤ)
    (hm : ∀ μ : Fin 4, (m μ : ZMod (k μ)) = d μ)
    (hshort : ∀ μ : Fin 4, 2 * liftRange m < k μ) :
    m = centeredGridLift d := by
  funext μ
  have habs : |m μ| ≤ (liftRange m : ℤ) := abs_le_liftRange m μ
  have hk_lt : 2 * (liftRange m : ℤ) < (k μ : ℤ) := by exact_mod_cast hshort μ
  have hv_lt : ((d μ).val : ℤ) < (k μ : ℤ) := by exact_mod_cast ZMod.val_lt (d μ)
  have hv_nn : (0 : ℤ) ≤ ((d μ).val : ℤ) := Nat.cast_nonneg _
  have hdvd : ((k μ : ℤ)) ∣ (m μ - ((d μ).val : ℤ)) := by
    have hcast : ((m μ - ((d μ).val : ℤ) : ℤ) : ZMod (k μ)) = 0 := by
      push_cast
      rw [hm μ, ZMod.natCast_zmod_val, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  rcases hdvd with ⟨q, hq⟩
  unfold centeredGridLift
  rw [abs_le] at habs
  split_ifs with hhalf
  · have hhalf' : 2 * ((d μ).val : ℤ) ≤ (k μ : ℤ) := by exact_mod_cast hhalf
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · have hhalf' : (k μ : ℤ) < 2 * ((d μ).val : ℤ) := by
      push Not at hhalf
      exact_mod_cast hhalf
    have hq_neg1 : q = -1 := by nlinarith
    rw [hq_neg1, mul_neg_one] at hq
    omega

theorem gridRangeDist_eq_liftRange_of_short {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (m : Fin 4 → ℤ) (hshort : ∀ μ : Fin 4, 2 * liftRange m < k μ) :
    gridRangeDist (fun μ : Fin 4 => (m μ : ZMod (k μ))) = liftRange m := by
  let d : BlockGrid4D k := fun μ => (m μ : ZMod (k μ))
  have hle : gridRangeDist d ≤ liftRange m := gridRangeDist_le_of_lift d m (fun _ => rfl)
  rcases exists_lift_gridRangeDist d with ⟨m', hm', hr'⟩
  have hshort' : ∀ μ : Fin 4, 2 * liftRange m' < k μ := fun μ => by
    have := hshort μ; omega
  have heq₁ := eq_centeredGridLift_of_two_mul_liftRange_lt d m (fun _ => rfl) hshort
  have heq₂ := eq_centeredGridLift_of_two_mul_liftRange_lt d m' hm' hshort'
  rw [← hr', heq₂, ← heq₁]

/-! ### Normalized Rational Range Radius `9/10` Overlapping Link Blocks (`overlapBlockLinks`) -/

/-- Rational range `max(0, α_0, α_1, α_2, α_3) - min(0, α_0, α_1, α_2, α_3) ∈ ℚ` of a 4D rational
vector `α : Fin 4 → ℚ`. -/
def ratRange4 (α : Fin 4 → ℚ) : ℚ :=
  max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) -
    min 0 (min (α 0) (min (α 1) (min (α 2) (α 3))))

private def extRat5 (α : Fin 4 → ℚ) : Fin 5 → ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => α 0
  | ⟨2, _⟩ => α 1
  | ⟨3, _⟩ => α 2
  | ⟨4, _⟩ => α 3

private theorem extRat5_succ (α : Fin 4 → ℚ) (μ : Fin 4) :
    extRat5 α μ.succ = α μ := by
  fin_cases μ <;> rfl

private theorem ratRange4_min_le (α : Fin 4 → ℚ) (j : Fin 5) :
    min 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))) ≤ extRat5 α j := by
  fin_cases j <;> dsimp [extRat5]
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  · exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

private theorem ratRange4_le_max (α : Fin 4 → ℚ) (j : Fin 5) :
    extRat5 α j ≤ max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) := by
  fin_cases j <;> dsimp [extRat5]
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem abs_le_ratRange4 (α : Fin 4 → ℚ) (μ : Fin 4) :
    |α μ| ≤ ratRange4 α := by
  have h1 := ratRange4_min_le α μ.succ
  have h2 := ratRange4_le_max α μ.succ
  have h01 := ratRange4_min_le α 0
  have h02 := ratRange4_le_max α 0
  rw [extRat5_succ] at h1 h2
  dsimp [extRat5] at h01 h02
  unfold ratRange4
  rw [abs_le]
  constructor <;> linarith

theorem ratRange4_le_of_bounds (α : Fin 4 → ℚ) {lo hi : ℚ}
    (h0_lo : lo ≤ 0) (h0_hi : 0 ≤ hi)
    (hlo : ∀ μ : Fin 4, lo ≤ α μ) (hhi : ∀ μ : Fin 4, α μ ≤ hi) :
    ratRange4 α ≤ hi - lo := by
  have hmax : max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) ≤ hi := by
    refine max_le h0_hi (max_le (hhi 0) (max_le (hhi 1) (max_le (hhi 2) (hhi 3))))
  have hmin : lo ≤ min 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))) := by
    refine le_min h0_lo (le_min (hlo 0) (le_min (hlo 1) (le_min (hlo 2) (hlo 3))))
  unfold ratRange4
  linarith

private theorem ratRange4_neg_le (α : Fin 4 → ℚ) :
    ratRange4 (-α) ≤ ratRange4 α := by
  have h0_hi : (0 : ℚ) ≤ max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) :=
    ratRange4_le_max α 0
  have h0_lo : min 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))) ≤ 0 :=
    ratRange4_min_le α 0
  have h := ratRange4_le_of_bounds (-α)
    (lo := -max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))))
    (hi := -min 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))))
    (by linarith) (by linarith)
    (fun μ => by
      have hm := ratRange4_le_max α μ.succ
      rw [extRat5_succ] at hm
      change _ ≤ -α μ
      linarith)
    (fun μ => by
      have hm := ratRange4_min_le α μ.succ
      rw [extRat5_succ] at hm
      change -α μ ≤ _
      linarith)
  have hgoal : -min 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))) -
      -max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) = ratRange4 α := by
    unfold ratRange4; ring
  linarith [h, hgoal]

theorem ratRange4_neg (α : Fin 4 → ℚ) :
    ratRange4 (-α) = ratRange4 α := by
  have h1 := ratRange4_neg_le α
  have h2 := ratRange4_neg_le (-α)
  rw [neg_neg] at h2
  linarith

theorem ratRange4_add_le (α β : Fin 4 → ℚ) :
    ratRange4 (α + β) ≤ ratRange4 α + ratRange4 β := by
  have h := ratRange4_le_of_bounds (α + β)
    (lo := min 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))) +
      min 0 (min (β 0) (min (β 1) (min (β 2) (β 3)))))
    (hi := max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) +
      max 0 (max (β 0) (max (β 1) (max (β 2) (β 3)))))
    (add_nonpos (ratRange4_min_le α 0) (ratRange4_min_le β 0))
    (add_nonneg (ratRange4_le_max α 0) (ratRange4_le_max β 0))
    (fun μ => by
      have ha := ratRange4_min_le α μ.succ
      have hb := ratRange4_min_le β μ.succ
      rw [extRat5_succ] at ha hb
      exact add_le_add ha hb)
    (fun μ => by
      have ha := ratRange4_le_max α μ.succ
      have hb := ratRange4_le_max β μ.succ
      rw [extRat5_succ] at ha hb
      exact add_le_add ha hb)
  have hgoal :
      (max 0 (max (α 0) (max (α 1) (max (α 2) (α 3)))) +
        max 0 (max (β 0) (max (β 1) (max (β 2) (β 3))))) -
      (min 0 (min (α 0) (min (α 1) (min (α 2) (α 3)))) +
        min 0 (min (β 0) (min (β 1) (min (β 2) (β 3))))) =
      ratRange4 α + ratRange4 β := by
    unfold ratRange4; ring
  linarith [h, hgoal]

theorem ratRange4_intCast (m : Fin 4 → ℤ) :
    ratRange4 (fun μ => (m μ : ℚ)) = (liftRange m : ℚ) := by
  have hrc : (liftRange m : ℚ) = (liftMax m : ℚ) - (liftMin m : ℚ) := by
    exact_mod_cast liftRange_coe m
  rw [hrc]
  unfold ratRange4 liftMax liftMin
  push_cast
  rfl

/-- Normalized grid displacement `(x_ν / b_ν) - (i_ν + m_ν k_ν) ∈ ℚ` with `b_ν = L_ν / k_ν`. -/
def blockRelCoord (L k : Fin 4 → ℕ) (x : Site4D L) (i : BlockGrid4D k)
    (m : Fin 4 → ℤ) (ν : Fin 4) : ℚ :=
  ((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) - (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ))

/-- Membership predicate for overlapping block `B_i`: positive links `(x, μ₀)` whose starting site
`x` lies within normalized cyclic range distance `≤ 9 / 10` of grid center `i ∈ BlockGrid4D k`. -/
def IsInOverlapBlock (L k : Fin 4 → ℕ) (i : BlockGrid4D k) (e : Link4D L) : Prop :=
  ∃ m : Fin 4 → ℤ, ratRange4 (blockRelCoord L k e.1 i m) ≤ (9 : ℚ) / 10

/-- Finite link set `B_i ⊆ Link4D L` of overlapping 4D block `i ∈ BlockGrid4D k`. -/
noncomputable def overlapBlockLinks (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (i : BlockGrid4D k) :
    Finset (Link4D L) := by
  classical
  exact Finset.univ.filter (IsInOverlapBlock L k i)

theorem mem_overlapBlockLinks_iff {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {i : BlockGrid4D k} {e : Link4D L} :
    e ∈ overlapBlockLinks L k i ↔ IsInOverlapBlock L k i e := by
  classical
  simp [overlapBlockLinks]

/-- Circle-gap pigeonhole lemma on `[0, 1) ∩ ℚ`: for any four rationals `f : Fin 4 → ℚ` in
`[0, 1)`, there exists a cut `c ∈ [0, 4/5]` such that every `f ν` satisfies either `f ν ≤ c` or
`f ν - 1 ≥ c - 4/5` (cutting the circle at the largest of the 5 gaps among `{0, f_0, f_1, f_2, f_3}`). -/
private theorem exists_circle_cut_four_fifths (f : Fin 4 → ℚ)
    (h0 : ∀ ν : Fin 4, 0 ≤ f ν) (h1 : ∀ ν : Fin 4, f ν < 1) :
    ∃ c : ℚ, 0 ≤ c ∧ c ≤ (4 : ℚ) / 5 ∧
      ∀ ν : Fin 4, f ν ≤ c ∨ c - (4 : ℚ) / 5 ≤ f ν - 1 := by
  let l : List ℚ := ([f 0, f 1, f 2, f 3]).insertionSort (· ≤ ·)
  have hperm : l.Perm [f 0, f 1, f 2, f 3] := List.perm_insertionSort _ _
  have hlen : l.length = 4 := by rw [hperm.length_eq]; rfl
  have hsort : List.Pairwise (· ≤ ·) l := List.pairwise_insertionSort (· ≤ ·) [f 0, f 1, f 2, f 3]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hmem_f : ∀ ν : Fin 4, f ν ∈ [a, b, d, e] := by
      intro ν
      refine hperm.symm.subset ?_
      fin_cases ν <;> simp
    have ha_mem : a ∈ [f 0, f 1, f 2, f 3] := hperm.subset (by simp)
    have he_mem : e ∈ [f 0, f 1, f 2, f 3] := hperm.subset (by simp)
    have ha0 : 0 ≤ a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl <;> exact h0 _
    have he1 : e < 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
      rcases he_mem with rfl | rfl | rfl | rfl <;> exact h1 _
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
    rcases hsort with ⟨⟨hab, _, _⟩, ⟨hbd, _⟩, hde⟩
    -- At least one of the 5 gaps (a - 0), (b - a), (d - b), (e - d), (1 - e) is >= 1/5
    by_cases hg0 : (1 : ℚ) / 5 ≤ a
    · refine ⟨0, le_rfl, by norm_num, fun ν => Or.inr ?_⟩
      have hm := hmem_f ν
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> linarith
    by_cases hg1 : (1 : ℚ) / 5 ≤ b - a
    · refine ⟨a, ha0, by linarith, fun ν => ?_⟩
      have hm := hmem_f ν
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inr (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inr (by linarith)
    by_cases hg2 : (1 : ℚ) / 5 ≤ d - b
    · refine ⟨b, by linarith, by linarith, fun ν => ?_⟩
      have hm := hmem_f ν
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl hab
      · exact Or.inl le_rfl
      · exact Or.inr (by linarith)
      · exact Or.inr (by linarith)
    by_cases hg3 : (1 : ℚ) / 5 ≤ e - d
    · refine ⟨d, by linarith, by linarith, fun ν => ?_⟩
      have hm := hmem_f ν
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl (le_trans hab hbd)
      · exact Or.inl hbd
      · exact Or.inl le_rfl
      · exact Or.inr (by linarith)
    · have hg4 : (1 : ℚ) / 5 ≤ 1 - e := by linarith
      refine ⟨e, by linarith, by linarith, fun ν => Or.inl ?_⟩
      have hm := hmem_f ν
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> linarith
  · simp at hlen

/-- **100% 4D Link Coverage**: Every link `e ∈ Link4D L` belongs to at least one overlapping block
`overlapBlockLinks L k i` (in fact within normalized range distance `≤ 4/5 ≤ 9/10`). -/
theorem exists_mem_overlapBlockLinks {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (e : Link4D L) :
    ∃ i : BlockGrid4D k, e ∈ overlapBlockLinks L k i := by
  let u : Fin 4 → ℚ := fun ν => ((k ν : ℚ) * ((e.1 ν).val : ℚ)) / (L ν : ℚ)
  let q : Fin 4 → ℕ := fun ν => (k ν * (e.1 ν).val) / L ν
  let f : Fin 4 → ℚ := fun ν => u ν - (q ν : ℚ)
  have hL_pos : ∀ ν : Fin 4, (0 : ℚ) < (L ν : ℚ) :=
    fun ν => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (L ν)))
  have hq_lt : ∀ ν : Fin 4, q ν < k ν := by
    intro ν
    dsimp only [q]
    refine (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne (L ν)))).mpr ?_
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (e.1 ν))
      (Nat.pos_of_ne_zero (NeZero.ne (k ν)))
  have hf0 : ∀ ν : Fin 4, 0 ≤ f ν := by
    intro ν
    dsimp only [f, u, q]
    rw [sub_nonneg, le_div_iff₀ (hL_pos ν)]
    exact_mod_cast Nat.div_mul_le_self (k ν * (e.1 ν).val) (L ν)
  have hf1 : ∀ ν : Fin 4, f ν < 1 := by
    intro ν
    dsimp only [f, u, q]
    rw [sub_lt_iff_lt_add', div_lt_iff₀ (hL_pos ν)]
    have hlt : k ν * (e.1 ν).val < ((k ν * (e.1 ν).val) / L ν + 1) * L ν := by
      have hmod := Nat.div_add_mod (k ν * (e.1 ν).val) (L ν)
      have hrem := Nat.mod_lt (k ν * (e.1 ν).val) (Nat.pos_of_ne_zero (NeZero.ne (L ν)))
      nlinarith
    exact_mod_cast hlt
  rcases exists_circle_cut_four_fifths f hf0 hf1 with ⟨c, hc0, hc45, hcut⟩
  classical
  let step : Fin 4 → ℕ := fun ν => if f ν ≤ c then q ν else q ν + 1
  let i : BlockGrid4D k := fun ν => ((step ν : ℕ) : ZMod (k ν))
  let m : Fin 4 → ℤ := fun ν => if step ν < k ν then 0 else 1
  refine ⟨i, mem_overlapBlockLinks_iff.mpr ⟨m, ?_⟩⟩
  have hrel : ∀ ν : Fin 4,
      blockRelCoord L k e.1 i m ν = if f ν ≤ c then f ν else f ν - 1 := by
    intro ν
    have hstep_le : step ν ≤ k ν := by
      dsimp only [step]
      have := hq_lt ν
      split_ifs <;> omega
    have hval_eq : ((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ) = (step ν : ℚ) := by
      dsimp only [i, m]
      by_cases hlt : step ν < k ν
      · simp [hlt, ZMod.val_natCast_of_lt hlt]
      · have heq : step ν = k ν := by omega
        simp [heq]
    unfold blockRelCoord
    rw [hval_eq]
    dsimp only [step, f, u]
    split_ifs <;> push_cast <;> ring
  have hbounds : ratRange4 (blockRelCoord L k e.1 i m) ≤ c - (c - (4 : ℚ) / 5) := by
    refine ratRange4_le_of_bounds _ (by linarith) hc0 (fun ν => ?_) (fun ν => ?_)
    · rw [hrel ν]
      split_ifs with hfc
      · linarith [hf0 ν]
      · exact (hcut ν).resolve_left hfc
    · rw [hrel ν]
      split_ifs with hfc
      · exact hfc
      · linarith [hf1 ν]
  linarith

/-- **Zero Shared Plaquettes Beyond Nearest Neighbors (`gridRangeDist (i - j) ≥ 2`)**:
Whenever `20 * k ν ≤ L ν` for all `ν : Fin 4`, any two overlapping blocks `B_i, B_j` with
`2 ≤ gridRangeDist (i - j)` are strictly plaquette-disjoint (`ArePlaquetteDisjoint B_i B_j`). -/
theorem arePlaquetteDisjoint_overlapBlockLinks_of_two_le
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    {i j : BlockGrid4D k} (hdist : 2 ≤ gridRangeDist (i - j)) :
    ArePlaquetteDisjoint (overlapBlockLinks L k i) (overlapBlockLinks L k j) := by
  rintro p ⟨⟨e₁, hep₁, he₁⟩, ⟨e₂, hep₂, he₂⟩⟩
  rcases mem_overlapBlockLinks_iff.mp he₁ with ⟨m₁, hm₁⟩
  rcases mem_overlapBlockLinks_iff.mp he₂ with ⟨m₂, hm₂⟩
  have hsite_step : ∀ e ∈ plaquetteLinks p, ∃ (w δ : Fin 4 → ℤ),
      (∀ ν : Fin 4, 0 ≤ δ ν ∧ δ ν ≤ 1) ∧
      (∀ ν : Fin 4, ((e.1 ν).val : ℤ) + w ν * (L ν : ℤ) = ((p.1.1 ν).val : ℤ) + δ ν) := by
    intro e hep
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
    simp only [plaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at hep
    rcases hep with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp⟩
    · exact hshift_rel p.1.2.1
    · exact hshift_rel p.1.2.2
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp⟩
  rcases hsite_step e₁ hep₁ with ⟨w₁, δ₁, hδ₁, hw₁⟩
  rcases hsite_step e₂ hep₂ with ⟨w₂, δ₂, hδ₂, hw₂⟩
  let M : Fin 4 → ℤ := fun ν =>
    (((i ν).val : ℤ) + (m₁ ν + w₁ ν) * (k ν : ℤ)) -
      (((j ν).val : ℤ) + (m₂ ν + w₂ ν) * (k ν : ℤ))
  have hM_lift : ∀ ν : Fin 4, (M ν : ZMod (k ν)) = (i - j) ν := by
    intro ν
    dsimp only [M, Pi.sub_apply]
    push_cast
    simp
  have hL_pos : ∀ ν : Fin 4, (0 : ℚ) < (L ν : ℚ) :=
    fun ν => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (L ν)))
  let err : Fin 4 → ℚ := fun ν => (((δ₁ ν - δ₂ ν : ℤ) : ℚ) * (k ν : ℚ)) / (L ν : ℚ)
  have hM_eq : (fun ν : Fin 4 => (M ν : ℚ)) =
      blockRelCoord L k e₂.1 j m₂ + (-blockRelCoord L k e₁.1 i m₁) + err := by
    funext ν
    have h1q : ((e₁.1 ν).val : ℚ) = ((p.1.1 ν).val : ℚ) + (δ₁ ν : ℚ) - (w₁ ν : ℚ) * (L ν : ℚ) := by
      have h : ((e₁.1 ν).val : ℚ) + (w₁ ν : ℚ) * (L ν : ℚ) = ((p.1.1 ν).val : ℚ) + (δ₁ ν : ℚ) := by
        exact_mod_cast hw₁ ν
      linarith
    have h2q : ((e₂.1 ν).val : ℚ) = ((p.1.1 ν).val : ℚ) + (δ₂ ν : ℚ) - (w₂ ν : ℚ) * (L ν : ℚ) := by
      have h : ((e₂.1 ν).val : ℚ) + (w₂ ν : ℚ) * (L ν : ℚ) = ((p.1.1 ν).val : ℚ) + (δ₂ ν : ℚ) := by
        exact_mod_cast hw₂ ν
      linarith
    have hLne : (L ν : ℚ) ≠ 0 := ne_of_gt (hL_pos ν)
    dsimp only [M, blockRelCoord, err, Pi.add_apply, Pi.neg_apply]
    rw [h1q, h2q]
    push_cast
    field_simp [hLne]
    ring
  have herr_range : ratRange4 err ≤ (1 : ℚ) / 10 := by
    have hbound : ratRange4 err ≤ (1 : ℚ) / 20 - (-(1 : ℚ) / 20) := by
      refine ratRange4_le_of_bounds err (by norm_num) (by norm_num) (fun ν => ?_) (fun ν => ?_)
      · dsimp only [err]
        rw [le_div_iff₀ (hL_pos ν)]
        have hsc : 20 * (k ν : ℚ) ≤ (L ν : ℚ) := by exact_mod_cast hscale ν
        have hd : (-1 : ℚ) ≤ ((δ₁ ν - δ₂ ν : ℤ) : ℚ) := by
          have := hδ₁ ν; have := hδ₂ ν
          exact_mod_cast (by omega : (-1 : ℤ) ≤ δ₁ ν - δ₂ ν)
        have hk_nn : (0 : ℚ) ≤ (k ν : ℚ) := Nat.cast_nonneg _
        nlinarith
      · dsimp only [err]
        rw [div_le_iff₀ (hL_pos ν)]
        have hsc : 20 * (k ν : ℚ) ≤ (L ν : ℚ) := by exact_mod_cast hscale ν
        have hd : ((δ₁ ν - δ₂ ν : ℤ) : ℚ) ≤ 1 := by
          have := hδ₁ ν; have := hδ₂ ν
          exact_mod_cast (by omega : δ₁ ν - δ₂ ν ≤ 1)
        have hk_nn : (0 : ℚ) ≤ (k ν : ℚ) := Nat.cast_nonneg _
        nlinarith
    linarith
  have hM_range : (liftRange M : ℚ) ≤ (19 : ℚ) / 10 := by
    rw [← ratRange4_intCast M, hM_eq]
    have hsub1 := ratRange4_add_le
      (blockRelCoord L k e₂.1 j m₂ + (-blockRelCoord L k e₁.1 i m₁)) err
    have hsub2 := ratRange4_add_le
      (blockRelCoord L k e₂.1 j m₂) (-blockRelCoord L k e₁.1 i m₁)
    rw [ratRange4_neg] at hsub2
    linarith
  have hM_le1 : liftRange M ≤ 1 := by
    by_contra hgt
    have h2 : (2 : ℚ) ≤ (liftRange M : ℚ) := by exact_mod_cast (by omega : 2 ≤ liftRange M)
    linarith
  have hgrid_le1 : gridRangeDist (i - j) ≤ 1 :=
    le_trans (gridRangeDist_le_of_lift (i - j) M hM_lift) hM_le1
  omega

/-- **Two-Collar Separation**: When `L 0 = 2 * M`, `k₁ + ℓ = k₂ ≤ M`, and `9 * L 0 < 5 * k 0 * ℓ`
(for example `L 0 ≤ b * k 0` and `2 * b ≤ ℓ`), no overlapping block `B_i` can intersect both folded
spatial boundary collars `IsFoldedBoundarySpatialLink M k₁` and `IsFoldedBoundarySpatialLink M k₂`. -/
theorem not_both_foldedBoundarySpatialCollars_of_mem_overlapBlockLinks
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {M k₁ k₂ ℓ : ℕ} (heven : L 0 = 2 * M) (hk₂_eq : k₁ + ℓ = k₂) (hk₂_le : k₂ ≤ M)
    (hsep : 9 * L 0 < 5 * k 0 * ℓ)
    (i : BlockGrid4D k) {e₁ e₂ : Link4D L}
    (he₁_blk : e₁ ∈ overlapBlockLinks L k i) (he₂_blk : e₂ ∈ overlapBlockLinks L k i)
    (hc₁ : IsFoldedBoundarySpatialLink M k₁ e₁)
    (hc₂ : IsFoldedBoundarySpatialLink M k₂ e₂) :
    False := by
  rcases mem_overlapBlockLinks_iff.mp he₁_blk with ⟨m₁, hm₁⟩
  rcases mem_overlapBlockLinks_iff.mp he₂_blk with ⟨m₂, hm₂⟩
  have habs₁ : |blockRelCoord L k e₁.1 i m₁ 0| ≤ (9 : ℚ) / 10 :=
    le_trans (abs_le_ratRange4 _ 0) hm₁
  have habs₂ : |blockRelCoord L k e₂.1 i m₂ 0| ≤ (9 : ℚ) / 10 :=
    le_trans (abs_le_ratRange4 _ 0) hm₂
  have hL0_pos : (0 : ℚ) < (L 0 : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (L 0)))
  have hdiff_rat :
      ((k 0 : ℚ) * |(((e₂.1 0).val : ℤ) - ((e₁.1 0).val : ℤ) +
          (m₁ 0 - m₂ 0) * (L 0 : ℤ) : ℚ)|) / (L 0 : ℚ) ≤ (9 : ℚ) / 5 := by
    have htri := abs_sub (blockRelCoord L k e₂.1 i m₂ 0) (blockRelCoord L k e₁.1 i m₁ 0)
    have hrew : blockRelCoord L k e₂.1 i m₂ 0 - blockRelCoord L k e₁.1 i m₁ 0 =
        ((k 0 : ℚ) * (((e₂.1 0).val : ℚ) - ((e₁.1 0).val : ℚ) +
          ((m₁ 0 : ℚ) - (m₂ 0 : ℚ)) * (L 0 : ℚ))) / (L 0 : ℚ) := by
      unfold blockRelCoord
      field_simp [ne_of_gt hL0_pos]
      ring
    have habs_rew : |blockRelCoord L k e₂.1 i m₂ 0 - blockRelCoord L k e₁.1 i m₁ 0| =
        ((k 0 : ℚ) * |(((e₂.1 0).val : ℤ) - ((e₁.1 0).val : ℤ) +
          (m₁ 0 - m₂ 0) * (L 0 : ℤ) : ℚ)|) / (L 0 : ℚ) := by
      rw [hrew, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k 0)),
        abs_of_pos hL0_pos]
      push_cast; rfl
    linarith [abs_le.mp habs₁, abs_le.mp habs₂,
      abs_sub_le (blockRelCoord L k e₂.1 i m₂ 0) 0 (blockRelCoord L k e₁.1 i m₁ 0)]
  set n : ℤ := m₁ 0 - m₂ 0
  set t₁ : ℕ := (e₁.1 0).val
  set t₂ : ℕ := (e₂.1 0).val
  have hv₁ : t₁ < 2 * M := by rw [← heven]; exact ZMod.val_lt _
  have hv₂ : t₂ < 2 * M := by rw [← heven]; exact ZMod.val_lt _
  have hL0_2M : (L 0 : ℤ) = 2 * (M : ℤ) := by exact_mod_cast heven
  have hcirc_ge : (ℓ : ℤ) ≤ |(t₂ : ℤ) - (t₁ : ℤ) + n * (L 0 : ℤ)| := by
    rw [hL0_2M]
    rcases hc₁.2 with ht₁ | ht₁ <;> rcases hc₂.2 with ht₂ | ht₂
    all_goals
      change _ at ht₁ ht₂
      rw [le_abs]
      by_cases hn0 : n = 0
      · rw [hn0]; omega
      · by_cases hn_neg1 : n = -1
        · rw [hn_neg1]; omega
        · by_cases hn1 : n = 1
          · rw [hn1]; omega
          · by_cases hn_gt1 : 2 ≤ n
            · left
              have hmul : 2 * (2 * (M : ℤ)) ≤ n * (2 * (M : ℤ)) :=
                mul_le_mul_of_nonneg_right hn_gt1 (by omega)
              omega
            · right
              have hn_le : n ≤ -2 := by omega
              have hmul : n * (2 * (M : ℤ)) ≤ (-2) * (2 * (M : ℤ)) :=
                mul_le_mul_of_nonneg_right hn_le (by omega)
              omega
  have hcirc_rat : (ℓ : ℚ) ≤
      |(((e₂.1 0).val : ℤ) - ((e₁.1 0).val : ℤ) + (m₁ 0 - m₂ 0) * (L 0 : ℤ) : ℚ)| := by
    have hq : (ℓ : ℚ) ≤ |((t₂ : ℤ) - (t₁ : ℤ) + n * (L 0 : ℤ) : ℚ)| := by
      exact_mod_cast hcirc_ge
    dsimp only [t₁, t₂, n] at hq
    push_cast at hq
    exact hq
  have hmul_le : (5 : ℚ) * (k 0 : ℚ) * (ℓ : ℚ) ≤ (9 : ℚ) * (L 0 : ℚ) := by
    have h1 : ((k 0 : ℚ) * (ℓ : ℚ)) / (L 0 : ℚ) ≤ (9 : ℚ) / 5 :=
      le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcirc_rat (Nat.cast_nonneg (k 0))) (le_of_lt hL0_pos))
        hdiff_rat
    have h2 := (div_le_iff₀ hL0_pos).mp h1
    linarith
  have hsep_rat : (9 : ℚ) * (L 0 : ℚ) < (5 : ℚ) * (k 0 : ℚ) * (ℓ : ℚ) := by
    exact_mod_cast hsep
  linarith

/-! ### Shift-Quotient `Fin 5` Fiber Bijection, Ball Cardinalities `(R + 1)^5 - R^5`, and `30` Nearest Neighbors -/

/-- The finite integer box `[-R, R]⁴ ⊂ ℤ⁴` containing all integer displacements with `liftRange m ≤ R`. -/
def intBox4 (R : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ)

theorem mem_intBox4_of_liftRange_le {R : ℕ} {m : Fin 4 → ℤ} (hr : liftRange m ≤ R) :
    m ∈ intBox4 R := by
  rw [intBox4, Fintype.mem_piFinset]
  intro μ
  rw [Finset.mem_Icc]
  have habs := abs_le_liftRange m μ
  rw [abs_le] at habs
  have hR : (liftRange m : ℤ) ≤ (R : ℤ) := by exact_mod_cast hr
  omega

/-- Fiber cardinality identity: for every `m : Fin 4 → ℤ` and `a : ℕ`, the interval of shifts
`u ∈ [liftMax m - a, liftMin m]` has exact cardinality `a + 1 - liftRange m` in `ℕ` (clamped at `0`),
and equals `{ u : ℤ | ∀ α : Fin 5, 0 ≤ extCoord5 m α - u ∧ extCoord5 m α - u ≤ a }`. -/
theorem card_Icc_liftMax_sub_liftMin (m : Fin 4 → ℤ) (a : ℕ) :
    (Finset.Icc (liftMax m - (a : ℤ)) (liftMin m)).card = (a + 1) - liftRange m := by
  rw [Int.card_Icc]
  have hrc := liftRange_coe m
  omega

theorem mem_Icc_liftMax_sub_liftMin_iff (m : Fin 4 → ℤ) (a : ℕ) (u : ℤ) :
    u ∈ Finset.Icc (liftMax m - (a : ℤ)) (liftMin m) ↔
      ∀ α : Fin 5, 0 ≤ extCoord5 m α - u ∧ extCoord5 m α - u ≤ (a : ℤ) := by
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨hlo, hhi⟩ α
    have h1 := liftMin_le_extCoord5 m α
    have h2 := extCoord5_le_liftMax m α
    omega
  · intro h
    rcases exists_extCoord5_eq_liftMax m with ⟨α_max, hmax⟩
    rcases exists_extCoord5_eq_liftMin m with ⟨α_min, hmin⟩
    have hM := (h α_max).2
    have hm := (h α_min).1
    rw [hmax] at hM
    rw [hmin] at hm
    omega

/-- Exact shift-quotient sum over `ℤ⁴`:
`∑_{m ∈ intBox4 a} ((a + 1) - liftRange m) = (a + 1)^5`. -/
theorem sum_sub_liftRange_eq_pow_five (a : ℕ) :
    (∑ m ∈ intBox4 a, ((a + 1) - liftRange m)) = (a + 1) ^ 5 := by
  let Box5 : Finset (Fin 5 → ℤ) :=
    Fintype.piFinset fun _ : Fin 5 => Finset.Icc (0 : ℤ) (a : ℤ)
  have hcard5 : Box5.card = (a + 1) ^ 5 := by
    simp [Box5, Fintype.card_piFinset, Int.card_Icc]
  rw [← hcard5]
  simp_rw [← card_Icc_liftMax_sub_liftMin _ a]
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun (p : Σ m : Fin 4 → ℤ, ℤ) _ => fun α : Fin 5 => extCoord5 p.1 α - p.2)
    (fun p hp => ?_)
    (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun n hn => ?_)
  · rcases Finset.mem_sigma.mp hp with ⟨_, hu⟩
    rw [Fintype.mem_piFinset]
    intro α
    rw [Finset.mem_Icc]
    exact (mem_Icc_liftMax_sub_liftMin_iff p.1 a p.2).mp hu α
  · have h0 : extCoord5 p₁.1 0 - p₁.2 = extCoord5 p₂.1 0 - p₂.2 := congrFun heq 0
    simp only [extCoord5_zero, zero_sub, neg_inj] at h0
    have hm : p₁.1 = p₂.1 := by
      funext μ
      have hμ := congrFun heq μ.succ
      simp only [extCoord5_succ, h0] at hμ
      linarith
    exact Sigma.ext hm (heq_of_eq h0)
  · rw [Fintype.mem_piFinset] at hn
    let u : ℤ := -n 0
    let m : Fin 4 → ℤ := fun μ => n μ.succ - n 0
    have hcoord : ∀ α : Fin 5, extCoord5 m α - u = n α := by
      intro α
      fin_cases α <;> dsimp [extCoord5, m, u] <;> ring
    have hu_mem : u ∈ Finset.Icc (liftMax m - (a : ℤ)) (liftMin m) := by
      rw [mem_Icc_liftMax_sub_liftMin_iff]
      intro α
      rw [hcoord α]
      exact Finset.mem_Icc.mp (hn α)
    have hr_le : liftRange m ≤ a := by
      have hpos : 0 < ((Finset.Icc (liftMax m - (a : ℤ)) (liftMin m)).card) :=
        Finset.card_pos.mpr ⟨u, hu_mem⟩
      rw [card_Icc_liftMax_sub_liftMin] at hpos
      omega
    refine ⟨⟨m, u⟩, Finset.mem_sigma.mpr ⟨mem_intBox4_of_liftRange_le hr_le, hu_mem⟩, ?_⟩
    funext α; exact hcoord α

/-- Exact cardinality `(R + 1)^5 - R^5` of the `ℤ⁴` range ball `{ m ∈ ℤ⁴ | liftRange m ≤ R }`. -/
theorem card_liftRange_le (R : ℕ) :
    ((intBox4 R).filter (fun m => liftRange m ≤ R)).card = (R + 1) ^ 5 - R ^ 5 := by
  induction R with
  | zero =>
      have h0 : (intBox4 0).filter (fun m => liftRange m ≤ 0) = {fun _ => 0} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hr⟩
          exact (liftRange_eq_zero_iff m).mp (Nat.eq_zero_of_le_zero hr)
        · rintro rfl
          exact ⟨mem_intBox4_of_liftRange_le (by simp [liftRange_zero]), by simp [liftRange_zero]⟩
      rw [h0, Finset.card_singleton]
      norm_num
  | succ R _ =>
      have hsum_succ := sum_sub_liftRange_eq_pow_five (R + 1)
      have hsum_R := sum_sub_liftRange_eq_pow_five R
      have hsub_box : intBox4 R ⊆ intBox4 (R + 1) := by
        intro m hm
        rw [intBox4, Fintype.mem_piFinset] at hm ⊢
        intro μ
        rcases Finset.mem_Icc.mp (hm μ) with ⟨h1, h2⟩
        rw [Finset.mem_Icc]
        push_cast; omega
      have hsum_R_ext :
          (∑ m ∈ intBox4 (R + 1), ((R + 1) - liftRange m)) = (R + 1) ^ 5 := by
        rw [← hsum_R]
        refine (Finset.sum_subset hsub_box fun m _ hm => ?_).symm
        by_contra hne
        have hr : liftRange m ≤ R := by omega
        exact hm (mem_intBox4_of_liftRange_le hr)
      have hdiff :
          (∑ m ∈ intBox4 (R + 1), ((R + 2) - liftRange m)) -
            (∑ m ∈ intBox4 (R + 1), ((R + 1) - liftRange m)) =
          ((intBox4 (R + 1)).filter (fun m => liftRange m ≤ R + 1)).card := by
        have hle_term : ∀ m ∈ intBox4 (R + 1),
            (R + 1) - liftRange m ≤ (R + 2) - liftRange m := fun _ _ => by omega
        have hadd :
            (∑ m ∈ intBox4 (R + 1), ((R + 1) - liftRange m)) +
              ((intBox4 (R + 1)).filter (fun m => liftRange m ≤ R + 1)).card =
            ∑ m ∈ intBox4 (R + 1), ((R + 2) - liftRange m) := by
          rw [Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hr : liftRange m ≤ R + 1
          · simp [hr]; omega
          · simp [hr]; omega
        omega
      rw [← hdiff, hsum_succ, hsum_R_ext]

/-- Bijection between `{ m ∈ intBox4 R | liftRange m ≤ R }` and `{ d : BlockGrid4D k | gridRangeDist d ≤ R }`
whenever `2 * R < k μ` for all `μ : Fin 4`. -/
theorem card_gridRangeDist_le {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (R : ℕ) (hshort : ∀ μ : Fin 4, 2 * R < k μ) :
    (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ R)).card =
      (R + 1) ^ 5 - R ^ 5 := by
  classical
  rw [← card_liftRange_le R]
  refine (Finset.card_bij
    (fun (m : Fin 4 → ℤ) _ => (fun μ : Fin 4 => (m μ : ZMod (k μ))))
    (fun m hm => ?_)
    (fun m₁ hm₁ m₂ hm₂ heq => ?_)
    (fun d hd => ?_)).symm
  · have hr : liftRange m ≤ R := (Finset.mem_filter.mp hm).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [gridRangeDist_eq_liftRange_of_short m (fun μ => by have := hshort μ; omega)]
    exact hr
  · have hr₁ : liftRange m₁ ≤ R := (Finset.mem_filter.mp hm₁).2
    have hr₂ : liftRange m₂ ≤ R := (Finset.mem_filter.mp hm₂).2
    let d : BlockGrid4D k := fun μ => (m₁ μ : ZMod (k μ))
    have he₁ := eq_centeredGridLift_of_two_mul_liftRange_lt d m₁ (fun _ => rfl)
      (fun μ => by have := hshort μ; omega)
    have he₂ := eq_centeredGridLift_of_two_mul_liftRange_lt d m₂
      (fun μ => (congrFun heq μ).symm)
      (fun μ => by have := hshort μ; omega)
    exact he₁.trans he₂.symm
  · have hdr : gridRangeDist d ≤ R := (Finset.mem_filter.mp hd).2
    rcases exists_lift_gridRangeDist d with ⟨m, hm, hr⟩
    have hmr : liftRange m ≤ R := by omega
    exact ⟨m, Finset.mem_filter.mpr ⟨mem_intBox4_of_liftRange_le hmr, hmr⟩, funext hm⟩

/-- **Exact `30`-Neighbor Theorem**: When `2 < k μ` for all `μ : Fin 4`, there are **30** nearest
neighbors `{ d ∈ BlockGrid4D k | gridRangeDist d = 1 }` (`2^5 - 1^5 - 1 = 30`). -/
theorem card_gridRangeDist_eq_one {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 2 < k μ) :
    (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d = 1)).card = 30 := by
  classical
  have h1 := card_gridRangeDist_le (k := k) 1 (fun μ => by have := hk μ; omega)
  have h0 := card_gridRangeDist_le (k := k) 0 (fun μ => by have := hk μ; omega)
  let s0 := Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 0)
  let s1 := Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d = 1)
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_filter]
    intro d _ hd0 hd1; omega
  have hunion : s0 ∪ s1 = Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 1) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s0, s1]
    omega
  have hcard_u : (s0 ∪ s1).card = s0.card + s1.card := Finset.card_union_of_disjoint hdisj
  rw [hunion, h1] at hcard_u
  dsimp only [s0, s1] at hcard_u
  rw [h0] at hcard_u
  omega


/-! ## Section 3: Exact Radius-6 `996`-Tuple `ℤ_5` Positive-Square Operator Identity and Auxiliary Global Gap -/

/-- Circulant `ℤ_5` character kernel `σ_5 = (1, -4/5, 3/10, 3/10, -4/5)` on `ZMod 5`. -/
noncomputable def z5Kernel (c : ZMod 5) : ℝ :=
  match c.val with
  | 0 => 1
  | 1 => -(4 : ℝ) / 5
  | 2 => (3 : ℝ) / 10
  | 3 => (3 : ℝ) / 10
  | _ => -(4 : ℝ) / 5

/-- Exact rational 4-square `LDLᵀ` decomposition of the `ℤ_5` quadratic form
`∑_{r, s ∈ ZMod 5} σ_5(s - r) x_r x_s`. -/
theorem z5Kernel_quadForm_eq_four_squares (x : ZMod 5 → ℝ) :
    (∑ r : ZMod 5, ∑ s : ZMod 5, z5Kernel (s - r) * (x r * x s)) =
      (x 0 - (4 : ℝ) / 5 * x 1 + (3 : ℝ) / 10 * x 2 + (3 : ℝ) / 10 * x 3 - (4 : ℝ) / 5 * x 4) ^ 2 +
      ((9 : ℝ) / 25) * (x 1 - (14 : ℝ) / 9 * x 2 + (3 : ℝ) / 2 * x 3 - (17 : ℝ) / 18 * x 4) ^ 2 +
      ((7 : ℝ) / 180) * (x 2 - (9 : ℝ) / 7 * x 3 + (2 : ℝ) / 7 * x 4) ^ 2 +
      ((1 : ℝ) / 28) * (x 3 - x 4) ^ 2 := by
  have h5 : ∀ f : ZMod 5 → ℝ,
      (∑ c : ZMod 5, f c) = f 0 + f 1 + f 2 + f 3 + f 4 := by
    intro f
    have heq : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rw [heq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
    ring
  rw [h5]
  simp only [h5]
  have hz0 : z5Kernel 0 = 1 := rfl
  have hz1 : z5Kernel 1 = -(4 : ℝ) / 5 := rfl
  have hz2 : z5Kernel 2 = (3 : ℝ) / 10 := rfl
  have hz3 : z5Kernel 3 = (3 : ℝ) / 10 := rfl
  have hz4 : z5Kernel 4 = -(4 : ℝ) / 5 := rfl
  have hs00 : (0 - 0 : ZMod 5) = 0 := by decide
  have hs10 : (1 - 0 : ZMod 5) = 1 := by decide
  have hs20 : (2 - 0 : ZMod 5) = 2 := by decide
  have hs30 : (3 - 0 : ZMod 5) = 3 := by decide
  have hs40 : (4 - 0 : ZMod 5) = 4 := by decide
  have hs01 : (0 - 1 : ZMod 5) = 4 := by decide
  have hs11 : (1 - 1 : ZMod 5) = 0 := by decide
  have hs21 : (2 - 1 : ZMod 5) = 1 := by decide
  have hs31 : (3 - 1 : ZMod 5) = 2 := by decide
  have hs41 : (4 - 1 : ZMod 5) = 3 := by decide
  have hs02 : (0 - 2 : ZMod 5) = 3 := by decide
  have hs12 : (1 - 2 : ZMod 5) = 4 := by decide
  have hs22 : (2 - 2 : ZMod 5) = 0 := by decide
  have hs32 : (3 - 2 : ZMod 5) = 1 := by decide
  have hs42 : (4 - 2 : ZMod 5) = 2 := by decide
  have hs03 : (0 - 3 : ZMod 5) = 2 := by decide
  have hs13 : (1 - 3 : ZMod 5) = 3 := by decide
  have hs23 : (2 - 3 : ZMod 5) = 4 := by decide
  have hs33 : (3 - 3 : ZMod 5) = 0 := by decide
  have hs43 : (4 - 3 : ZMod 5) = 1 := by decide
  have hs04 : (0 - 4 : ZMod 5) = 1 := by decide
  have hs14 : (1 - 4 : ZMod 5) = 2 := by decide
  have hs24 : (2 - 4 : ZMod 5) = 3 := by decide
  have hs34 : (3 - 4 : ZMod 5) = 4 := by decide
  have hs44 : (4 - 4 : ZMod 5) = 0 := by decide
  rw [hs00, hs10, hs20, hs30, hs40,
      hs01, hs11, hs21, hs31, hs41,
      hs02, hs12, hs22, hs32, hs42,
      hs03, hs13, hs23, hs33, hs43,
      hs04, hs14, hs24, hs34, hs44,
      hz0, hz1, hz2, hz3, hz4]
  ring

theorem z5Kernel_quadForm_nonneg (x : ZMod 5 → ℝ) :
    0 ≤ ∑ r : ZMod 5, ∑ s : ZMod 5, z5Kernel (s - r) * (x r * x s) := by
  rw [z5Kernel_quadForm_eq_four_squares]
  positivity

theorem z5Kernel_le_one (c : ZMod 5) : z5Kernel c ≤ 1 := by
  have hlt : c.val < 5 := ZMod.val_lt c
  unfold z5Kernel
  match h : c.val with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | 3 => norm_num
  | n + 4 => norm_num

/-- Coordinate-sum homomorphism `BlockGrid4D k → ZMod 5` when `5 ∣ k μ` for all `μ : Fin 4`. -/
def gridSumMod5 {k : Fin 4 → ℕ} (hdvd : ∀ μ : Fin 4, 5 ∣ k μ) (d : BlockGrid4D k) : ZMod 5 :=
  ∑ μ : Fin 4, ZMod.castHom (hdvd μ) (ZMod 5) (d μ)

theorem gridSumMod5_add {k : Fin 4 → ℕ} (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (d₁ d₂ : BlockGrid4D k) :
    gridSumMod5 hdvd (d₁ + d₂) = gridSumMod5 hdvd d₁ + gridSumMod5 hdvd d₂ := by
  unfold gridSumMod5
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => map_add _ _ _

theorem gridSumMod5_sub {k : Fin 4 → ℕ} (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (d₁ d₂ : BlockGrid4D k) :
    gridSumMod5 hdvd (d₁ - d₂) = gridSumMod5 hdvd d₁ - gridSumMod5 hdvd d₂ := by
  unfold gridSumMod5
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => map_sub _ _ _

theorem gridSumMod5_of_lift {k : Fin 4 → ℕ} (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (d : BlockGrid4D k) (m : Fin 4 → ℤ) (hm : ∀ μ : Fin 4, (m μ : ZMod (k μ)) = d μ) :
    gridSumMod5 hdvd d = ∑ μ : Fin 4, (m μ : ZMod 5) := by
  unfold gridSumMod5
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← hm μ, map_intCast]

theorem gridSumMod5_quadForm_nonneg {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hdvd : ∀ μ : Fin 4, 5 ∣ k μ) (u : BlockGrid4D k → ℝ) :
    0 ≤ ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
      z5Kernel (gridSumMod5 hdvd d) * (u i * u (i + d)) := by
  classical
  let V : ZMod 5 → ℝ := fun c =>
    ∑ i ∈ Finset.univ.filter (fun i : BlockGrid4D k => gridSumMod5 hdvd i = c), u i
  have hrew :
      (∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
        z5Kernel (gridSumMod5 hdvd d) * (u i * u (i + d))) =
      (∑ r : ZMod 5, ∑ s : ZMod 5, z5Kernel (s - r) * (V r * V s)) := by
    have h1 : ∀ i : BlockGrid4D k,
        (∑ d : BlockGrid4D k, z5Kernel (gridSumMod5 hdvd d) * (u i * u (i + d))) =
        (∑ j : BlockGrid4D k, z5Kernel (gridSumMod5 hdvd j - gridSumMod5 hdvd i) * (u i * u j)) := by
      intro i
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun d => ?_
      change z5Kernel (gridSumMod5 hdvd d) * (u i * u (i + d)) =
        z5Kernel (gridSumMod5 hdvd (i + d) - gridSumMod5 hdvd i) * (u i * u (i + d))
      have hsub : (i + d) - i = d := add_sub_cancel_left i d
      rw [← gridSumMod5_sub, hsub]
    simp_rw [h1]
    have hpart : ∀ g : BlockGrid4D k → ℝ,
        (∑ i : BlockGrid4D k, g i) =
        ∑ c : ZMod 5, ∑ i ∈ Finset.univ.filter (fun i => gridSumMod5 hdvd i = c), g i := by
      intro g
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) g).symm
    rw [hpart]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner :
        (∑ i ∈ Finset.univ.filter (fun i => gridSumMod5 hdvd i = r),
          ∑ j : BlockGrid4D k, z5Kernel (gridSumMod5 hdvd j - gridSumMod5 hdvd i) * (u i * u j)) =
        ∑ s : ZMod 5, z5Kernel (s - r) * (V r * V s) := by
      calc
        (∑ i ∈ Finset.univ.filter (fun i => gridSumMod5 hdvd i = r),
            ∑ j : BlockGrid4D k,
              z5Kernel (gridSumMod5 hdvd j - gridSumMod5 hdvd i) * (u i * u j))
            = ∑ i ∈ Finset.univ.filter (fun i => gridSumMod5 hdvd i = r),
                ∑ s : ZMod 5,
                  ∑ j ∈ Finset.univ.filter (fun j => gridSumMod5 hdvd j = s),
                    z5Kernel (s - r) * (u i * u j) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hir : gridSumMod5 hdvd i = r := (Finset.mem_filter.mp hi).2
              rw [hpart]
              refine Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun j hj => ?_
              have hjs : gridSumMod5 hdvd j = s := (Finset.mem_filter.mp hj).2
              rw [hir, hjs]
        _ = ∑ s : ZMod 5,
              ∑ i ∈ Finset.univ.filter (fun i => gridSumMod5 hdvd i = r),
                ∑ j ∈ Finset.univ.filter (fun j => gridSumMod5 hdvd j = s),
                  z5Kernel (s - r) * (u i * u j) := Finset.sum_comm
        _ = ∑ s : ZMod 5, z5Kernel (s - r) * (V r * V s) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              dsimp only [V]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
    exact hinner
  rw [hrew]
  exact z5Kernel_quadForm_nonneg V

/-! ### Exact Radius-6 Weights, 5D Shift-Quotient Intersection Polynomial, and `996`-Tuple Certificate -/

/-- Scaled integer active profile `1000 * w_r = [1000, 533, 391, 250, 139, 65]` (`r = 0..5`, else `0`). -/
def rad6WeightWInt : ℕ → ℕ
  | 0 => 1000
  | 1 => 533
  | 2 => 391
  | 3 => 250
  | 4 => 139
  | 5 => 65
  | _ => 0

/-- Scaled integer core profile `1000 * y_r = [1000, 533, 391, 250, 43]` (`r = 0..4`, else `0`). -/
def rad6WeightYInt : ℕ → ℕ
  | 0 => 1000
  | 1 => 533
  | 2 => 391
  | 3 => 250
  | 4 => 43
  | _ => 0

/-- Active radius-6 radial weight `w_r = rad6WeightWInt r / 1000`. -/
noncomputable def rad6WeightW (r : ℕ) : ℝ := (rad6WeightWInt r : ℝ) / 1000

/-- Core radius-6 radial weight `y_r = rad6WeightYInt r / 1000`. -/
noncomputable def rad6WeightY (r : ℕ) : ℝ := (rad6WeightYInt r : ℝ) / 1000

theorem rad6WeightW_nonneg (r : ℕ) : 0 ≤ rad6WeightW r := by
  unfold rad6WeightW; positivity

theorem rad6WeightY_nonneg (r : ℕ) : 0 ≤ rad6WeightY r := by
  unfold rad6WeightY; positivity

theorem rad6WeightW_eq_zero_of_ge_six {r : ℕ} (hr : 6 ≤ r) : rad6WeightW r = 0 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | r' + 6 => simp [rad6WeightW, rad6WeightWInt]

theorem rad6WeightY_eq_zero_of_ge_five {r : ℕ} (hr : 5 ≤ r) : rad6WeightY r = 0 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 => omega
  | r' + 5 => simp [rad6WeightY, rad6WeightYInt]

/-- Pointwise quadratic domination `(1 / 4) * y_r ≤ w_r²` for every `r ∈ ℕ` (used at `β = 0`). -/
theorem quarter_mul_rad6WeightY_le_sq_rad6WeightW (r : ℕ) :
    (1 / 4 : ℝ) * rad6WeightY r ≤ (rad6WeightW r) ^ 2 := by
  unfold rad6WeightY rad6WeightW
  match r with
  | 0 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 1 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 2 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 3 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 4 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 5 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | n + 6 => norm_num [rad6WeightWInt, rad6WeightYInt]

/-- Exact non-negative second-difference expansion of `1000 * w_r` in `ℕ`. -/
theorem rad6WeightWInt_decomp (r : ℕ) :
    rad6WeightWInt r =
      325 * (1 - r) + 1 * (2 - r) + 30 * (3 - r) + 37 * (4 - r) + 9 * (5 - r) + 65 * (6 - r) := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n + 6 => simp [rad6WeightWInt]

/-- Exact second-difference expansion of `1000 * y_r` in `ℤ`. -/
theorem rad6WeightYInt_decomp (r : ℕ) :
    (rad6WeightYInt r : ℤ) =
      325 * ((1 - r : ℕ) : ℤ) + 1 * ((2 - r : ℕ) : ℤ) - 66 * ((3 - r : ℕ) : ℤ) +
        164 * ((4 - r : ℕ) : ℤ) + 43 * ((5 - r : ℕ) : ℤ) := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n + 6 =>
      have h1 : 1 - (n + 6) = 0 := by omega
      have h2 : 2 - (n + 6) = 0 := by omega
      have h3 : 3 - (n + 6) = 0 := by omega
      have h4 : 4 - (n + 6) = 0 := by omega
      have h5 : 5 - (n + 6) = 0 := by omega
      simp [rad6WeightYInt, h1, h2, h3, h4, h5]

/-- Exact second-difference expansion of the shell indicator `𝟏_{r = 6}` in `ℤ`. -/
theorem shellSix_indicator_decomp (r : ℕ) :
    (if r = 6 then (1 : ℤ) else 0) =
      ((7 - r : ℕ) : ℤ) - 2 * ((6 - r : ℕ) : ℤ) + ((5 - r : ℕ) : ℤ) := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | n + 7 =>
      have h7 : 7 - (n + 7) = 0 := by omega
      have h6 : 6 - (n + 7) = 0 := by omega
      have h5 : 5 - (n + 7) = 0 := by omega
      have hne : n + 7 ≠ 6 := by omega
      simp [hne, h7, h6, h5]

/-- GMP `Nat` factor `(1 + min(a + 10 + d, s + b)) - max(10 + d, s)` for `J(a, b; d)` (`s = t + 10`). -/
def jTermNat (a b s d : Nat) : Nat :=
  (1 + Nat.min (a + 10 + d) (s + b)) - Nat.max (10 + d) s

/-- Recursive `Nat` summation over shifted offsets `s = t + 10` for `J(a, b; 0, d_1, d_2, d_3, d_4)`. -/
def jSumNatAux (a b d1 d2 d3 d4 : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, s =>
      jTermNat a b s 0 * jTermNat a b s d1 * jTermNat a b s d2 *
        jTermNat a b s d3 * jTermNat a b s d4 +
      jSumNatAux a b d1 d2 d3 d4 fuel (s + 1)

/-- Exact integer intersection count `J(a, b; 0, d_1, d_2, d_3, d_4)` in pure `Nat` arithmetic
(valid for `d_4 ≤ 10` and `b ≤ 6`, so `(d_4 + 10) - b ≥ 4` never underflows). -/
def jPolyNat (a b d1 d2 d3 d4 : Nat) : Nat :=
  let lo := (d4 + 10) - b
  let hi := a + 10
  if hi < lo then 0
  else jSumNatAux a b d1 d2 d3 d4 (hi + 1 - lo) lo

/-- Scaled integer weight autocorrelation `10^6 * W * G(d)` on sorted representative `(0, d_1, d_2, d_3, d_4)`. -/
def wgNat6 (d1 d2 d3 d4 : Nat) : Nat :=
  let row (i : Nat) : Nat :=
    325 * jPolyNat i 0 d1 d2 d3 d4 +
    1 * jPolyNat i 1 d1 d2 d3 d4 +
    30 * jPolyNat i 2 d1 d2 d3 d4 +
    37 * jPolyNat i 3 d1 d2 d3 d4 +
    9 * jPolyNat i 4 d1 d2 d3 d4 +
    65 * jPolyNat i 5 d1 d2 d3 d4
  325 * row 0 + 1 * row 1 + 30 * row 2 + 37 * row 3 + 9 * row 4 + 65 * row 5

/-- Positive and negative integer parts of `1000 * E(d)` on sorted representative `(0, d_1, d_2, d_3, d_4)`. -/
def ePosNeg6 (d1 d2 d3 d4 : Nat) : Nat × Nat :=
  let p (i : Nat) := jPolyNat i 6 d1 d2 d3 d4 + jPolyNat i 4 d1 d2 d3 d4
  let m (i : Nat) := 2 * jPolyNat i 5 d1 d2 d3 d4
  let pos := 325 * p 0 + 1 * p 1 + 66 * m 2 + 164 * p 3 + 43 * p 4
  let neg := 325 * m 0 + 1 * m 1 + 66 * p 2 + 164 * m 3 + 43 * m 4
  (pos, neg)

/-- Exact `Nat` predicate verifying for `(0, d_1, d_2, d_3, r)` (`2 ≤ r ≤ 10`) that:
1. `d_*(d) ≥ 20368213 / 599190460 > 0` (`40736426 ≤ 1198380920 * d_*(d)`), and
2. `E(d) ≤ (8682000 / 5922871) * W * d_*(d)` (`65151581 * (eP - eN) ≤ 8682 * c`). -/
def checkTupleNat6 (d1 d2 d3 d4 : Nat) : Bool :=
  let rem := (d1 + d2 + d3 + d4) % 5
  let basePos :=
    if rem == 1 || rem == 4 then 1068251768 + 4132308 * 8
    else 1068251768
  let baseNeg :=
    if rem == 0 then 4132308 * 10
    else if rem == 2 || rem == 3 then 4132308 * 3
    else 0
  let wg := wgNat6 d1 d2 d3 d4
  let cPos := basePos
  let cNeg := baseNeg + 11 * wg
  if cPos ≤ cNeg then false
  else
    let c := cPos - cNeg
    let (eP, eN) := ePosNeg6 d1 d2 d3 d4
    Nat.ble 40736426 c && Nat.ble (65151581 * eP) (8682 * c + 65151581 * eN)

/-- Exhaustive boolean check over all `996` sorted 5-tuples `(0, i, j, k, r)` with `0 ≤ i ≤ j ≤ k ≤ r`
and `2 ≤ r ≤ 10`. -/
def checkAll996Nat : Bool :=
  (List.range 9).all fun rOff =>
    let r := rOff + 2
    (List.range (r + 1)).all fun i =>
      (List.range (r + 1 - i)).all fun jOff =>
        let j := i + jOff
        (List.range (r + 1 - j)).all fun kOff =>
          let k := j + kOff
          checkTupleNat6 i j k r

theorem wgNat6_zero : wgNat6 0 0 0 0 = 108943720 := by decide
theorem wgNat6_nn1 : wgNat6 0 0 0 1 = 100119112 := by decide
theorem wgNat6_nn2 : wgNat6 0 0 1 1 = 95986804 := by decide
theorem wgNat6_nn3 : wgNat6 0 1 1 1 = 95986804 := by decide
theorem wgNat6_nn4 : wgNat6 1 1 1 1 = 100119112 := by decide

/-- **Kernel-Verified `996`-Tuple Certificate for Radius-6 Joint Patch-Shell Coercivity (`0` `native_decide`)**. -/
theorem all996_nat_verified : checkAll996Nat = true := by decide

theorem checkTupleNat6_of_bounds {d1 d2 d3 r : ℕ}
    (hr2 : 2 ≤ r) (hr10 : r ≤ 10) (h1 : d1 ≤ d2) (h2 : d2 ≤ d3) (h3 : d3 ≤ r) :
    checkTupleNat6 d1 d2 d3 r = true := by
  have hall := all996_nat_verified
  unfold checkAll996Nat at hall
  rw [List.all_eq_true] at hall
  have hmem_r : r - 2 ∈ List.range 9 := List.mem_range.mpr (by omega)
  have hr_eq : (r - 2) + 2 = r := by omega
  have hall1 := hall (r - 2) hmem_r
  dsimp only at hall1
  rw [hr_eq, List.all_eq_true] at hall1
  have hall2 := hall1 d1 (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hall2
  have hall3 := hall2 (d2 - d1) (List.mem_range.mpr (by omega))
  have hd2 : d1 + (d2 - d1) = d2 := by omega
  rw [hd2, List.all_eq_true] at hall3
  have hall4 := hall3 (d3 - d2) (List.mem_range.mpr (by omega))
  have hd3 : d2 + (d3 - d2) = d3 := by omega
  rwa [hd3] at hall4


/-! ### Two-Center `Fin 5` Shift-Quotient Intersection Theorem and Exact Grid Sums -/

private theorem jSumNatAux_eq_sum_Icc (a b d1 d2 d3 d4 lo hi : ℕ) (hle : lo ≤ hi) :
    jSumNatAux a b d1 d2 d3 d4 (hi + 1 - lo) lo =
      ∑ s ∈ Finset.Icc lo hi,
        (jTermNat a b s 0 * jTermNat a b s d1 * jTermNat a b s d2 *
          jTermNat a b s d3 * jTermNat a b s d4) := by
  obtain ⟨k, rfl⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
  rw [show lo + k + 1 - lo = k + 1 by omega]
  clear hle
  induction k generalizing lo with
  | zero =>
      simp [jSumNatAux]
  | succ k ih =>
      change jTermNat a b lo 0 * jTermNat a b lo d1 * jTermNat a b lo d2 *
          jTermNat a b lo d3 * jTermNat a b lo d4 +
        jSumNatAux a b d1 d2 d3 d4 (k + 1) (lo + 1) = _
      rw [ih (lo + 1)]
      have hsplit : Finset.Icc lo (lo + (k + 1)) =
          insert lo (Finset.Icc (lo + 1) (lo + 1 + k)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : lo ∉ Finset.Icc (lo + 1) (lo + 1 + k) := by simp
      rw [hsplit, Finset.sum_insert hnot]

/-- Sorting `(extCoord5 m_d α - liftMin m_d).toNat` (`α : Fin 5`) yields a sorted 5-tuple
`[0, d_1, d_2, d_3, liftRange m_d]` whose sum modulo `5` equals `∑ μ : Fin 4, (m_d μ : ZMod 5)`. -/
private theorem exists_sorted_rep_of_lift (m_d : Fin 4 → ℤ) :
    let y : Fin 5 → ℕ := fun α => Int.toNat (extCoord5 m_d α - liftMin m_d)
    ∃ d1 d2 d3 : ℕ,
      d1 ≤ d2 ∧ d2 ≤ d3 ∧ d3 ≤ liftRange m_d ∧
      ([y 0, y 1, y 2, y 3, y 4]).Perm [0, d1, d2, d3, liftRange m_d] ∧
      (((d1 + d2 + d3 + liftRange m_d : ℕ) : ZMod 5)) = ∑ μ : Fin 4, (m_d μ : ZMod 5) := by
  intro y
  have hy_coe : ∀ α : Fin 5, (y α : ℤ) = extCoord5 m_d α - liftMin m_d := by
    intro α
    dsimp only [y]
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (liftMin_le_extCoord5 m_d α))
  have hy_le : ∀ α : Fin 5, y α ≤ liftRange m_d := by
    intro α
    have hc : (y α : ℤ) ≤ (liftRange m_d : ℤ) := by
      rw [hy_coe α, liftRange_coe]
      linarith [extCoord5_le_liftMax m_d α]
    exact Int.ofNat_le.mp hc
  let raw : List ℕ := [y 0, y 1, y 2, y 3, y 4]
  let l : List ℕ := raw.insertionSort (· ≤ ·)
  have hperm : l.Perm raw := List.perm_insertionSort _ _
  have hlen : l.length = 5 := by rw [hperm.length_eq]; rfl
  have hsort : List.Pairwise (· ≤ ·) l := List.pairwise_insertionSort (· ≤ ·) raw
  rcases l with _ | ⟨c0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨c4, _ | _⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
    rcases hsort with ⟨⟨hc01, _, _, _⟩, ⟨hd12, _, _⟩, ⟨hd23, _⟩, ⟨hd34, _⟩⟩
    rcases exists_extCoord5_eq_liftMin m_d with ⟨α_min, hmin⟩
    rcases exists_extCoord5_eq_liftMax m_d with ⟨α_max, hmax⟩
    have h0_mem : 0 ∈ [c0, d1, d2, d3, c4] := by
      have hy0 : y α_min = 0 := by
        apply Nat.cast_injective (R := ℤ)
        rw [hy_coe α_min, hmin, sub_self, Nat.cast_zero]
      rw [← hy0]
      refine hperm.symm.subset ?_
      fin_cases α_min <;> simp [raw]
    have hc0_eq : c0 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0_mem
      rcases h0_mem with h | h | h | h | h <;> omega
    have hr_mem : liftRange m_d ∈ [c0, d1, d2, d3, c4] := by
      have hyr : y α_max = liftRange m_d := by
        apply Nat.cast_injective (R := ℤ)
        rw [hy_coe α_max, hmax, liftRange_coe]
      rw [← hyr]
      refine hperm.symm.subset ?_
      fin_cases α_max <;> simp [raw]
    have hc4_le : c4 ≤ liftRange m_d := by
      have hm : c4 ∈ raw := hperm.subset (by simp)
      simp only [raw, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact hy_le _
    have hc4_eq : c4 = liftRange m_d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
      rcases hr_mem with h | h | h | h | h <;> omega
    subst hc0_eq; subst hc4_eq
    refine ⟨d1, d2, d3, hd12, hd23, hd34, hperm.symm, ?_⟩
    have hsum_eq : raw.sum = ([0, d1, d2, d3, liftRange m_d] : List ℕ).sum :=
      hperm.symm.sum_eq
    have hsum_int : ((d1 + d2 + d3 + liftRange m_d : ℕ) : ℤ) =
        (∑ μ : Fin 4, m_d μ) - 5 * liftMin m_d := by
      have hL : (raw.sum : ℤ) =
          (y 0 : ℤ) + (y 1 : ℤ) + (y 2 : ℤ) + (y 3 : ℤ) + (y 4 : ℤ) := by
        simp [raw]; ring
      have hR : (([0, d1, d2, d3, liftRange m_d] : List ℕ).sum : ℤ) =
          ((d1 + d2 + d3 + liftRange m_d : ℕ) : ℤ) := by
        simp; ring
      rw [← hR, ← hsum_eq, hL, hy_coe 0, hy_coe 1, hy_coe 2, hy_coe 3, hy_coe 4]
      have h4 : (∑ μ : Fin 4, m_d μ) = m_d 0 + m_d 1 + m_d 2 + m_d 3 := by
        rw [Fin.sum_univ_four]
      rw [h4]
      dsimp [extCoord5]
      ring
    have hcast5 : ((((d1 + d2 + d3 + liftRange m_d : ℕ) : ℤ) : ZMod 5)) =
        ∑ μ : Fin 4, (m_d μ : ZMod 5) := by
      rw [hsum_int]
      push_cast
      have h5z : (5 : ZMod 5) = 0 := by decide
      rw [h5z, zero_mul, sub_zero]
    simpa only [Int.cast_natCast] using hcast5
  · simp at hlen

/-- Exact Two-Center `Fin 5` Shift-Quotient Intersection Formula:
for any `a ≤ 5`, `b ≤ 6`, and `m_d : Fin 4 → ℤ` with `liftRange m_d ≤ 10` and sorted shifted
coordinates `[0, d_1, d_2, d_3, liftRange m_d]`,
`∑_{m ∈ intBox4 5} ((a + 1) - liftRange m) * ((b + 1) - liftRange (m + m_d)) = jPolyNat a b d_1 d_2 d_3 (liftRange m_d)`. -/
private theorem sum_sub_liftRange_pair_eq_jPolyNat_of_box
    (box : Finset (Fin 4 → ℤ)) (hbox : ∀ m : Fin 4 → ℤ, liftRange m ≤ 5 → m ∈ box)
    {a b d1 d2 d3 : ℕ} (ha : a ≤ 5) (hb : b ≤ 6)
    (m_d : Fin 4 → ℤ) (_hr10 : liftRange m_d ≤ 10)
    (hperm : ([Int.toNat (extCoord5 m_d 0 - liftMin m_d),
               Int.toNat (extCoord5 m_d 1 - liftMin m_d),
               Int.toNat (extCoord5 m_d 2 - liftMin m_d),
               Int.toNat (extCoord5 m_d 3 - liftMin m_d),
               Int.toNat (extCoord5 m_d 4 - liftMin m_d)]).Perm
              [0, d1, d2, d3, liftRange m_d]) :
    (∑ m ∈ box, ((a + 1) - liftRange m) * ((b + 1) - liftRange (m + m_d))) =
      jPolyNat a b d1 d2 d3 (liftRange m_d) := by
  classical
  let y : Fin 5 → ℕ := fun α => Int.toNat (extCoord5 m_d α - liftMin m_d)
  have hy_coe : ∀ α : Fin 5, (y α : ℤ) = extCoord5 m_d α - liftMin m_d := fun α =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (liftMin_le_extCoord5 m_d α))
  let lo : ℕ := (liftRange m_d + 10) - b
  let hi : ℕ := a + 10
  let LHS : Finset (Σ _ : Fin 4 → ℤ, ℤ × ℤ) :=
    box.sigma fun m =>
      (Finset.Icc (liftMax m - (a : ℤ)) (liftMin m)) ×ˢ
        (Finset.Icc (liftMax (m + m_d) - (b : ℤ)) (liftMin (m + m_d)))
  let fiber5 (s : ℕ) : Finset (Fin 5 → ℕ) :=
    Fintype.piFinset fun α : Fin 5 =>
      Finset.Icc (Nat.max (10 + y α) s) (Nat.min (a + 10 + y α) (s + b))
  let RHS : Finset (Σ _ : ℕ, Fin 5 → ℕ) :=
    (Finset.Icc lo hi).sigma fiber5
  have hLHS_card : LHS.card =
      ∑ m ∈ box, ((a + 1) - liftRange m) * ((b + 1) - liftRange (m + m_d)) := by
    dsimp only [LHS]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.card_product, card_Icc_liftMax_sub_liftMin m a,
      card_Icc_liftMax_sub_liftMin (m + m_d) b]
  have hRHS_card : RHS.card = jPolyNat a b d1 d2 d3 (liftRange m_d) := by
    dsimp only [RHS]
    rw [Finset.card_sigma]
    have hfib : ∀ s : ℕ, (fiber5 s).card =
        jTermNat a b s 0 * jTermNat a b s d1 * jTermNat a b s d2 *
          jTermNat a b s d3 * jTermNat a b s (liftRange m_d) := by
      intro s
      dsimp only [fiber5]
      rw [Fintype.card_piFinset]
      have hterm : ∀ α : Fin 5,
          (Finset.Icc (Nat.max (10 + y α) s) (Nat.min (a + 10 + y α) (s + b))).card =
            jTermNat a b s (y α) := by
        intro α
        rw [Nat.card_Icc]
        unfold jTermNat
        omega
      simp_rw [hterm]
      have hprod5 : (∏ α : Fin 5, jTermNat a b s (y α)) =
          (([y 0, y 1, y 2, y 3, y 4]).map (jTermNat a b s)).prod := by
        rw [Fin.prod_univ_five]
        simp; ring
      rw [hprod5, (hperm.map (jTermNat a b s)).prod_eq]
      simp; ring
    simp_rw [hfib]
    unfold jPolyNat
    dsimp only [lo, hi]
    split_ifs with hlt
    · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty_of_lt hlt
      rw [hemp, Finset.sum_empty]
    · exact (jSumNatAux_eq_sum_Icc a b d1 d2 d3 (liftRange m_d) lo hi (by omega)).symm
  rw [← hLHS_card, ← hRHS_card]
  rcases exists_extCoord5_eq_liftMin m_d with ⟨α_min, hmin⟩
  rcases exists_extCoord5_eq_liftMax m_d with ⟨α_max, hmax⟩
  have hy_min : y α_min = 0 := by
    apply Nat.cast_injective (R := ℤ)
    rw [hy_coe α_min, hmin, sub_self, Nat.cast_zero]
  have hy_max : y α_max = liftRange m_d := by
    apply Nat.cast_injective (R := ℤ); rw [hy_coe α_max, hmax, liftRange_coe]
  let fwdFst (p : Σ _ : Fin 4 → ℤ, ℤ × ℤ) : ℕ :=
    Int.toNat (p.2.2 - p.2.1 - liftMin m_d + 10)
  let fwdSnd (p : Σ _ : Fin 4 → ℤ, ℤ × ℤ) (α : Fin 5) : ℕ :=
    Int.toNat (extCoord5 p.1 α - p.2.1 + 10 + (y α : ℤ))
  refine Finset.card_bij
    (fun (p : Σ _ : Fin 4 → ℤ, ℤ × ℤ) _ => (⟨fwdFst p, fwdSnd p⟩ : Σ _ : ℕ, Fin 5 → ℕ))
    (fun p hp => ?_)
    (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun q hq => ?_)
  · rcases Finset.mem_sigma.mp hp with ⟨_, huv⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    have hu' := (mem_Icc_liftMax_sub_liftMin_iff p.1 a p.2.1).mp hu
    have hv' := (mem_Icc_liftMax_sub_liftMin_iff (p.1 + m_d) b p.2.2).mp hv
    have hex_add : ∀ α : Fin 5, extCoord5 (p.1 + m_d) α = extCoord5 p.1 α + extCoord5 m_d α := by
      intro α; fin_cases α <;> simp [extCoord5]
    set S : ℤ := p.2.2 - p.2.1 - liftMin m_d + 10
    have hS_lo : ((lo : ℕ) : ℤ) ≤ S := by
      have h1 := (hu' α_max).1
      have h2 := (hv' α_max).2
      rw [hex_add α_max] at h2
      have hrc := liftRange_coe m_d
      dsimp only [lo, S]
      omega
    have hS_hi : S ≤ ((hi : ℕ) : ℤ) := by
      have h1 := (hu' α_min).2
      have h2 := (hv' α_min).1
      rw [hex_add α_min] at h2
      dsimp only [hi, S]
      omega
    have hS_nn : 0 ≤ S := by
      have : (0 : ℤ) ≤ (lo : ℤ) := Nat.cast_nonneg lo
      linarith
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Int.ofNat_le.mp (by rwa [Int.toNat_of_nonneg hS_nn])
    · exact Int.ofNat_le.mp (by rwa [Int.toNat_of_nonneg hS_nn])
    · rw [Fintype.mem_piFinset]
      intro α
      rw [Finset.mem_Icc]
      have h1 := hu' α
      have h2 := hv' α
      rw [hex_add α] at h2
      have hyα := hy_coe α
      rw [Nat.max_le, Nat.le_min]
      dsimp only [fwdFst, fwdSnd]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rcases Finset.mem_sigma.mp hp₁ with ⟨_, huv₁⟩
    rcases Finset.mem_product.mp huv₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨_, huv₂⟩
    rcases Finset.mem_product.mp huv₂ with ⟨hu₂, hv₂⟩
    have hu₁' := (mem_Icc_liftMax_sub_liftMin_iff p₁.1 a p₁.2.1).mp hu₁
    have hv₁' := (mem_Icc_liftMax_sub_liftMin_iff (p₁.1 + m_d) b p₁.2.2).mp hv₁
    have hu₂' := (mem_Icc_liftMax_sub_liftMin_iff p₂.1 a p₂.2.1).mp hu₂
    have hv₂' := (mem_Icc_liftMax_sub_liftMin_iff (p₂.1 + m_d) b p₂.2.2).mp hv₂
    have hex_add : ∀ (m : Fin 4 → ℤ) (α : Fin 5),
        extCoord5 (m + m_d) α = extCoord5 m α + extCoord5 m_d α := by
      intro m α; fin_cases α <;> simp [extCoord5]
    have hS₁_nn : 0 ≤ p₁.2.2 - p₁.2.1 - liftMin m_d + 10 := by
      have h1 := (hu₁' α_max).1; have h2 := (hv₁' α_max).2
      rw [hex_add p₁.1 α_max] at h2
      have hrc := liftRange_coe m_d; omega
    have hS₂_nn : 0 ≤ p₂.2.2 - p₂.2.1 - liftMin m_d + 10 := by
      have h1 := (hu₂' α_max).1; have h2 := (hv₂' α_max).2
      rw [hex_add p₂.1 α_max] at h2
      have hrc := liftRange_coe m_d; omega
    rcases Sigma.mk.inj_iff.mp heq with ⟨hfst, hsnd_heq⟩
    have hsnd_fn : fwdSnd p₁ = fwdSnd p₂ := eq_of_heq hsnd_heq
    have hs_eq : p₁.2.2 - p₁.2.1 - liftMin m_d + 10 = p₂.2.2 - p₂.2.1 - liftMin m_d + 10 := by
      dsimp only [fwdFst] at hfst
      have hc := congrArg (fun k : ℕ => (k : ℤ)) hfst
      rwa [Int.toNat_of_nonneg hS₁_nn, Int.toNat_of_nonneg hS₂_nn] at hc
    have hN_eq : ∀ α : Fin 5,
        extCoord5 p₁.1 α - p₁.2.1 = extCoord5 p₂.1 α - p₂.2.1 := by
      intro α
      have h1 := (hu₁' α).1; have h2 := (hu₂' α).1
      have hnn1 : 0 ≤ extCoord5 p₁.1 α - p₁.2.1 + 10 + (y α : ℤ) := by omega
      have hnn2 : 0 ≤ extCoord5 p₂.1 α - p₂.2.1 + 10 + (y α : ℤ) := by omega
      have hsnd : fwdSnd p₁ α = fwdSnd p₂ α := congrFun hsnd_fn α
      dsimp only [fwdSnd] at hsnd
      have hc := congrArg (fun k : ℕ => (k : ℤ)) hsnd
      rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at hc
      linarith
    have hu_eq : p₁.2.1 = p₂.2.1 := by
      have h0 := hN_eq 0
      simp only [extCoord5_zero, zero_sub, neg_inj] at h0
      exact h0
    have hv_eq : p₁.2.2 = p₂.2.2 := by linarith
    have hm_eq : p₁.1 = p₂.1 := by
      funext μ
      have hμ := hN_eq μ.succ
      simp only [extCoord5_succ, hu_eq] at hμ
      linarith
    have hp_pair : p₁.2 = p₂.2 := Prod.ext hu_eq hv_eq
    exact Sigma.ext hm_eq (heq_of_eq hp_pair)
  · rcases Finset.mem_sigma.mp hq with ⟨hs, hN⟩
    rw [Fintype.mem_piFinset] at hN
    let n : Fin 5 → ℤ := fun α => (q.2 α : ℤ) - 10 - (y α : ℤ)
    have hn_bounds : ∀ α : Fin 5,
        0 ≤ n α ∧ n α ≤ (a : ℤ) ∧
          0 ≤ n α + (y α : ℤ) - ((q.1 : ℤ) - 10) ∧
          n α + (y α : ℤ) - ((q.1 : ℤ) - 10) ≤ (b : ℤ) := by
      intro α
      rcases Finset.mem_Icc.mp (hN α) with ⟨hlo_α, hhi_α⟩
      have h1 : (10 + y α : ℕ) ≤ q.2 α := le_trans (Nat.le_max_left _ _) hlo_α
      have h2 : q.1 ≤ q.2 α := le_trans (Nat.le_max_right _ _) hlo_α
      have h3 : q.2 α ≤ a + 10 + y α := le_trans hhi_α (Nat.min_le_left _ _)
      have h4 : q.2 α ≤ q.1 + b := le_trans hhi_α (Nat.min_le_right _ _)
      dsimp only [n]
      omega
    let u : ℤ := -n 0
    let m : Fin 4 → ℤ := fun μ => n μ.succ - n 0
    let v : ℤ := (q.1 : ℤ) - 10 + liftMin m_d - n 0
    have hcoord : ∀ α : Fin 5, extCoord5 m α - u = n α := by
      intro α
      fin_cases α <;> dsimp [extCoord5, m, u] <;> ring
    have hex_add : ∀ α : Fin 5, extCoord5 (m + m_d) α = extCoord5 m α + extCoord5 m_d α := by
      intro α; fin_cases α <;> simp [extCoord5]
    have hu_mem : u ∈ Finset.Icc (liftMax m - (a : ℤ)) (liftMin m) := by
      rw [mem_Icc_liftMax_sub_liftMin_iff]
      intro α; rw [hcoord α]
      exact ⟨(hn_bounds α).1, (hn_bounds α).2.1⟩
    have hv_mem : v ∈ Finset.Icc (liftMax (m + m_d) - (b : ℤ)) (liftMin (m + m_d)) := by
      rw [mem_Icc_liftMax_sub_liftMin_iff]
      intro α
      rw [hex_add α]
      have hrew : extCoord5 m α + extCoord5 m_d α - v =
          n α + (y α : ℤ) - ((q.1 : ℤ) - 10) := by
        have hc := hcoord α
        have hyc := hy_coe α
        dsimp only [u, v] at hc ⊢
        linarith
      rw [hrew]
      exact ⟨(hn_bounds α).2.2.1, (hn_bounds α).2.2.2⟩
    have hr_m : liftRange m ≤ 5 := by
      have hpos : 0 < (Finset.Icc (liftMax m - (a : ℤ)) (liftMin m)).card :=
        Finset.card_pos.mpr ⟨u, hu_mem⟩
      rw [card_Icc_liftMax_sub_liftMin] at hpos
      omega
    refine ⟨⟨m, (u, v)⟩,
      Finset.mem_sigma.mpr ⟨hbox m hr_m,
        Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩⟩, ?_⟩
    have hfst : Int.toNat (v - u - liftMin m_d + 10) = q.1 := by
      have hv_rew : v - u - liftMin m_d + 10 = (q.1 : ℤ) := by dsimp only [u, v]; ring
      rw [hv_rew, Int.toNat_natCast]
    refine Sigma.ext hfst (heq_of_eq ?_)
    funext α
    dsimp only [fwdSnd]
    have hsnd_rew : extCoord5 m α - u + 10 + (y α : ℤ) = (q.2 α : ℤ) := by
      rw [hcoord α]; dsimp only [n]; ring
    rw [hsnd_rew, Int.toNat_natCast]

private theorem sum_sub_liftRange_pair_eq_jPolyNat
    {a b d1 d2 d3 : ℕ} (ha : a ≤ 5) (hb : b ≤ 6)
    (m_d : Fin 4 → ℤ) (hr10 : liftRange m_d ≤ 10)
    (hperm : ([Int.toNat (extCoord5 m_d 0 - liftMin m_d),
               Int.toNat (extCoord5 m_d 1 - liftMin m_d),
               Int.toNat (extCoord5 m_d 2 - liftMin m_d),
               Int.toNat (extCoord5 m_d 3 - liftMin m_d),
               Int.toNat (extCoord5 m_d 4 - liftMin m_d)]).Perm
              [0, d1, d2, d3, liftRange m_d]) :
    (∑ m ∈ intBox4 5, ((a + 1) - liftRange m) * ((b + 1) - liftRange (m + m_d))) =
      jPolyNat a b d1 d2 d3 (liftRange m_d) :=
  sum_sub_liftRange_pair_eq_jPolyNat_of_box (intBox4 5)
    (fun _ hm => mem_intBox4_of_liftRange_le hm) ha hb m_d hr10 hperm


/-! ### Exact Radius-6 Rational Constants, Grid Autocorrelation Identities, `(J)` Predicate, `β = 0` Witness, and Auxiliary Global Gap -/

/-- Radius-6 weight-square sum `W = ∑_h w(r(h))² = 2723593 / 25000 = 108.94372`. -/
noncomputable def rad6ConstW : ℝ := (2723593 : ℝ) / 25000

/-- Normalized linear active weight sum `A = (∑_h w(r(h))) / W = 14477500 / 2723593`. -/
noncomputable def rad6ConstA : ℝ := (14477500 : ℝ) / 2723593

/-- Normalized core weight sum `B = (∑_h y(r(h))) / W = 7165750 / 2723593`. -/
noncomputable def rad6ConstB : ℝ := (7165750 : ℝ) / 2723593

/-- `ℤ_5` positive-square multiplier `λ = 1033077 / 29959523`. -/
noncomputable def rad6ConstLam : ℝ := (1033077 : ℝ) / 29959523

/-- Auxiliary `H²` coefficient `s = 133531471 / 149797615`. -/
noncomputable def rad6ConstS : ℝ := (133531471 : ℝ) / 149797615

/-- Diagonal offset `D = 1 - s + λ = 21431529 / 149797615`. -/
noncomputable def rad6ConstD : ℝ := (21431529 : ℝ) / 149797615

/-- Critical Joint Patch-Shell threshold `d_0 = (D + (1/1000) A) / B = 44455583 / 788232500 ≈ 0.05639907`. -/
noncomputable def rad6ConstD0 : ℝ := (44455583 : ℝ) / 788232500

/-- Exact mixed patch-shell cost ratio `L = 8682000 / 5922871 ≈ 1.46584317`. -/
noncomputable def rad6ConstL : ℝ := (8682000 : ℝ) / 5922871

/-- Global auxiliary spectral-gap lower bound `γ(θ) = ((θ - d_0) * B) / s` for `H² ≥ γ(θ) H`. -/
noncomputable def jointPatchShellGap (θ : ℝ) : ℝ :=
  ((θ - rad6ConstD0) * rad6ConstB) / rad6ConstS

theorem jointPatchShellGap_target_eq :
    jointPatchShellGap ((57 : ℝ) / 1000) = (947339 : ℝ) / 534125884 := by
  unfold jointPatchShellGap rad6ConstD0 rad6ConstB rad6ConstS
  norm_num

theorem jointPatchShellGap_target_pos :
    0 < jointPatchShellGap ((57 : ℝ) / 1000) := by
  rw [jointPatchShellGap_target_eq]
  norm_num

private theorem sum_grid_eq_sum_intBox4_five {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (F : (Fin 4 → ℤ) → ℝ)
    (hsupp : ∀ m : Fin 4 → ℤ, 6 ≤ liftRange m → F m = 0) :
    (∑ h : BlockGrid4D k, F (centeredGridLift h)) = ∑ m ∈ intBox4 5, F m := by
  classical
  have hsub : (intBox4 5).filter (fun m => liftRange m ≤ 5) ⊆ intBox4 5 :=
    Finset.filter_subset _ _
  have hbox_eq : (∑ m ∈ intBox4 5, F m) =
      ∑ m ∈ (intBox4 5).filter (fun m => liftRange m ≤ 5), F m := by
    refine (Finset.sum_subset hsub fun m hm5 hm => ?_).symm
    have hnot : ¬liftRange m ≤ 5 := fun hr => hm (Finset.mem_filter.mpr ⟨hm5, hr⟩)
    exact hsupp m (by omega)
  have huniv_eq : (∑ h : BlockGrid4D k, F (centeredGridLift h)) =
      ∑ h ∈ Finset.univ.filter (fun h : BlockGrid4D k => gridRangeDist h ≤ 5),
        F (centeredGridLift h) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun h _ hh => ?_).symm
    have hnot : ¬gridRangeDist h ≤ 5 := fun hr => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hr⟩)
    have hgt : 6 ≤ gridRangeDist h := by omega
    refine hsupp (centeredGridLift h) ?_
    exact le_trans hgt (gridRangeDist_le_of_lift h (centeredGridLift h) (centeredGridLift_cast h))
  rw [huniv_eq, hbox_eq]
  refine (Finset.sum_bij
    (fun (m : Fin 4 → ℤ) _ => (fun μ : Fin 4 => (m μ : ZMod (k μ))))
    (fun m hm => ?_)
    (fun m₁ hm₁ m₂ hm₂ heq => ?_)
    (fun h hh => ?_)
    (fun m hm => ?_)).symm
  · have hr : liftRange m ≤ 5 := (Finset.mem_filter.mp hm).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [gridRangeDist_eq_liftRange_of_short m (fun μ => by have := hk μ; omega)]
    exact hr
  · have hr₁ : liftRange m₁ ≤ 5 := (Finset.mem_filter.mp hm₁).2
    have hr₂ : liftRange m₂ ≤ 5 := (Finset.mem_filter.mp hm₂).2
    let d : BlockGrid4D k := fun μ => (m₁ μ : ZMod (k μ))
    have he₁ := eq_centeredGridLift_of_two_mul_liftRange_lt d m₁ (fun _ => rfl)
      (fun μ => by have := hk μ; omega)
    have he₂ := eq_centeredGridLift_of_two_mul_liftRange_lt d m₂
      (fun μ => (congrFun heq μ).symm)
      (fun μ => by have := hk μ; omega)
    exact he₁.trans he₂.symm
  · have hhr : gridRangeDist h ≤ 5 := (Finset.mem_filter.mp hh).2
    rcases exists_lift_gridRangeDist h with ⟨m, hm, hr⟩
    have hmr : liftRange m ≤ 5 := by omega
    exact ⟨m, Finset.mem_filter.mpr ⟨mem_intBox4_of_liftRange_le hmr, hmr⟩, funext hm⟩
  · have hr : liftRange m ≤ 5 := (Finset.mem_filter.mp hm).2
    have he := eq_centeredGridLift_of_two_mul_liftRange_lt
      (fun μ => (m μ : ZMod (k μ))) m (fun _ => rfl) (fun μ => by have := hk μ; omega)
    rw [← he]

private theorem gridRangeDist_centeredGridLift {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (h : BlockGrid4D k) (hr : gridRangeDist h ≤ 19) :
    liftRange (centeredGridLift h) = gridRangeDist h := by
  rcases exists_lift_gridRangeDist h with ⟨m, hm, hm_r⟩
  have he := eq_centeredGridLift_of_two_mul_liftRange_lt h m hm
    (fun μ => by have := hk μ; omega)
  rw [← he, hm_r]

private theorem sum_intBox4_five_sub_liftRange {a : ℕ} (ha : a ≤ 5) :
    (∑ m ∈ intBox4 5, (((a + 1) - liftRange m : ℕ) : ℝ)) = ((a + 1 : ℝ)) ^ 5 := by
  have hnat : (∑ m ∈ intBox4 5, ((a + 1) - liftRange m)) = (a + 1) ^ 5 := by
    rw [← sum_sub_liftRange_eq_pow_five a]
    refine (Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)).symm
    · rw [intBox4, Fintype.mem_piFinset] at hm ⊢
      intro μ
      rcases Finset.mem_Icc.mp (hm μ) with ⟨h1, h2⟩
      rw [Finset.mem_Icc]; omega
    · by_contra hne
      exact hm (mem_intBox4_of_liftRange_le (by omega))
  exact_mod_cast hnat

theorem sum_rad6WeightW_eq {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) :
    (∑ h : BlockGrid4D k, rad6WeightW (gridRangeDist h)) = (5791 : ℝ) / 10 := by
  have hmatch : ∀ h : BlockGrid4D k,
      rad6WeightW (gridRangeDist h) = rad6WeightW (liftRange (centeredGridLift h)) := by
    intro h
    by_cases hr : gridRangeDist h ≤ 5
    · rw [gridRangeDist_centeredGridLift hk h (by omega)]
    · have hge1 : 6 ≤ gridRangeDist h := by omega
      have hge2 : 6 ≤ liftRange (centeredGridLift h) :=
        le_trans hge1 (gridRangeDist_le_of_lift h _ (centeredGridLift_cast h))
      rw [rad6WeightW_eq_zero_of_ge_six hge1, rad6WeightW_eq_zero_of_ge_six hge2]
  simp_rw [hmatch]
  rw [sum_grid_eq_sum_intBox4_five hk (fun m => rad6WeightW (liftRange m))
    (fun m hm => rad6WeightW_eq_zero_of_ge_six hm)]
  have hexp : ∀ m ∈ intBox4 5,
      rad6WeightW (liftRange m) =
        ((325 : ℝ) * (((1 - liftRange m : ℕ) : ℝ)) +
         (1 : ℝ) * (((2 - liftRange m : ℕ) : ℝ)) +
         (30 : ℝ) * (((3 - liftRange m : ℕ) : ℝ)) +
         (37 : ℝ) * (((4 - liftRange m : ℕ) : ℝ)) +
         (9 : ℝ) * (((5 - liftRange m : ℕ) : ℝ)) +
         (65 : ℝ) * (((6 - liftRange m : ℕ) : ℝ))) / 1000 := by
    intro m _
    unfold rad6WeightW
    rw [rad6WeightWInt_decomp (liftRange m)]
    push_cast; ring
  rw [Finset.sum_congr rfl hexp, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_intBox4_five_sub_liftRange (a := 0) (by omega),
      sum_intBox4_five_sub_liftRange (a := 1) (by omega),
      sum_intBox4_five_sub_liftRange (a := 2) (by omega),
      sum_intBox4_five_sub_liftRange (a := 3) (by omega),
      sum_intBox4_five_sub_liftRange (a := 4) (by omega),
      sum_intBox4_five_sub_liftRange (a := 5) (by omega)]
  norm_num

theorem sum_rad6WeightY_eq {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) :
    (∑ h : BlockGrid4D k, rad6WeightY (gridRangeDist h)) = (28663 : ℝ) / 100 := by
  have hmatch : ∀ h : BlockGrid4D k,
      rad6WeightY (gridRangeDist h) = rad6WeightY (liftRange (centeredGridLift h)) := by
    intro h
    by_cases hr : gridRangeDist h ≤ 4
    · rw [gridRangeDist_centeredGridLift hk h (by omega)]
    · have hge1 : 5 ≤ gridRangeDist h := by omega
      have hge2 : 5 ≤ liftRange (centeredGridLift h) :=
        le_trans hge1 (gridRangeDist_le_of_lift h _ (centeredGridLift_cast h))
      rw [rad6WeightY_eq_zero_of_ge_five hge1, rad6WeightY_eq_zero_of_ge_five hge2]
  simp_rw [hmatch]
  rw [sum_grid_eq_sum_intBox4_five hk (fun m => rad6WeightY (liftRange m))
    (fun m hm => rad6WeightY_eq_zero_of_ge_five (by omega))]
  have hexp : ∀ m ∈ intBox4 5,
      rad6WeightY (liftRange m) =
        ((325 : ℝ) * (((1 - liftRange m : ℕ) : ℝ)) +
         (1 : ℝ) * (((2 - liftRange m : ℕ) : ℝ)) -
         (66 : ℝ) * (((3 - liftRange m : ℕ) : ℝ)) +
         (164 : ℝ) * (((4 - liftRange m : ℕ) : ℝ)) +
         (43 : ℝ) * (((5 - liftRange m : ℕ) : ℝ))) / 1000 := by
    intro m _
    unfold rad6WeightY
    have h := congrArg (fun z : ℤ => (z : ℝ)) (rad6WeightYInt_decomp (liftRange m))
    push_cast at h
    rw [h]
  rw [Finset.sum_congr rfl hexp, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_intBox4_five_sub_liftRange (a := 0) (by omega),
      sum_intBox4_five_sub_liftRange (a := 1) (by omega),
      sum_intBox4_five_sub_liftRange (a := 2) (by omega),
      sum_intBox4_five_sub_liftRange (a := 3) (by omega),
      sum_intBox4_five_sub_liftRange (a := 4) (by omega)]
  norm_num

private theorem sum_rad6WeightW_pair_eq_wgNat6 {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (d : BlockGrid4D k) {d1 d2 d3 : ℕ}
    (hr10 : gridRangeDist d ≤ 10)
    (hperm : ([Int.toNat (extCoord5 (centeredGridLift d) 0 - liftMin (centeredGridLift d)),
               Int.toNat (extCoord5 (centeredGridLift d) 1 - liftMin (centeredGridLift d)),
               Int.toNat (extCoord5 (centeredGridLift d) 2 - liftMin (centeredGridLift d)),
               Int.toNat (extCoord5 (centeredGridLift d) 3 - liftMin (centeredGridLift d)),
               Int.toNat (extCoord5 (centeredGridLift d) 4 - liftMin (centeredGridLift d))]).Perm
              [0, d1, d2, d3, liftRange (centeredGridLift d)]) :
    (∑ h : BlockGrid4D k,
      rad6WeightW (gridRangeDist h) * rad6WeightW (gridRangeDist (h + d))) =
      (wgNat6 d1 d2 d3 (gridRangeDist d) : ℝ) / 1000000 := by
  set m_d := centeredGridLift d
  have hmd_r : liftRange m_d = gridRangeDist d :=
    gridRangeDist_centeredGridLift hk d (by omega)
  have hmatch : ∀ h : BlockGrid4D k,
      rad6WeightW (gridRangeDist h) * rad6WeightW (gridRangeDist (h + d)) =
        rad6WeightW (liftRange (centeredGridLift h)) *
          rad6WeightW (liftRange (centeredGridLift h + m_d)) := by
    intro h
    by_cases hr : gridRangeDist h ≤ 5
    · have hm_h : liftRange (centeredGridLift h) = gridRangeDist h :=
        gridRangeDist_centeredGridLift hk h (by omega)
      have hsum_short : ∀ μ : Fin 4, 2 * liftRange (centeredGridLift h + m_d) < k μ := by
        intro μ
        have hle := liftRange_add_le (centeredGridLift h) m_d
        have := hk μ; omega
      have hcast_sum : (fun μ : Fin 4 => ((centeredGridLift h + m_d) μ : ZMod (k μ))) = h + d := by
        funext μ
        simp [m_d, centeredGridLift_cast]
      have hsum_r : gridRangeDist (h + d) = liftRange (centeredGridLift h + m_d) := by
        rw [← hcast_sum]
        exact gridRangeDist_eq_liftRange_of_short _ hsum_short
      rw [hm_h, hsum_r]
    · have hge1 : 6 ≤ gridRangeDist h := by omega
      have hge2 : 6 ≤ liftRange (centeredGridLift h) :=
        le_trans hge1 (gridRangeDist_le_of_lift h _ (centeredGridLift_cast h))
      rw [rad6WeightW_eq_zero_of_ge_six hge1, rad6WeightW_eq_zero_of_ge_six hge2,
        zero_mul, zero_mul]
  simp_rw [hmatch]
  rw [sum_grid_eq_sum_intBox4_five hk
    (fun m => rad6WeightW (liftRange m) * rad6WeightW (liftRange (m + m_d)))
    (fun m hm => by rw [rad6WeightW_eq_zero_of_ge_six hm, zero_mul])]
  have hnat_sum :
      (∑ m ∈ intBox4 5,
        rad6WeightWInt (liftRange m) * rad6WeightWInt (liftRange (m + m_d))) =
      wgNat6 d1 d2 d3 (liftRange m_d) := by
    let cW : Fin 6 → ℕ
      | ⟨0, _⟩ => 325
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 30
      | ⟨3, _⟩ => 37
      | ⟨4, _⟩ => 9
      | ⟨5, _⟩ => 65
    have hdec : ∀ r : ℕ, rad6WeightWInt r = ∑ i : Fin 6, cW i * ((i.1 + 1) - r) := by
      intro r
      rw [rad6WeightWInt_decomp r, Fin.sum_univ_six]
      rfl
    have hprod_expand : ∀ m ∈ intBox4 5,
        rad6WeightWInt (liftRange m) * rad6WeightWInt (liftRange (m + m_d)) =
          ∑ i : Fin 6, ∑ j : Fin 6,
            (cW i * cW j) * (((i.1 + 1) - liftRange m) * ((j.1 + 1) - liftRange (m + m_d))) := by
      intro m _
      rw [hdec (liftRange m), hdec (liftRange (m + m_d)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hprod_expand, Finset.sum_comm]
    have hswap2 :
        (∑ i : Fin 6, ∑ m ∈ intBox4 5, ∑ j : Fin 6,
          (cW i * cW j) * (((i.1 + 1) - liftRange m) * ((j.1 + 1) - liftRange (m + m_d)))) =
        ∑ i : Fin 6, ∑ j : Fin 6,
          (cW i * cW j) * jPolyNat i.1 j.1 d1 d2 d3 (liftRange m_d) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum,
        sum_sub_liftRange_pair_eq_jPolyNat (by omega) (by omega) m_d (by omega) hperm]
    rw [hswap2]
    simp only [Fin.sum_univ_six]
    change (cW 0 * cW 0 * jPolyNat 0 0 d1 d2 d3 (liftRange m_d) +
            cW 0 * cW 1 * jPolyNat 0 1 d1 d2 d3 (liftRange m_d) +
            cW 0 * cW 2 * jPolyNat 0 2 d1 d2 d3 (liftRange m_d) +
            cW 0 * cW 3 * jPolyNat 0 3 d1 d2 d3 (liftRange m_d) +
            cW 0 * cW 4 * jPolyNat 0 4 d1 d2 d3 (liftRange m_d) +
            cW 0 * cW 5 * jPolyNat 0 5 d1 d2 d3 (liftRange m_d)) +
           (cW 1 * cW 0 * jPolyNat 1 0 d1 d2 d3 (liftRange m_d) +
            cW 1 * cW 1 * jPolyNat 1 1 d1 d2 d3 (liftRange m_d) +
            cW 1 * cW 2 * jPolyNat 1 2 d1 d2 d3 (liftRange m_d) +
            cW 1 * cW 3 * jPolyNat 1 3 d1 d2 d3 (liftRange m_d) +
            cW 1 * cW 4 * jPolyNat 1 4 d1 d2 d3 (liftRange m_d) +
            cW 1 * cW 5 * jPolyNat 1 5 d1 d2 d3 (liftRange m_d)) +
           (cW 2 * cW 0 * jPolyNat 2 0 d1 d2 d3 (liftRange m_d) +
            cW 2 * cW 1 * jPolyNat 2 1 d1 d2 d3 (liftRange m_d) +
            cW 2 * cW 2 * jPolyNat 2 2 d1 d2 d3 (liftRange m_d) +
            cW 2 * cW 3 * jPolyNat 2 3 d1 d2 d3 (liftRange m_d) +
            cW 2 * cW 4 * jPolyNat 2 4 d1 d2 d3 (liftRange m_d) +
            cW 2 * cW 5 * jPolyNat 2 5 d1 d2 d3 (liftRange m_d)) +
           (cW 3 * cW 0 * jPolyNat 3 0 d1 d2 d3 (liftRange m_d) +
            cW 3 * cW 1 * jPolyNat 3 1 d1 d2 d3 (liftRange m_d) +
            cW 3 * cW 2 * jPolyNat 3 2 d1 d2 d3 (liftRange m_d) +
            cW 3 * cW 3 * jPolyNat 3 3 d1 d2 d3 (liftRange m_d) +
            cW 3 * cW 4 * jPolyNat 3 4 d1 d2 d3 (liftRange m_d) +
            cW 3 * cW 5 * jPolyNat 3 5 d1 d2 d3 (liftRange m_d)) +
           (cW 4 * cW 0 * jPolyNat 4 0 d1 d2 d3 (liftRange m_d) +
            cW 4 * cW 1 * jPolyNat 4 1 d1 d2 d3 (liftRange m_d) +
            cW 4 * cW 2 * jPolyNat 4 2 d1 d2 d3 (liftRange m_d) +
            cW 4 * cW 3 * jPolyNat 4 3 d1 d2 d3 (liftRange m_d) +
            cW 4 * cW 4 * jPolyNat 4 4 d1 d2 d3 (liftRange m_d) +
            cW 4 * cW 5 * jPolyNat 4 5 d1 d2 d3 (liftRange m_d)) +
           (cW 5 * cW 0 * jPolyNat 5 0 d1 d2 d3 (liftRange m_d) +
            cW 5 * cW 1 * jPolyNat 5 1 d1 d2 d3 (liftRange m_d) +
            cW 5 * cW 2 * jPolyNat 5 2 d1 d2 d3 (liftRange m_d) +
            cW 5 * cW 3 * jPolyNat 5 3 d1 d2 d3 (liftRange m_d) +
            cW 5 * cW 4 * jPolyNat 5 4 d1 d2 d3 (liftRange m_d) +
            cW 5 * cW 5 * jPolyNat 5 5 d1 d2 d3 (liftRange m_d)) = _
    dsimp only [cW, wgNat6]
    ring
  have hreal :
      (∑ m ∈ intBox4 5,
        rad6WeightW (liftRange m) * rad6WeightW (liftRange (m + m_d))) =
      ((∑ m ∈ intBox4 5,
        rad6WeightWInt (liftRange m) * rad6WeightWInt (liftRange (m + m_d)) : ℕ) : ℝ) /
        1000000 := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold rad6WeightW
    ring
  rw [hreal, hnat_sum, hmd_r]

theorem sum_sq_rad6WeightW_eq {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) :
    (∑ h : BlockGrid4D k, (rad6WeightW (gridRangeDist h)) ^ 2) = rad6ConstW := by
  have h0_lift : centeredGridLift (0 : BlockGrid4D k) = 0 := by
    funext μ; simp [centeredGridLift]
  have hperm0 :
      ([Int.toNat (extCoord5 (centeredGridLift (0 : BlockGrid4D k)) 0 -
          liftMin (centeredGridLift (0 : BlockGrid4D k))),
        Int.toNat (extCoord5 (centeredGridLift (0 : BlockGrid4D k)) 1 -
          liftMin (centeredGridLift (0 : BlockGrid4D k))),
        Int.toNat (extCoord5 (centeredGridLift (0 : BlockGrid4D k)) 2 -
          liftMin (centeredGridLift (0 : BlockGrid4D k))),
        Int.toNat (extCoord5 (centeredGridLift (0 : BlockGrid4D k)) 3 -
          liftMin (centeredGridLift (0 : BlockGrid4D k))),
        Int.toNat (extCoord5 (centeredGridLift (0 : BlockGrid4D k)) 4 -
          liftMin (centeredGridLift (0 : BlockGrid4D k)))]).Perm
      [0, 0, 0, 0, liftRange (centeredGridLift (0 : BlockGrid4D k))] := by
    rw [h0_lift]
    have hr0 : liftRange (0 : Fin 4 → ℤ) = 0 := liftRange_zero
    rw [hr0]
    simp [extCoord5, liftMin]
  have hp := sum_rad6WeightW_pair_eq_wgNat6 hk (0 : BlockGrid4D k) (d1 := 0) (d2 := 0) (d3 := 0)
    (by simp) hperm0
  simp only [add_zero, gridRangeDist_zero, wgNat6_zero, ← sq] at hp
  rw [hp]
  unfold rad6ConstW
  norm_num

private theorem sum_rad6MixedShell_eq_ePosNeg6 {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (d : BlockGrid4D k) {d1 d2 d3 : ℕ}
    (hr10 : gridRangeDist d ≤ 10)
    (hperm : ([Int.toNat (extCoord5 (centeredGridLift d) 0 - liftMin (centeredGridLift d)),
               Int.toNat (extCoord5 (centeredGridLift d) 1 - liftMin (centeredGridLift d)),
               Int.toNat (extCoord5 (centeredGridLift d) 2 - liftMin (centeredGridLift d)),
               Int.toNat (extCoord5 (centeredGridLift d) 3 - liftMin (centeredGridLift d)),
               Int.toNat (extCoord5 (centeredGridLift d) 4 - liftMin (centeredGridLift d))]).Perm
              [0, d1, d2, d3, liftRange (centeredGridLift d)]) :
    (∑ h : BlockGrid4D k,
      if gridRangeDist (h + d) = 6 then rad6WeightY (gridRangeDist h) else 0) =
      (((ePosNeg6 d1 d2 d3 (gridRangeDist d)).1 : ℝ) -
        ((ePosNeg6 d1 d2 d3 (gridRangeDist d)).2 : ℝ)) / 1000 := by
  set m_d := centeredGridLift d
  have hmd_r : liftRange m_d = gridRangeDist d :=
    gridRangeDist_centeredGridLift hk d (by omega)
  have hmatch : ∀ h : BlockGrid4D k,
      (if gridRangeDist (h + d) = 6 then rad6WeightY (gridRangeDist h) else 0) =
      (if liftRange (centeredGridLift h + m_d) = 6 then
        rad6WeightY (liftRange (centeredGridLift h)) else 0) := by
    intro h
    by_cases hr : gridRangeDist h ≤ 4
    · have hm_h : liftRange (centeredGridLift h) = gridRangeDist h :=
        gridRangeDist_centeredGridLift hk h (by omega)
      have hsum_short : ∀ μ : Fin 4, 2 * liftRange (centeredGridLift h + m_d) < k μ := by
        intro μ
        have hle := liftRange_add_le (centeredGridLift h) m_d
        have := hk μ; omega
      have hcast_sum : (fun μ : Fin 4 => ((centeredGridLift h + m_d) μ : ZMod (k μ))) = h + d := by
        funext μ; simp [m_d, centeredGridLift_cast]
      have hsum_r : gridRangeDist (h + d) = liftRange (centeredGridLift h + m_d) := by
        rw [← hcast_sum]; exact gridRangeDist_eq_liftRange_of_short _ hsum_short
      rw [hm_h, hsum_r]
    · have hge1 : 5 ≤ gridRangeDist h := by omega
      have hge2 : 5 ≤ liftRange (centeredGridLift h) :=
        le_trans hge1 (gridRangeDist_le_of_lift h _ (centeredGridLift_cast h))
      rw [rad6WeightY_eq_zero_of_ge_five hge1, rad6WeightY_eq_zero_of_ge_five hge2,
        ite_self, ite_self]
  simp_rw [hmatch]
  rw [sum_grid_eq_sum_intBox4_five hk
    (fun m => if liftRange (m + m_d) = 6 then rad6WeightY (liftRange m) else 0)
    (fun m hm => by rw [rad6WeightY_eq_zero_of_ge_five (by omega), ite_self])]
  have hint_sum :
      (∑ m ∈ intBox4 5,
        (rad6WeightYInt (liftRange m) : ℤ) *
          (if liftRange (m + m_d) = 6 then (1 : ℤ) else 0)) =
      ((ePosNeg6 d1 d2 d3 (liftRange m_d)).1 : ℤ) -
        ((ePosNeg6 d1 d2 d3 (liftRange m_d)).2 : ℤ) := by
    let cY : Fin 5 → ℤ
      | ⟨0, _⟩ => 325
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => -66
      | ⟨3, _⟩ => 164
      | ⟨4, _⟩ => 43
    have hdecY : ∀ r : ℕ, (rad6WeightYInt r : ℤ) =
        ∑ i : Fin 5, cY i * (((i.1 + 1) - r : ℕ) : ℤ) := by
      intro r
      rw [rad6WeightYInt_decomp r, Fin.sum_univ_five]
      dsimp [cY]; ring
    have hexp_term : ∀ m ∈ intBox4 5,
        (rad6WeightYInt (liftRange m) : ℤ) *
          (if liftRange (m + m_d) = 6 then (1 : ℤ) else 0) =
        ∑ i : Fin 5, cY i *
          ((((((i.1 + 1) - liftRange m) * (7 - liftRange (m + m_d)) : ℕ) : ℤ)) -
           2 * (((((i.1 + 1) - liftRange m) * (6 - liftRange (m + m_d)) : ℕ) : ℤ)) +
           (((((i.1 + 1) - liftRange m) * (5 - liftRange (m + m_d)) : ℕ) : ℤ))) := by
      intro m _
      rw [hdecY (liftRange m), shellSix_indicator_decomp (liftRange (m + m_d)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl hexp_term, Finset.sum_comm]
    have hinner : ∀ i : Fin 5,
        (∑ m ∈ intBox4 5, cY i *
          ((((((i.1 + 1) - liftRange m) * (7 - liftRange (m + m_d)) : ℕ) : ℤ)) -
           2 * (((((i.1 + 1) - liftRange m) * (6 - liftRange (m + m_d)) : ℕ) : ℤ)) +
           (((((i.1 + 1) - liftRange m) * (5 - liftRange (m + m_d)) : ℕ) : ℤ)))) =
        cY i * ((jPolyNat i.1 6 d1 d2 d3 (liftRange m_d) : ℤ) -
          2 * (jPolyNat i.1 5 d1 d2 d3 (liftRange m_d) : ℤ) +
          (jPolyNat i.1 4 d1 d2 d3 (liftRange m_d) : ℤ)) := by
      intro i
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h6 : (∑ m ∈ intBox4 5,
          (((((i.1 + 1) - liftRange m) * (7 - liftRange (m + m_d)) : ℕ) : ℤ))) =
          (jPolyNat i.1 6 d1 d2 d3 (liftRange m_d) : ℤ) := by
        exact_mod_cast
          sum_sub_liftRange_pair_eq_jPolyNat (a := i.1) (b := 6) (by omega) (by omega)
            m_d (by omega) hperm
      have h5 : (∑ m ∈ intBox4 5,
          (((((i.1 + 1) - liftRange m) * (6 - liftRange (m + m_d)) : ℕ) : ℤ))) =
          (jPolyNat i.1 5 d1 d2 d3 (liftRange m_d) : ℤ) := by
        exact_mod_cast
          sum_sub_liftRange_pair_eq_jPolyNat (a := i.1) (b := 5) (by omega) (by omega)
            m_d (by omega) hperm
      have h4 : (∑ m ∈ intBox4 5,
          (((((i.1 + 1) - liftRange m) * (5 - liftRange (m + m_d)) : ℕ) : ℤ))) =
          (jPolyNat i.1 4 d1 d2 d3 (liftRange m_d) : ℤ) := by
        exact_mod_cast
          sum_sub_liftRange_pair_eq_jPolyNat (a := i.1) (b := 4) (by omega) (by omega)
            m_d (by omega) hperm
      rw [h6, h5, h4]
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Fin.sum_univ_five]
    change cY 0 * ((jPolyNat 0 6 d1 d2 d3 (liftRange m_d) : ℤ) -
              2 * (jPolyNat 0 5 d1 d2 d3 (liftRange m_d) : ℤ) +
              (jPolyNat 0 4 d1 d2 d3 (liftRange m_d) : ℤ)) +
           cY 1 * ((jPolyNat 1 6 d1 d2 d3 (liftRange m_d) : ℤ) -
              2 * (jPolyNat 1 5 d1 d2 d3 (liftRange m_d) : ℤ) +
              (jPolyNat 1 4 d1 d2 d3 (liftRange m_d) : ℤ)) +
           cY 2 * ((jPolyNat 2 6 d1 d2 d3 (liftRange m_d) : ℤ) -
              2 * (jPolyNat 2 5 d1 d2 d3 (liftRange m_d) : ℤ) +
              (jPolyNat 2 4 d1 d2 d3 (liftRange m_d) : ℤ)) +
           cY 3 * ((jPolyNat 3 6 d1 d2 d3 (liftRange m_d) : ℤ) -
              2 * (jPolyNat 3 5 d1 d2 d3 (liftRange m_d) : ℤ) +
              (jPolyNat 3 4 d1 d2 d3 (liftRange m_d) : ℤ)) +
           cY 4 * ((jPolyNat 4 6 d1 d2 d3 (liftRange m_d) : ℤ) -
              2 * (jPolyNat 4 5 d1 d2 d3 (liftRange m_d) : ℤ) +
              (jPolyNat 4 4 d1 d2 d3 (liftRange m_d) : ℤ)) = _
    dsimp only [cY, ePosNeg6]
    push_cast; ring
  have hreal :
      (∑ m ∈ intBox4 5,
        if liftRange (m + m_d) = 6 then rad6WeightY (liftRange m) else 0) =
      (((∑ m ∈ intBox4 5,
        (rad6WeightYInt (liftRange m) : ℤ) *
          (if liftRange (m + m_d) = 6 then (1 : ℤ) else 0)) : ℤ) : ℝ) / 1000 := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold rad6WeightY
    split_ifs <;> simp
  rw [hreal, hint_sum, hmd_r]
  push_cast; rfl

/-- Displacement cost `d_*(d) = s - λ σ_5(d) - G(d)` on `BlockGrid4D k`. -/
noncomputable def rad6DistCost {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hdvd : ∀ μ : Fin 4, 5 ∣ k μ) (d : BlockGrid4D k) : ℝ :=
  rad6ConstS - rad6ConstLam * z5Kernel (gridSumMod5 hdvd d) -
    (∑ h : BlockGrid4D k,
      rad6WeightW (gridRangeDist h) * rad6WeightW (gridRangeDist (h + d))) / rad6ConstW

theorem rad6DistCost_zero {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ) :
    rad6DistCost hdvd (0 : BlockGrid4D k) = -rad6ConstD := by
  unfold rad6DistCost
  have h0 : gridSumMod5 hdvd 0 = 0 := by simp [gridSumMod5]
  have hz0 : z5Kernel 0 = 1 := rfl
  simp only [h0, hz0, add_zero, ← sq, sum_sq_rad6WeightW_eq hk]
  unfold rad6ConstW rad6ConstS rad6ConstLam rad6ConstD
  norm_num

theorem rad6DistCost_eq_zero_of_one {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    {d : BlockGrid4D k} (hd1 : gridRangeDist d = 1) :
    rad6DistCost hdvd d = 0 := by
  rcases exists_sorted_rep_of_lift (centeredGridLift d) with
    ⟨d1, d2, d3, h12, h23, h3r, hperm, hmod⟩
  have hmd_r : liftRange (centeredGridLift d) = 1 := by
    rw [gridRangeDist_centeredGridLift hk d (by omega), hd1]
  have hwg := sum_rad6WeightW_pair_eq_wgNat6 hk d (by omega) hperm
  have hmod_d : gridSumMod5 hdvd d =
      (((d1 + d2 + d3 + liftRange (centeredGridLift d) : ℕ) : ZMod 5)) := by
    rw [gridSumMod5_of_lift hdvd d (centeredGridLift d) (centeredGridLift_cast d), ← hmod]
  rw [hmd_r] at h3r hmod_d
  unfold rad6DistCost
  rw [hwg, hd1, hmod_d]
  -- Since 0 <= d1 <= d2 <= d3 <= 1, (d1, d2, d3) is one of (0,0,0), (0,0,1), (0,1,1), (1,1,1)
  have hcases : (d1 = 0 ∧ d2 = 0 ∧ d3 = 0) ∨ (d1 = 0 ∧ d2 = 0 ∧ d3 = 1) ∨
      (d1 = 0 ∧ d2 = 1 ∧ d3 = 1) ∨ (d1 = 1 ∧ d2 = 1 ∧ d3 = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [wgNat6_nn1]
    have hz : z5Kernel (((0 + 0 + 0 + 1 : ℕ) : ZMod 5)) = -(4 : ℝ) / 5 := rfl
    rw [hz]; unfold rad6ConstS rad6ConstLam rad6ConstW; norm_num
  · rw [wgNat6_nn2]
    have hz : z5Kernel (((0 + 0 + 1 + 1 : ℕ) : ZMod 5)) = (3 : ℝ) / 10 := rfl
    rw [hz]; unfold rad6ConstS rad6ConstLam rad6ConstW; norm_num
  · rw [wgNat6_nn3]
    have hz : z5Kernel (((0 + 1 + 1 + 1 : ℕ) : ZMod 5)) = (3 : ℝ) / 10 := rfl
    rw [hz]; unfold rad6ConstS rad6ConstLam rad6ConstW; norm_num
  · rw [wgNat6_nn4]
    have hz : z5Kernel (((1 + 1 + 1 + 1 : ℕ) : ZMod 5)) = -(4 : ℝ) / 5 := rfl
    rw [hz]; unfold rad6ConstS rad6ConstLam rad6ConstW; norm_num

/-- **Exact Distant Cost Positivity & Mixed Shell Domination (`gridRangeDist d ≥ 2`)**:
Combines the `996`-tuple kernel certificate (`2 ≤ r(d) ≤ 10`) with the tail vanishing
(`G(d) = E(d) = 0` for `r(d) ≥ 11`) to prove `0 ≤ rad6DistCost hdvd d` and
`E(d) ≤ L * W * rad6DistCost hdvd d` for **every** `d ∈ BlockGrid4D k` with `2 ≤ gridRangeDist d`. -/
theorem rad6DistCost_nonneg_and_mixedShell_le_of_two_le {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    {d : BlockGrid4D k} (hd2 : 2 ≤ gridRangeDist d) :
    (20368213 : ℝ) / 599190460 ≤ rad6DistCost hdvd d ∧
      (∑ h : BlockGrid4D k,
        if gridRangeDist (h + d) = 6 then rad6WeightY (gridRangeDist h) else 0) ≤
        rad6ConstL * rad6ConstW * rad6DistCost hdvd d := by
  by_cases hr10 : gridRangeDist d ≤ 10
  · rcases exists_sorted_rep_of_lift (centeredGridLift d) with
      ⟨d1, d2, d3, h12, h23, h3r, hperm, hmod⟩
    set r : ℕ := gridRangeDist d
    have hmd_r : liftRange (centeredGridLift d) = r :=
      gridRangeDist_centeredGridLift hk d (by omega)
    rw [hmd_r] at h3r hmod
    have hwg := sum_rad6WeightW_pair_eq_wgNat6 hk d hr10 hperm
    have hem := sum_rad6MixedShell_eq_ePosNeg6 hk d hr10 hperm
    have hmod_d : gridSumMod5 hdvd d = (((d1 + d2 + d3 + r : ℕ) : ZMod 5)) := by
      rw [gridSumMod5_of_lift hdvd d (centeredGridLift d) (centeredGridLift_cast d), ← hmod]
    have hchk := checkTupleNat6_of_bounds hd2 hr10 h12 h23 h3r
    unfold checkTupleNat6 at hchk
    dsimp only at hchk
    set rem := (d1 + d2 + d3 + r) % 5
    set basePos : ℕ :=
      if rem == 1 || rem == 4 then 1068251768 + 4132308 * 8 else 1068251768
    set baseNeg : ℕ :=
      if rem == 0 then 4132308 * 10
      else if rem == 2 || rem == 3 then 4132308 * 3
      else 0
    set wg := wgNat6 d1 d2 d3 r
    by_cases hle_c : basePos ≤ baseNeg + 11 * wg
    · simp [hle_c] at hchk
    · simp only [hle_c, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hchk
      rcases hchk with ⟨hc_min, hm_le⟩
      set c : ℕ := basePos - (baseNeg + 11 * wg)
      have hc_real : (c : ℝ) = (basePos : ℝ) - ((baseNeg : ℝ) + 11 * (wg : ℝ)) := by
        have hlt : baseNeg + 11 * wg < basePos := Nat.lt_of_not_ge hle_c
        dsimp only [c]
        rw [Nat.cast_sub (R := ℝ) (le_of_lt hlt)]
        push_cast; rfl
      have hval5 : (((d1 + d2 + d3 + r : ℕ) : ZMod 5)).val = rem := ZMod.val_natCast (n := 5) (d1 + d2 + d3 + r)
      have hbase_eq :
          ((basePos : ℝ) - (baseNeg : ℝ)) / 1198380920 =
            rad6ConstS - rad6ConstLam * z5Kernel (gridSumMod5 hdvd d) := by
        rw [hmod_d]
        unfold z5Kernel rad6ConstS rad6ConstLam
        rw [hval5]
        have hrem_lt : rem < 5 := Nat.mod_lt _ (by decide)
        have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
        rcases hrem_cases with h0 | h1 | h2 | h3 | h4
        · simp [basePos, baseNeg, h0]; norm_num
        · simp [basePos, baseNeg, h1]; norm_num
        · simp [basePos, baseNeg, h2]; norm_num
        · simp [basePos, baseNeg, h3]; norm_num
        · simp [basePos, baseNeg, h4]; norm_num
      have hcost_c : rad6DistCost hdvd d = (c : ℝ) / 1198380920 := by
        unfold rad6DistCost
        rw [hwg, ← hbase_eq, hc_real]
        unfold rad6ConstW
        dsimp only [wg, r]
        ring
      have hc_min_r : (40736426 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_min
      have hm_le_r :
          (65151581 : ℝ) * ((ePosNeg6 d1 d2 d3 r).1 : ℝ) ≤
            (8682 : ℝ) * (c : ℝ) + (65151581 : ℝ) * ((ePosNeg6 d1 d2 d3 r).2 : ℝ) := by
        exact_mod_cast hm_le
      refine ⟨?_, ?_⟩
      · rw [hcost_c]; linarith
      · rw [hem, hcost_c]
        unfold rad6ConstL rad6ConstW
        linarith
  · -- Tail regime gridRangeDist d >= 11: both G(d) = 0 and E(d) = 0 identically!
    have hr11 : 11 ≤ gridRangeDist d := by omega
    have hG0 : (∑ h : BlockGrid4D k,
        rad6WeightW (gridRangeDist h) * rad6WeightW (gridRangeDist (h + d))) = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      by_cases hh5 : gridRangeDist h ≤ 5
      · have htri := gridRangeDist_add_le (h + d) (-h)
        have hhd_sub : (h + d) + (-h) = d := by abel
        rw [hhd_sub, gridRangeDist_neg] at htri
        have hhd6 : 6 ≤ gridRangeDist (h + d) := by omega
        rw [rad6WeightW_eq_zero_of_ge_six hhd6, mul_zero]
      · rw [rad6WeightW_eq_zero_of_ge_six (by omega), zero_mul]
    have hE0 : (∑ h : BlockGrid4D k,
        if gridRangeDist (h + d) = 6 then rad6WeightY (gridRangeDist h) else 0) = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      split_ifs with hhd6
      · have htri := gridRangeDist_add_le (h + d) (-h)
        have hhd_sub : (h + d) + (-h) = d := by abel
        rw [hhd_sub, gridRangeDist_neg] at htri
        exact rad6WeightY_eq_zero_of_ge_five (by omega)
      · rfl
    have hz_le1 : z5Kernel (gridSumMod5 hdvd d) ≤ 1 := z5Kernel_le_one _
    have hcost_tail : (128366086 : ℝ) / 149797615 ≤ rad6DistCost hdvd d := by
      unfold rad6DistCost
      rw [hG0, zero_div, sub_zero]
      unfold rad6ConstS rad6ConstLam
      linarith
    refine ⟨by linarith, ?_⟩
    rw [hE0]
    unfold rad6ConstL rad6ConstW
    linarith

/-! ### Enlarged Patch-Shell Operators, `(J)` Coercivity Predicate, `β = 0` Witness, and `H² ≥ γ(θ) H` -/

/-- Enlarged radius-6 link region `R_z = ⋃_{u : gridRangeDist (u - z) ≤ 6} B_u` (`9,031` blocks). -/
noncomputable def patchShellLinks (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (z : BlockGrid4D k) : Finset (Link4D L) := by
  classical
  exact (Finset.univ.filter (fun u : BlockGrid4D k => gridRangeDist (u - z) ≤ 6)).biUnion
    (overlapBlockLinks L k)

theorem subset_patchShellLinks {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {z u : BlockGrid4D k} (hu : gridRangeDist (u - z) ≤ 6) :
    overlapBlockLinks L k u ⊆ patchShellLinks L k z := by
  classical
  intro e he
  unfold patchShellLinks
  exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, he⟩

/-- Active patch weighted residual sum `X_z f = ∑_i w(r(i - z)) Q_i f`. -/
noncomputable def patchOpX {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k,
    rad6WeightW (gridRangeDist (i - z)) *
      regionGibbsResidual (overlapBlockLinks L k i) β f U

/-- Active linear residual-square form `∑_i w(r(i - z)) (Q_i f)²` (`= ⟨f, X_z f⟩` conditionally on `R_z`). -/
noncomputable def patchQuadX {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k,
    rad6WeightW (gridRangeDist (i - z)) *
      (regionGibbsResidual (overlapBlockLinks L k i) β f U) ^ 2

/-- Core residual-square form `∑_i y(r(i - z)) (Q_i f)²` (`= ⟨f, Y_z f⟩` conditionally on `R_z`). -/
noncomputable def patchQuadY {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k,
    rad6WeightY (gridRangeDist (i - z)) *
      (regionGibbsResidual (overlapBlockLinks L k i) β f U) ^ 2

/-- Mixed patch-shell residual-square form
`∑_i ∑_{j : r(j - z) = 6} y(r(i - z)) (Q_j (Q_i f))²` (`= ⟨f, Y_z H_{J_z} f⟩` conditionally on `R_z`). -/
noncomputable def patchShellMixedQuad {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
    (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
      (regionGibbsResidual (overlapBlockLinks L k j) β
        (regionGibbsResidual (overlapBlockLinks L k i) β f) U) ^ 2

/-- Auxiliary global overlapping-block Hamiltonian `H f = ∑_{i ∈ Γ_k} Q_i f`. -/
noncomputable def auxBlockHamiltonian {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k, regionGibbsResidual (overlapBlockLinks L k i) β f U

theorem continuous_patchOpX {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (patchOpX L k β z f) :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf)

theorem continuous_patchQuadX {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (patchQuadX L k β z f) :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf).pow 2)

theorem continuous_patchQuadY {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (patchQuadY L k β z f) :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf).pow 2)

theorem continuous_patchShellMixedQuad {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (patchShellMixedQuad L k β z f) :=
  continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul
        ((continuous_regionGibbsResidual (overlapBlockLinks L k j) β
          (continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf)).pow 2)

theorem continuous_auxBlockHamiltonian {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (auxBlockHamiltonian L k β f) :=
  continuous_finsetSum _ fun i _ => continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf

/-- **Overlapping-Block Joint Patch-Shell Coercivity Predicate `(J)` (`20261220T172419Z-w-7ad3.md`)**:
For every continuous globally `SU(N)` gauge-invariant observable `f`, every grid center
`z ∈ BlockGrid4D k`, and every frozen exterior configuration `U` outside the `9,031`-block
radius-6 enlarged patch `R_z = patchShellLinks L k z`,
`θ · P_{R_z}(⟨f, Y_z f⟩)(U) ≤ P_{R_z}(‖X_z f‖² + (1/1000)⟨f, X_z f⟩ + (5922871/8682000)⟨f, Y_z H_{J_z} f⟩)(U)`. -/
def HasJointPatchShellCoercivity (N : ℕ) (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β θ : ℝ) : Prop :=
  ∀ (f : GaugeConfig N L → ℝ), Continuous f →
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U) →
    ∀ (z : BlockGrid4D k) (U : GaugeConfig N L),
      θ * regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z f) U ≤
        regionGibbsProject (patchShellLinks L k z) β
          (fun U' =>
            (patchOpX L k β z f U') ^ 2 +
              ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U

theorem HasJointPatchShellCoercivity.mono_theta {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂) (hJ : HasJointPatchShellCoercivity N L k β θ₂) :
    HasJointPatchShellCoercivity N L k β θ₁ := by
  intro f hf hfg z U
  refine le_trans ?_ (hJ f hf hfg z U)
  have hY_nn : 0 ≤ regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z f) U :=
    regionGibbsProject_nonneg _ β U fun v =>
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right hle hY_nn

/-- **Unconditional All-Torus 4D `SU(N)` Satisfiability Witness of `(J)` at `β = 0` (`θ = 1 / 4 > 57 / 1000`)**:
Under product Haar measure (`β = 0`), all overlapping block residuals `Q_i` commute, so every
cross-term `P_{R_z}((Q_i f)(Q_j f)) = P_{R_z}((Q_i Q_j f)²) ≥ 0` is conditionally non-negative and
`w_r² ≥ (1/4) y_r` proves `HasJointPatchShellCoercivity N L k 0 (1 / 4)` on every 4D torus `L` and
every block grid `k`. -/
private theorem wilsonExpectation_finsetSum_cont {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ι : Type*} (s : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, wilsonExpectation N L β (f i) := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => ∑ i ∈ s, f i U) U₀,
    regionGibbsProject_finsetSum Finset.univ β s f hf U₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact regionGibbsProject_univ_eq_wilsonExpectation β (f i) U₀

private theorem wilsonExpectation_nonneg_of_pointwise {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f : GaugeConfig N L → ℝ} (hnn : ∀ U : GaugeConfig N L, 0 ≤ f U) :
    0 ≤ wilsonExpectation N L β f := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β f U₀]
  exact regionGibbsProject_nonneg Finset.univ β U₀ fun v => hnn _

private theorem wilsonExpectation_mono_of_pointwise {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U : GaugeConfig N L, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β f U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β g U₀]
  exact regionGibbsProject_mono Finset.univ β hf hg U₀ fun v => hle _

/-- **Unconditional All-Torus 4D `SU(N)` Satisfiability Witness of `(J)` at `β = 0` (`θ = 1 / 4 > 57 / 1000`)**:
Under product Haar measure (`β = 0`), all overlapping block residuals `Q_i` commute, so every
cross-term `P_{R_z}((Q_i f)(Q_j f)) = P_{R_z}((Q_i Q_j f)²) ≥ 0` is conditionally non-negative and
`w_r² ≥ (1/4) y_r` proves `HasJointPatchShellCoercivity N L k 0 (1 / 4)` on every 4D torus `L` and
every block grid `k`. -/
theorem hasJointPatchShellCoercivity_zero_coupling (N : ℕ) (L k : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] :
    HasJointPatchShellCoercivity N L k 0 ((1 : ℝ) / 4) := by
  intro f hf _ z U
  set Rz := patchShellLinks L k z
  have hX_sq :
      (∑ i : BlockGrid4D k,
        (rad6WeightW (gridRangeDist (i - z))) ^ 2 *
          regionGibbsProject Rz 0
            (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) 0 f U') ^ 2) U) ≤
      regionGibbsProject Rz 0 (fun U' => (patchOpX L k 0 z f U') ^ 2) U := by
    have hexpand : (fun U' => (patchOpX L k 0 z f U') ^ 2) =
        fun U' => ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
          (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
            (regionGibbsResidual (overlapBlockLinks L k i) 0 f U' *
              regionGibbsResidual (overlapBlockLinks L k j) 0 f U') := by
      funext U'
      unfold patchOpX
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexpand, regionGibbsProject_finsetSum Rz 0 Finset.univ
      (fun i U' => ∑ j : BlockGrid4D k,
        (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
          (regionGibbsResidual (overlapBlockLinks L k i) 0 f U' *
            regionGibbsResidual (overlapBlockLinks L k j) 0 f U'))
      (fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_regionGibbsResidual _ 0 hf).mul
          (continuous_regionGibbsResidual _ 0 hf))) U]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [regionGibbsProject_finsetSum Rz 0 Finset.univ
      (fun j U' =>
        (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
          (regionGibbsResidual (overlapBlockLinks L k i) 0 f U' *
            regionGibbsResidual (overlapBlockLinks L k j) 0 f U'))
      (fun j _ => continuous_const.mul ((continuous_regionGibbsResidual _ 0 hf).mul
        (continuous_regionGibbsResidual _ 0 hf))) U]
    have hdiag :
        (rad6WeightW (gridRangeDist (i - z))) ^ 2 *
          regionGibbsProject Rz 0
            (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) 0 f U') ^ 2) U =
        regionGibbsProject Rz 0
          (fun U' =>
            (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (i - z))) *
              (regionGibbsResidual (overlapBlockLinks L k i) 0 f U' *
                regionGibbsResidual (overlapBlockLinks L k i) 0 f U')) U := by
      rw [regionGibbsProject_const_mul]
      simp_rw [← sq]
    rw [hdiag]
    refine Finset.single_le_sum
      (f := fun j => regionGibbsProject Rz 0
        (fun U' =>
          (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
            (regionGibbsResidual (overlapBlockLinks L k i) 0 f U' *
              regionGibbsResidual (overlapBlockLinks L k j) 0 f U')) U)
      (fun j _ => ?_) (Finset.mem_univ i)
    rw [regionGibbsProject_const_mul]
    by_cases hij_in : gridRangeDist (i - z) ≤ 5 ∧ gridRangeDist (j - z) ≤ 5
    · refine mul_nonneg (mul_nonneg (rad6WeightW_nonneg _) (rad6WeightW_nonneg _)) ?_
      have hBi : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
      have hBj : overlapBlockLinks L k j ⊆ Rz := subset_patchShellLinks (by omega)
      have hQ1 := regionGibbsProject_mul_residual_of_subset hBi 0 hf
        (continuous_regionGibbsResidual (overlapBlockLinks L k j) 0 hf) U
      rw [hQ1]
      have hcomm :
          (fun U' => regionGibbsResidual (overlapBlockLinks L k i) 0 f U' *
            regionGibbsResidual (overlapBlockLinks L k i) 0
              (regionGibbsResidual (overlapBlockLinks L k j) 0 f) U') =
          fun U' =>
            regionGibbsResidual (overlapBlockLinks L k j) 0
              (regionGibbsResidual (overlapBlockLinks L k i) 0 f) U' *
              regionGibbsResidual (overlapBlockLinks L k i) 0 f U' := by
        funext U'
        rw [regionGibbsResidual_zero_comm _ _ hf U', mul_comm]
      rw [hcomm,
        regionGibbsProject_mul_residual_of_subset hBj 0
          (continuous_regionGibbsResidual _ 0 hf)
          (continuous_regionGibbsResidual _ 0 hf) U]
      exact regionGibbsProject_nonneg Rz 0 U fun v => mul_self_nonneg _
    · by_cases hi5 : gridRangeDist (i - z) ≤ 5
      · have hj6 : 6 ≤ gridRangeDist (j - z) := by omega
        rw [rad6WeightW_eq_zero_of_ge_six hj6, mul_zero, zero_mul]
      · rw [rad6WeightW_eq_zero_of_ge_six (by omega), zero_mul, zero_mul]
  have hY_le_X2 :
      ((1 : ℝ) / 4) * regionGibbsProject Rz 0 (patchQuadY L k 0 z f) U ≤
        regionGibbsProject Rz 0 (fun U' => (patchOpX L k 0 z f U') ^ 2) U := by
    unfold patchQuadY
    rw [regionGibbsProject_finsetSum Rz 0 Finset.univ
      (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) 0 f U') ^ 2)
      (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ 0 hf).pow 2)) U,
      Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hX_sq
    rw [regionGibbsProject_const_mul, ← mul_assoc]
    have hQi_nn : 0 ≤ regionGibbsProject Rz 0
        (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) 0 f U') ^ 2) U :=
      regionGibbsProject_nonneg Rz 0 U fun v => sq_nonneg _
    exact mul_le_mul_of_nonneg_right
      (quarter_mul_rad6WeightY_le_sq_rad6WeightW (gridRangeDist (i - z))) hQi_nn
  have hextra_nn :
      0 ≤ regionGibbsProject Rz 0
        (fun U' =>
          ((1 : ℝ) / 1000) * patchQuadX L k 0 z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k 0 z f U') U := by
    refine regionGibbsProject_nonneg Rz 0 U fun v => add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (by split_ifs <;> [exact rad6WeightY_nonneg _; exact le_rfl]) (sq_nonneg _)))
  have hsplit_rhs :
      regionGibbsProject Rz 0
        (fun U' =>
          (patchOpX L k 0 z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k 0 z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k 0 z f U') U =
      regionGibbsProject Rz 0 (fun U' => (patchOpX L k 0 z f U') ^ 2) U +
        regionGibbsProject Rz 0
          (fun U' =>
            ((1 : ℝ) / 1000) * patchQuadX L k 0 z f U' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k 0 z f U') U := by
    have hassoc :
        (fun U' =>
          (patchOpX L k 0 z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k 0 z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k 0 z f U') =
        fun U' =>
          (patchOpX L k 0 z f U') ^ 2 +
            (((1 : ℝ) / 1000) * patchQuadX L k 0 z f U' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k 0 z f U') := by
      funext U'; ring
    rw [hassoc]
    exact regionGibbsProject_add Rz 0
      ((continuous_patchOpX L k 0 z hf).pow 2)
      ((continuous_const.mul (continuous_patchQuadX L k 0 z hf)).add
        (continuous_const.mul (continuous_patchShellMixedQuad L k 0 z hf))) U
  rw [hsplit_rhs]
  linarith

/-- **Global Auxiliary Spectral-Gap Theorem from Overlapping-Block Joint Patch-Shell Coercivity `(J)`**:
Whenever `∀ μ, 40 ≤ k μ`, `∀ μ, 5 ∣ k μ`, `∀ μ, 20 * k μ ≤ L μ`, and
`HasJointPatchShellCoercivity N L k β θ`, the global overlapping-block operator
`H = auxBlockHamiltonian L k β` satisfies
`jointPatchShellGap θ * 𝔼_β[f · H f] ≤ 𝔼_β[(H f)²]`
for every continuous globally `SU(N)` gauge-invariant observable `f : GaugeConfig N L → ℝ`
(giving `𝔼_β[(H f)²] ≥ (947339 / 534125884) 𝔼_β[f · H f]` at `θ = 57 / 1000`). -/
theorem auxBlockHamiltonian_sq_ge_of_jointPatchShell
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (hscale : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    {β θ : ℝ} (hJ : HasJointPatchShellCoercivity N L k β θ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (hfg : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), f (gaugeTransform γ U) = f U) :
    jointPatchShellGap θ *
        wilsonExpectation N L β (fun U => f U * auxBlockHamiltonian L k β f U) ≤
      wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β f U) ^ 2) := by
  classical
  let u : BlockGrid4D k → GaugeConfig N L → ℝ :=
    fun i => regionGibbsResidual (overlapBlockLinks L k i) β f
  have hu_cont : ∀ i : BlockGrid4D k, Continuous (u i) :=
    fun i => continuous_regionGibbsResidual _ β hf
  let IP (i j : BlockGrid4D k) : ℝ :=
    wilsonExpectation N L β (fun U => u i U * u j U)
  have hDir :
      wilsonExpectation N L β (fun U => f U * auxBlockHamiltonian L k β f U) =
        ∑ i : BlockGrid4D k, IP i i := by
    have hpt : (fun U => f U * auxBlockHamiltonian L k β f U) =
        fun U => ∑ i : BlockGrid4D k, u i U * f U := by
      funext U; unfold auxBlockHamiltonian; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hpt, wilsonExpectation_finsetSum_cont β Finset.univ
      (fun i U => u i U * f U) (fun i _ => (hu_cont i).mul hf)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact wilsonExpectation_mul_regionGibbsResidual (overlapBlockLinks L k i) β hf hf
  have hHsq :
      wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β f U) ^ 2) =
        ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k, IP i (i + d) := by
    have hpt : (fun U => (auxBlockHamiltonian L k β f U) ^ 2) =
        fun U => ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k, u i U * u j U := by
      funext U; unfold auxBlockHamiltonian; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hpt, wilsonExpectation_finsetSum_cont β Finset.univ
      (fun i U => ∑ j : BlockGrid4D k, u i U * u j U)
      (fun i _ => continuous_finsetSum _ fun j _ => (hu_cont i).mul (hu_cont j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wilsonExpectation_finsetSum_cont β Finset.univ
      (fun j U => u i U * u j U) (fun j _ => (hu_cont i).mul (hu_cont j))]
    exact (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun d => rfl).symm
  have hz5_nn :
      0 ≤ ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
        z5Kernel (gridSumMod5 hdvd d) * IP i (i + d) := by
    have hswap :
        (∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
          z5Kernel (gridSumMod5 hdvd d) * IP i (i + d)) =
        wilsonExpectation N L β
          (fun U => ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
            z5Kernel (gridSumMod5 hdvd d) * (u i U * u (i + d) U)) := by
      rw [wilsonExpectation_finsetSum_cont β Finset.univ
        (fun i U => ∑ d : BlockGrid4D k,
          z5Kernel (gridSumMod5 hdvd d) * (u i U * u (i + d) U))
        (fun i _ => continuous_finsetSum _ fun d _ =>
          continuous_const.mul ((hu_cont i).mul (hu_cont (i + d))))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectation_finsetSum_cont β Finset.univ
        (fun d U => z5Kernel (gridSumMod5 hdvd d) * (u i U * u (i + d) U))
        (fun d _ => continuous_const.mul ((hu_cont i).mul (hu_cont (i + d))))]
      refine Finset.sum_congr rfl fun d _ => (wilsonExpectation_const_mul _ _ _).symm
    rw [hswap]
    exact wilsonExpectation_nonneg_of_pointwise β fun U =>
      gridSumMod5_quadForm_nonneg hdvd (fun i => u i U)
  have hX_sum :
      (∑ z : BlockGrid4D k,
        wilsonExpectation N L β (fun U => (patchOpX L k β z f U) ^ 2)) =
      ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
        (∑ h : BlockGrid4D k,
          rad6WeightW (gridRangeDist h) * rad6WeightW (gridRangeDist (h + d))) *
          IP i (i + d) := by
    have hper_z : ∀ z : BlockGrid4D k,
        wilsonExpectation N L β (fun U => (patchOpX L k β z f U) ^ 2) =
        ∑ h₁ : BlockGrid4D k, ∑ d : BlockGrid4D k,
          (rad6WeightW (gridRangeDist h₁) * rad6WeightW (gridRangeDist (h₁ + d))) *
            IP (z + h₁) (z + h₁ + d) := by
      intro z
      have hpt : (fun U => (patchOpX L k β z f U) ^ 2) =
          fun U => ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
            (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
              (u i U * u j U) := by
        funext U; unfold patchOpX; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpt, wilsonExpectation_finsetSum_cont β Finset.univ
        (fun i U => ∑ j : BlockGrid4D k,
          (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
            (u i U * u j U))
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((hu_cont i).mul (hu_cont j)))]
      have h1 :
          (∑ i : BlockGrid4D k,
            wilsonExpectation N L β
              (fun U => ∑ j : BlockGrid4D k,
                (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
                  (u i U * u j U))) =
          ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
            (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
              IP i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [wilsonExpectation_finsetSum_cont β Finset.univ
          (fun j U => (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
            (u i U * u j U))
          (fun j _ => continuous_const.mul ((hu_cont i).mul (hu_cont j)))]
        refine Finset.sum_congr rfl fun j _ => wilsonExpectation_const_mul _ _ _
      rw [h1]
      refine (Fintype.sum_equiv (Equiv.addLeft z) _ _ fun h₁ => ?_).symm
      change (∑ d : BlockGrid4D k,
          (rad6WeightW (gridRangeDist h₁) * rad6WeightW (gridRangeDist (h₁ + d))) *
            IP (z + h₁) (z + h₁ + d)) =
        ∑ j : BlockGrid4D k,
          (rad6WeightW (gridRangeDist (z + h₁ - z)) * rad6WeightW (gridRangeDist (j - z))) *
            IP (z + h₁) j
      have hs1 : z + h₁ - z = h₁ := add_sub_cancel_left z h₁
      rw [hs1]
      refine Fintype.sum_equiv (Equiv.addLeft (z + h₁)) _ _ fun d => ?_
      change (rad6WeightW (gridRangeDist h₁) * rad6WeightW (gridRangeDist (h₁ + d))) *
          IP (z + h₁) (z + h₁ + d) =
        (rad6WeightW (gridRangeDist h₁) * rad6WeightW (gridRangeDist (z + h₁ + d - z))) *
          IP (z + h₁) (z + h₁ + d)
      have hs2 : z + h₁ + d - z = h₁ + d := by abel
      rw [hs2]
    simp_rw [hper_z]
    rw [Finset.sum_comm]
    have hstep1 :
        (∑ h₁ : BlockGrid4D k, ∑ z : BlockGrid4D k, ∑ d : BlockGrid4D k,
          (rad6WeightW (gridRangeDist h₁) * rad6WeightW (gridRangeDist (h₁ + d))) *
            IP (z + h₁) (z + h₁ + d)) =
        ∑ h₁ : BlockGrid4D k, ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
          (rad6WeightW (gridRangeDist h₁) * rad6WeightW (gridRangeDist (h₁ + d))) *
            IP i (i + d) := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      exact Fintype.sum_equiv (Equiv.addRight h₁) _ _ fun z => rfl
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_mul]
  have hQuadX_sum :
      (∑ z : BlockGrid4D k,
        wilsonExpectation N L β (patchQuadX L k β z f)) =
      ((5791 : ℝ) / 10) * ∑ i : BlockGrid4D k, IP i i := by
    have hper : ∀ z : BlockGrid4D k,
        wilsonExpectation N L β (patchQuadX L k β z f) =
        ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * IP i i := by
      intro z
      unfold patchQuadX
      rw [wilsonExpectation_finsetSum_cont β Finset.univ
        (fun i U => rad6WeightW (gridRangeDist (i - z)) * (u i U) ^ 2)
        (fun i _ => continuous_const.mul ((hu_cont i).pow 2))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectation_const_mul]
      simp_rw [sq]; rfl
    simp_rw [hper]
    rw [Finset.sum_comm]
    have h2 :
        (∑ i : BlockGrid4D k, ∑ z : BlockGrid4D k,
          rad6WeightW (gridRangeDist (i - z)) * IP i i) =
        ∑ i : BlockGrid4D k, ((5791 : ℝ) / 10) * IP i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have heqv : (∑ z : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) =
          ∑ h : BlockGrid4D k, rad6WeightW (gridRangeDist h) :=
        Fintype.sum_equiv (Equiv.subLeft i) _ _ fun z => rfl
      rw [heqv, sum_rad6WeightW_eq hk]
    rw [h2, ← Finset.mul_sum]
  have hQuadY_sum :
      (∑ z : BlockGrid4D k,
        wilsonExpectation N L β (patchQuadY L k β z f)) =
      ((28663 : ℝ) / 100) * ∑ i : BlockGrid4D k, IP i i := by
    have hper : ∀ z : BlockGrid4D k,
        wilsonExpectation N L β (patchQuadY L k β z f) =
        ∑ i : BlockGrid4D k, rad6WeightY (gridRangeDist (i - z)) * IP i i := by
      intro z
      unfold patchQuadY
      rw [wilsonExpectation_finsetSum_cont β Finset.univ
        (fun i U => rad6WeightY (gridRangeDist (i - z)) * (u i U) ^ 2)
        (fun i _ => continuous_const.mul ((hu_cont i).pow 2))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectation_const_mul]
      simp_rw [sq]; rfl
    simp_rw [hper]
    rw [Finset.sum_comm]
    have h2 :
        (∑ i : BlockGrid4D k, ∑ z : BlockGrid4D k,
          rad6WeightY (gridRangeDist (i - z)) * IP i i) =
        ∑ i : BlockGrid4D k, ((28663 : ℝ) / 100) * IP i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have heqv : (∑ z : BlockGrid4D k, rad6WeightY (gridRangeDist (i - z))) =
          ∑ h : BlockGrid4D k, rad6WeightY (gridRangeDist h) :=
        Fintype.sum_equiv (Equiv.subLeft i) _ _ fun z => rfl
      rw [heqv, sum_rad6WeightY_eq hk]
    rw [h2, ← Finset.mul_sum]
  have hcomm_IP : ∀ (i d : BlockGrid4D k), 2 ≤ gridRangeDist d →
      IP i (i + d) =
        wilsonExpectation N L β
          (fun U =>
            (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2) := by
    intro i d hd2
    have hdist_ij : 2 ≤ gridRangeDist (i - (i + d)) := by
      have hsub : i - (i + d) = -d := by abel
      rw [hsub, gridRangeDist_neg]; exact hd2
    have hdisj := arePlaquetteDisjoint_overlapBlockLinks_of_two_le hscale hdist_ij
    dsimp only [IP]
    rw [wilsonExpectation_mul_regionGibbsResidual (overlapBlockLinks L k i) β hf (hu_cont (i + d))]
    have hpt : (fun U => u i U * regionGibbsResidual (overlapBlockLinks L k i) β (u (i + d)) U) =
        fun U => regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U * u i U := by
      funext U
      rw [regionGibbsResidual_comm_of_plaquetteDisjoint hdisj β hf U, mul_comm]
    rw [hpt,
      wilsonExpectation_mul_regionGibbsResidual (overlapBlockLinks L k (i + d)) β
        (hu_cont i) (hu_cont i)]
    simp_rw [sq]
  have hMixed_sum :
      (∑ z : BlockGrid4D k,
        wilsonExpectation N L β (patchShellMixedQuad L k β z f)) =
      ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
        (∑ h : BlockGrid4D k,
          if gridRangeDist (h + d) = 6 then rad6WeightY (gridRangeDist h) else 0) *
        wilsonExpectation N L β
          (fun U =>
            (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2) := by
    have hper : ∀ z : BlockGrid4D k,
        wilsonExpectation N L β (patchShellMixedQuad L k β z f) =
        ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
          (if gridRangeDist ((i - z) + d) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
          wilsonExpectation N L β
            (fun U =>
              (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2) := by
      intro z
      unfold patchShellMixedQuad
      rw [wilsonExpectation_finsetSum_cont β Finset.univ
        (fun i U => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β (u i) U) ^ 2)
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_regionGibbsResidual _ β (hu_cont i)).pow 2))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectation_finsetSum_cont β Finset.univ
        (fun j U =>
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β (u i) U) ^ 2)
        (fun j _ => continuous_const.mul ((continuous_regionGibbsResidual _ β (hu_cont i)).pow 2))]
      refine (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun d => ?_).symm
      change (if gridRangeDist ((i - z) + d) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
          wilsonExpectation N L β
            (fun U => (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2) =
        wilsonExpectation N L β
          (fun U =>
            (if gridRangeDist (i + d - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2)
      have hs : i + d - z = i - z + d := by abel
      rw [hs, wilsonExpectation_const_mul]
    simp_rw [hper]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun z => rfl
  -- Note that whenever gridRangeDist d <= 1, the shell indicator (h + d) = 6 with y(h) > 0 vanishes!
  have hMixed_le_rem :
      ((5922871 : ℝ) / 8682000) *
        (∑ z : BlockGrid4D k, wilsonExpectation N L β (patchShellMixedQuad L k β z f)) ≤
      rad6ConstW * ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
        rad6DistCost hdvd d * IP i (i + d) +
      rad6ConstW * rad6ConstD * ∑ i : BlockGrid4D k, IP i i := by
    rw [hMixed_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    have h0_split :
        rad6ConstW * ∑ d : BlockGrid4D k, rad6DistCost hdvd d * IP i (i + d) +
          rad6ConstW * rad6ConstD * IP i i =
        ∑ d : BlockGrid4D k,
          (if d = 0 then (0 : ℝ) else rad6ConstW * rad6DistCost hdvd d * IP i (i + d)) := by
      rw [Finset.mul_sum]
      have hsingle : rad6ConstW * rad6ConstD * IP i i =
          ∑ d : BlockGrid4D k, (if d = 0 then rad6ConstW * rad6ConstD * IP i i else 0) := by
        simp
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd0 : d = 0
      · subst hd0
        simp only [↓reduceIte, add_zero, rad6DistCost_zero hk hdvd]
        ring
      · simp [hd0]; ring
    rw [h0_split]
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases hd0 : d = 0
    · subst hd0
      have hE0 : (∑ h : BlockGrid4D k,
          if gridRangeDist h = 6 then rad6WeightY (gridRangeDist h) else 0) = 0 := by
        refine Finset.sum_eq_zero fun h _ => ?_
        split_ifs with hh6
        · exact rad6WeightY_eq_zero_of_ge_five (by omega)
        · rfl
      simp only [add_zero, ↓reduceIte, hE0, zero_mul, mul_zero, le_rfl]
    · simp only [hd0, ↓reduceIte]
      by_cases hd1 : gridRangeDist d = 1
      · have hE1 : (∑ h : BlockGrid4D k,
            if gridRangeDist (h + d) = 6 then rad6WeightY (gridRangeDist h) else 0) = 0 := by
          refine Finset.sum_eq_zero fun h _ => ?_
          split_ifs with hhd6
          · have htri := gridRangeDist_add_le h d
            exact rad6WeightY_eq_zero_of_ge_five (by omega)
          · rfl
        rw [hE1, rad6DistCost_eq_zero_of_one hk hdvd hd1]
        simp
      · have hd0_ne : gridRangeDist d ≠ 0 := fun h => hd0 ((gridRangeDist_eq_zero_iff d).mp h)
        have hd2 : 2 ≤ gridRangeDist d := by omega
        rcases rad6DistCost_nonneg_and_mixedShell_le_of_two_le hk hdvd hd2 with ⟨_, hEd⟩
        rw [hcomm_IP i d hd2]
        have hQ_nn : 0 ≤ wilsonExpectation N L β
            (fun U =>
              (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2) :=
          wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _
        have hLinv : ((5922871 : ℝ) / 8682000) * (rad6ConstL * rad6ConstW * rad6DistCost hdvd d) =
            rad6ConstW * rad6DistCost hdvd d := by
          unfold rad6ConstL; ring
        calc
          ((5922871 : ℝ) / 8682000) *
              ((∑ h : BlockGrid4D k,
                if gridRangeDist (h + d) = 6 then rad6WeightY (gridRangeDist h) else 0) *
                wilsonExpectation N L β
                  (fun U =>
                    (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2))
              = (((5922871 : ℝ) / 8682000) *
                  (∑ h : BlockGrid4D k,
                    if gridRangeDist (h + d) = 6 then rad6WeightY (gridRangeDist h) else 0)) *
                wilsonExpectation N L β
                  (fun U =>
                    (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2) := by
                ring
          _ ≤ (((5922871 : ℝ) / 8682000) * (rad6ConstL * rad6ConstW * rad6DistCost hdvd d)) *
                wilsonExpectation N L β
                  (fun U =>
                    (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hEd (by norm_num)) hQ_nn
          _ = rad6ConstW * rad6DistCost hdvd d *
                wilsonExpectation N L β
                  (fun U =>
                    (regionGibbsResidual (overlapBlockLinks L k (i + d)) β (u i) U) ^ 2) := by
                rw [hLinv]
  -- Integrate `(J)` over `U` and sum over `z : BlockGrid4D k`
  have hJ_int :
      θ * ((28663 : ℝ) / 100) * (∑ i : BlockGrid4D k, IP i i) ≤
        (∑ z : BlockGrid4D k,
          wilsonExpectation N L β (fun U => (patchOpX L k β z f U) ^ 2)) +
        ((1 : ℝ) / 1000) * ((5791 : ℝ) / 10) * (∑ i : BlockGrid4D k, IP i i) +
        ((5922871 : ℝ) / 8682000) *
          (∑ z : BlockGrid4D k, wilsonExpectation N L β (patchShellMixedQuad L k β z f)) := by
    have hsum_z :
        (∑ z : BlockGrid4D k,
          θ * wilsonExpectation N L β (patchQuadY L k β z f)) ≤
        ∑ z : BlockGrid4D k,
          (wilsonExpectation N L β (fun U => (patchOpX L k β z f U) ^ 2) +
            ((1 : ℝ) / 1000) * wilsonExpectation N L β (patchQuadX L k β z f) +
            ((5922871 : ℝ) / 8682000) *
              wilsonExpectation N L β (patchShellMixedQuad L k β z f)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      set Rz := patchShellLinks L k z
      have hLHS_z :
          θ * wilsonExpectation N L β (patchQuadY L k β z f) =
          wilsonExpectation N L β
            (fun U => θ * regionGibbsProject Rz β (patchQuadY L k β z f) U) := by
        rw [wilsonExpectation_const_mul,
          wilsonExpectation_regionGibbsProject Rz β (continuous_patchQuadY L k β z hf)]
      let rhsFn : GaugeConfig N L → ℝ := fun U' =>
        (patchOpX L k β z f U') ^ 2 +
          ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
          ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U'
      have hrhs_cont : Continuous rhsFn :=
        (((continuous_patchOpX L k β z hf).pow 2).add
          (continuous_const.mul (continuous_patchQuadX L k β z hf))).add
          (continuous_const.mul (continuous_patchShellMixedQuad L k β z hf))
      have hRHS_z :
          wilsonExpectation N L β (regionGibbsProject Rz β rhsFn) =
          wilsonExpectation N L β (fun U => (patchOpX L k β z f U) ^ 2) +
            ((1 : ℝ) / 1000) * wilsonExpectation N L β (patchQuadX L k β z f) +
            ((5922871 : ℝ) / 8682000) *
              wilsonExpectation N L β (patchShellMixedQuad L k β z f) := by
        rw [wilsonExpectation_regionGibbsProject Rz β hrhs_cont]
        dsimp only [rhsFn]
        rw [wilsonExpectation_add β
            (f := fun U' => (patchOpX L k β z f U') ^ 2 +
              ((1 : ℝ) / 1000) * patchQuadX L k β z f U')
            (g := fun U' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U')
            (((continuous_patchOpX L k β z hf).pow 2).add
              (continuous_const.mul (continuous_patchQuadX L k β z hf)))
            (continuous_const.mul (continuous_patchShellMixedQuad L k β z hf)),
          wilsonExpectation_add β
            (f := fun U' => (patchOpX L k β z f U') ^ 2)
            (g := fun U' => ((1 : ℝ) / 1000) * patchQuadX L k β z f U')
            ((continuous_patchOpX L k β z hf).pow 2)
            (continuous_const.mul (continuous_patchQuadX L k β z hf)),
          wilsonExpectation_const_mul, wilsonExpectation_const_mul]
      rw [hLHS_z, ← hRHS_z]
      exact wilsonExpectation_mono_of_pointwise β
        (continuous_const.mul
          (continuous_regionGibbsProject Rz β (continuous_patchQuadY L k β z hf)))
        (continuous_regionGibbsProject Rz β hrhs_cont)
        (hJ f hf hfg z)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_z
    rw [hQuadY_sum, hQuadX_sum] at hsum_z
    linarith
  -- Combine `hJ_int`, `hX_sum`, `hMixed_le_rem`, and `hz5_nn` with the positive-square identity!
  have hpos_sq_id :
      (∑ z : BlockGrid4D k,
        wilsonExpectation N L β (fun U => (patchOpX L k β z f U) ^ 2)) +
      rad6ConstW * ∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
        rad6DistCost hdvd d * IP i (i + d) =
      rad6ConstW * rad6ConstS *
        (∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k, IP i (i + d)) -
      rad6ConstW * rad6ConstLam *
        (∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
          z5Kernel (gridSumMod5 hdvd d) * IP i (i + d)) := by
    rw [hX_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun d _ => ?_
    unfold rad6DistCost
    have hW_ne : rad6ConstW ≠ 0 := by unfold rad6ConstW; norm_num
    field_simp [hW_ne]
    ring
  have hWLam_nn : 0 ≤ rad6ConstW * rad6ConstLam := by
    unfold rad6ConstW rad6ConstLam; norm_num
  have hmain_scaled :
      θ * ((28663 : ℝ) / 100) * (∑ i : BlockGrid4D k, IP i i) ≤
        rad6ConstW * rad6ConstS *
          (∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k, IP i (i + d)) +
        (rad6ConstW * rad6ConstD + ((1 : ℝ) / 1000) * ((5791 : ℝ) / 10)) *
          (∑ i : BlockGrid4D k, IP i i) := by
    have hz5_drop : 0 ≤ (rad6ConstW * rad6ConstLam) *
        (∑ i : BlockGrid4D k, ∑ d : BlockGrid4D k,
          z5Kernel (gridSumMod5 hdvd d) * IP i (i + d)) :=
      mul_nonneg hWLam_nn hz5_nn
    linarith [hJ_int, hMixed_le_rem, hpos_sq_id, hz5_drop]
  rw [hDir, hHsq]
  unfold rad6ConstW rad6ConstD rad6ConstS at hmain_scaled
  unfold jointPatchShellGap rad6ConstD0 rad6ConstB rad6ConstS
  linarith

theorem rad6ConstD0_eq :
    (rad6ConstD + ((1 : ℝ) / 1000) * rad6ConstA) / rad6ConstB = rad6ConstD0 := by
  unfold rad6ConstD rad6ConstA rad6ConstB rad6ConstD0
  norm_num


/-! ## Section 4: Finite-Volume Spectral-Gap Bootstrap and 30-Neighbor Detectability Contraction -/

/-- Two-collar contraction factor `q(θ) = (1 + γ(θ) / 900)^{-1/2}` from the 30-neighbor
arbitrary-order detectability sweep. -/
noncomputable def jointPatchShellCollarContraction (θ : ℝ) : ℝ :=
  Real.sqrt ((1 : ℝ) / (1 + jointPatchShellGap θ / 900))

/-- Exact universal two-collar contraction factor
`q_J = √(480713295600 / 480714242939) ≈ 0.999999014654 < 1` at the radius-6 target `θ = 57 / 1000`. -/
noncomputable def jointPatchShellTargetContraction : ℝ :=
  Real.sqrt ((480713295600 : ℝ) / 480714242939)

theorem jointPatchShellCollarContraction_target_eq :
    jointPatchShellCollarContraction ((57 : ℝ) / 1000) = jointPatchShellTargetContraction := by
  unfold jointPatchShellCollarContraction jointPatchShellTargetContraction
  rw [jointPatchShellGap_target_eq]
  congr 1
  norm_num

theorem jointPatchShellCollarContraction_pos_and_lt_one {θ : ℝ}
    (hγ : 0 < jointPatchShellGap θ) :
    0 < jointPatchShellCollarContraction θ ∧ jointPatchShellCollarContraction θ < 1 := by
  unfold jointPatchShellCollarContraction
  have hden_gt1 : 1 < 1 + jointPatchShellGap θ / 900 := by linarith
  have hpos : 0 < (1 : ℝ) / (1 + jointPatchShellGap θ / 900) := by positivity
  have hlt1 : (1 : ℝ) / (1 + jointPatchShellGap θ / 900) < 1 :=
    (div_lt_one (by linarith)).mpr hden_gt1
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (le_of_lt hpos) hlt1

theorem jointPatchShellTargetContraction_pos_and_lt_one :
    0 < jointPatchShellTargetContraction ∧ jointPatchShellTargetContraction < 1 := by
  rw [← jointPatchShellCollarContraction_target_eq]
  exact jointPatchShellCollarContraction_pos_and_lt_one jointPatchShellGap_target_pos

/-- General Cauchy–Schwarz inequality for `wilsonExpectation N L β`. -/
private theorem wilsonExpectation_mul_sq_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (wilsonExpectation N L β (fun U => f U * g U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => (f U) ^ 2) *
        wilsonExpectation N L β (fun U => (g U) ^ 2) := by
  have ha : 0 ≤ wilsonExpectation N L β (fun U => (f U) ^ 2) :=
    wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _
  have hquad : ∀ x y : ℝ,
      0 ≤ x ^ 2 * wilsonExpectation N L β (fun U => (f U) ^ 2) +
        2 * x * y * wilsonExpectation N L β (fun U => f U * g U) +
        y ^ 2 * wilsonExpectation N L β (fun U => (g U) ^ 2) := by
    intro x y
    have hpt : (fun U => (x * f U + y * g U) ^ 2) =
        fun U => (x ^ 2 * (f U) ^ 2 + (2 * x * y) * (f U * g U)) + y ^ 2 * (g U) ^ 2 := by
      funext U; ring
    have hnn : 0 ≤ wilsonExpectation N L β (fun U => (x * f U + y * g U) ^ 2) :=
      wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => x ^ 2 * (f U) ^ 2 + (2 * x * y) * (f U * g U))
        (g := fun U => y ^ 2 * (g U) ^ 2)
        ((continuous_const.mul (hf.pow 2)).add (continuous_const.mul (hf.mul hg)))
        (continuous_const.mul (hg.pow 2)),
      wilsonExpectation_add β
        (f := fun U => x ^ 2 * (f U) ^ 2)
        (g := fun U => (2 * x * y) * (f U * g U))
        (continuous_const.mul (hf.pow 2)) (continuous_const.mul (hf.mul hg)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hnn
    linarith
  by_cases ha0 : wilsonExpectation N L β (fun U => (f U) ^ 2) = 0
  · by_cases hb0 : wilsonExpectation N L β (fun U => f U * g U) = 0
    · simp [ha0, hb0]
    · set b := wilsonExpectation N L β (fun U => f U * g U)
      set c := wilsonExpectation N L β (fun U => (g U) ^ 2)
      have hq := hquad (-((c + 1) / (2 * b))) 1
      rw [ha0] at hq
      have hlin : 2 * (-((c + 1) / (2 * b))) * 1 * b = -(c + 1) := by field_simp [hb0]
      linarith
  · have ha_pos : 0 < wilsonExpectation N L β (fun U => (f U) ^ 2) :=
      lt_of_le_of_ne ha (Ne.symm ha0)
    set a := wilsonExpectation N L β (fun U => (f U) ^ 2)
    set b := wilsonExpectation N L β (fun U => f U * g U)
    set c := wilsonExpectation N L β (fun U => (g U) ^ 2)
    have hq := hquad (-b) a
    have hfac : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
    rw [hfac] at hq
    linarith [nonneg_of_mul_nonneg_right hq ha_pos]

/-! ### Qualitative Finite-Volume Positivity of `auxBlockHamiltonian` via 100% Coverage & Boltzmann Ratio -/

private noncomputable def linkSweepZero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    List (Link4D L) → (GaugeConfig N L → ℝ) → GaugeConfig N L → ℝ
  | [], w => w
  | e :: es, w => linkSweepZero es (regionGibbsProject ({e} : Finset (Link4D L)) 0 w)

private theorem continuous_linkSweepZero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es : List (Link4D L)) :
    ∀ {w : GaugeConfig N L → ℝ}, Continuous w → Continuous (linkSweepZero es w) := by
  induction es with
  | nil => intro w hw; exact hw
  | cons e es ih =>
      intro w hw
      exact ih (continuous_regionGibbsProject ({e}) 0 hw)

private theorem linkSweepZero_eq_project_toFinset {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es : List (Link4D L)) :
    ∀ {w : GaugeConfig N L → ℝ}, Continuous w →
      linkSweepZero es w = regionGibbsProject es.toFinset 0 w := by
  induction es with
  | nil =>
      intro w _
      funext U
      simp only [linkSweepZero, List.toFinset_nil]
      unfold regionGibbsProject
      simp only [boltzmannWeight_zero_eq_one, regionGibbsDenom_zero_eq_one, mul_one, div_one]
      have hsp : ∀ v : RegionSub (∅ : Finset (Link4D L)) → SUN N,
          spliceRegionCfg (∅ : Finset (Link4D L)) U v = U := by
        intro v; funext e; simp [spliceRegionCfg]
      simp_rw [hsp]
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  | cons e es ih =>
      intro w hw
      rw [linkSweepZero, ih (continuous_regionGibbsProject _ 0 hw)]
      funext U
      rw [regionGibbsProject_zero_eq_union es.toFinset ({e}) hw U]
      congr 2
      ext x
      simp

private theorem productHaar_efronStein_list_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (es : List (Link4D L)) :
    ∀ {w : GaugeConfig N L → ℝ}, Continuous w →
      wilsonExpectation N L 0 (fun U => (w U - linkSweepZero es w U) ^ 2) ≤
        (es.map fun e =>
          wilsonExpectation N L 0
            (fun U => (regionGibbsResidual ({e} : Finset (Link4D L)) 0 w U) ^ 2)).sum := by
  induction es with
  | nil =>
      intro w _
      simp only [linkSweepZero, sub_self, zero_pow (by decide : 2 ≠ 0), List.map_nil,
        List.sum_nil]
      have h0 : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 := by funext _; ring
      rw [h0, wilsonExpectation_const_mul, zero_mul]
  | cons e es ih =>
      intro w hw
      set Se : Finset (Link4D L) := {e}
      set w' := regionGibbsProject Se 0 w
      have hw'_cont : Continuous w' := continuous_regionGibbsProject Se 0 hw
      have hsw_comm : linkSweepZero es w' = regionGibbsProject Se 0 (linkSweepZero es w) := by
        rw [linkSweepZero_eq_project_toFinset es hw'_cont,
          linkSweepZero_eq_project_toFinset es hw]
        funext U
        exact (regionGibbsProject_zero_comm Se es.toFinset hw U).symm
      have horth :
          wilsonExpectation N L 0
            (fun U => regionGibbsResidual Se 0 w U * (w' U - linkSweepZero es w' U)) = 0 := by
        have hdiff_eq : ∀ U, w' U - linkSweepZero es w' U =
            regionGibbsProject Se 0 (fun U' => w U' - linkSweepZero es w U') U := by
          intro U
          rw [hsw_comm, regionGibbsProject_sub Se 0 hw (continuous_linkSweepZero es hw) U]
        simp_rw [hdiff_eq]
        rw [
          wilsonExpectation_mul_regionGibbsResidual Se 0
            (f := w) (g := regionGibbsProject Se 0 (fun U' => w U' - linkSweepZero es w U'))
            hw (continuous_regionGibbsProject Se 0 (hw.sub (continuous_linkSweepZero es hw)))]
        simp_rw [regionGibbsResidual_project_eq_zero, mul_zero]
        have h0 : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 := by funext _; ring
        rw [h0, wilsonExpectation_const_mul, zero_mul]
      have hexp :
          (fun U => (w U - linkSweepZero (e :: es) w U) ^ 2) =
          fun U =>
            ((regionGibbsResidual Se 0 w U) ^ 2 + (w' U - linkSweepZero es w' U) ^ 2) +
              2 * (regionGibbsResidual Se 0 w U * (w' U - linkSweepZero es w' U)) := by
        funext U
        change (w U - linkSweepZero es w' U) ^ 2 = _
        unfold regionGibbsResidual
        dsimp only [w']
        ring
      have hQ_cont : Continuous (regionGibbsResidual Se 0 w) :=
        continuous_regionGibbsResidual Se 0 hw
      have hD_cont : Continuous (fun U => w' U - linkSweepZero es w' U) :=
        hw'_cont.sub (continuous_linkSweepZero es hw'_cont)
      rw [hexp,
        wilsonExpectation_add 0
          (f := fun U => (regionGibbsResidual Se 0 w U) ^ 2 + (w' U - linkSweepZero es w' U) ^ 2)
          (g := fun U => 2 * (regionGibbsResidual Se 0 w U * (w' U - linkSweepZero es w' U)))
          ((hQ_cont.pow 2).add (hD_cont.pow 2)) (continuous_const.mul (hQ_cont.mul hD_cont)),
        wilsonExpectation_add 0
          (f := fun U => (regionGibbsResidual Se 0 w U) ^ 2)
          (g := fun U => (w' U - linkSweepZero es w' U) ^ 2)
          (hQ_cont.pow 2) (hD_cont.pow 2),
        wilsonExpectation_const_mul, horth, mul_zero, add_zero,
        List.map_cons, List.sum_cons]
      refine add_le_add le_rfl (le_trans (ih hw'_cont) ?_)
      -- Bound each `‖Q_{e'} w'‖_0^2 = ‖P_e (Q_{e'} w)‖_0^2 ≤ ‖Q_{e'} w‖_0^2`
      have hlist_mono : ∀ xs : List (Link4D L),
          (xs.map fun e' =>
            wilsonExpectation N L 0
              (fun U => (regionGibbsResidual ({e'}) 0 w' U) ^ 2)).sum ≤
          (xs.map fun e' =>
            wilsonExpectation N L 0
              (fun U => (regionGibbsResidual ({e'}) 0 w U) ^ 2)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons e' xs ih_xs =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add ?_ ih_xs
            have hcomm_e :
                regionGibbsResidual ({e'}) 0 w' =
                  regionGibbsProject Se 0 (regionGibbsResidual ({e'}) 0 w) := by
              funext U
              dsimp only [w']
              unfold regionGibbsResidual
              rw [regionGibbsProject_sub Se 0 hw (continuous_regionGibbsProject ({e'}) 0 hw) U,
                regionGibbsProject_zero_comm ({e'}) Se hw U]
            rw [hcomm_e]
            have hpyth := wilsonExpectation_sq_eq_regionGibbs_pythagoras Se 0
              (continuous_regionGibbsResidual ({e'}) 0 hw)
            have hres_nn : 0 ≤ wilsonExpectation N L 0
                (fun U =>
                  (regionGibbsResidual Se 0 (regionGibbsResidual ({e'}) 0 w) U) ^ 2) :=
              wilsonExpectation_nonneg_of_pointwise 0 fun _ => sq_nonneg _
            linarith
      exact hlist_mono es

/-- Finite-volume qualitative positivity floor (`ε₀ > 0`) for `auxBlockHamiltonian L k β` on
mean-zero continuous observables, derived from 100% link coverage (`exists_mem_overlapBlockLinks`),
product-Haar Efron–Stein tensorization, and bounded Boltzmann density ratio `e^{± 2 |β| |Plaq|}`. -/
private theorem exists_pos_dirichlet_floor_auxBlockHamiltonian
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] (β : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (w : GaugeConfig N L → ℝ), Continuous w →
        wilsonExpectation N L β w = 0 →
        ε₀ * wilsonExpectation N L β (fun U => (w U) ^ 2) ≤
          wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U) := by
  classical
  set K : ℝ := |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))
  have hact_abs : ∀ U : GaugeConfig N L, |wilsonAction β U| ≤ K := by
    intro U
    unfold wilsonAction
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc
      |∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))|
          ≤ ∑ p : Plaquette4D L, |1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases hN0 : N = 0
            · subst hN0; norm_num
            · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
              have habs : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
                rw [abs_div, abs_of_pos hNr, div_le_one hNr]
                exact abs_re_trace_le_dim_of_mem_unitaryGroup
                  ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
              linarith [(abs_le.mp habs).1, (abs_le.mp habs).2,
                abs_sub (1 : ℝ) (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))]
      _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by simp [mul_comm (2 : ℝ)]
  have hbw_lo : ∀ U : GaugeConfig N L, Real.exp (-K) ≤ boltzmannWeight β U := fun U => by
    unfold boltzmannWeight
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hact_abs U)).2])
  have hbw_hi : ∀ U : GaugeConfig N L, boltzmannWeight β U ≤ Real.exp K := fun U => by
    unfold boltzmannWeight
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hact_abs U)).1])
  have hZ_lo : Real.exp (-K) ≤ partitionFunction N L β := by
    have hc_int : ∫ _U : GaugeConfig N L, Real.exp (-K) ∂(configHaar N L) = Real.exp (-K) := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    exact integral_mono (integrable_const _)
      ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hbw_lo
  have hZ_hi : partitionFunction N L β ≤ Real.exp K := by
    have hc_int : ∫ _U : GaugeConfig N L, Real.exp K ∂(configHaar N L) = Real.exp K := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    exact integral_mono
      ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (integrable_const _) hbw_hi
  have hZ0 : partitionFunction N L 0 = 1 := by
    unfold partitionFunction
    simp [boltzmannWeight_zero_eq_one, Measure.real, measure_univ]
  have hexp_cmp_hi : ∀ {g : GaugeConfig N L → ℝ}, Continuous g → (∀ U, 0 ≤ g U) →
      wilsonExpectation N L β g ≤ Real.exp (2 * K) * wilsonExpectation N L 0 g := by
    intro g hg hgnn
    unfold wilsonExpectation
    rw [hZ0, div_one]
    simp_rw [boltzmannWeight_zero_eq_one, mul_one]
    have hint_le :
        (∫ U, g U * boltzmannWeight β U ∂(configHaar N L)) ≤
          Real.exp K * ∫ U, g U ∂(configHaar N L) := by
      rw [← integral_const_mul]
      refine integral_mono
        ((hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul hg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => ?_
      calc g U * boltzmannWeight β U ≤ g U * Real.exp K :=
            mul_le_mul_of_nonneg_left (hbw_hi U) (hgnn U)
        _ = Real.exp K * g U := mul_comm _ _
    have hdiv_le :
        (∫ U, g U * boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β ≤
          (Real.exp K * ∫ U, g U ∂(configHaar N L)) / Real.exp (-K) := by
      have hnum_nn : 0 ≤ Real.exp K * ∫ U, g U ∂(configHaar N L) :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) (integral_nonneg hgnn)
      exact le_trans
        (div_le_div_of_nonneg_right hint_le (le_of_lt (partitionFunction_pos N L β)))
        (div_le_div_of_nonneg_left hnum_nn (Real.exp_pos _) hZ_lo)
    have hexp2 : (Real.exp K * ∫ U, g U ∂(configHaar N L)) / Real.exp (-K) =
        Real.exp (2 * K) * ∫ U, g U ∂(configHaar N L) := by
      rw [div_eq_mul_inv, ← Real.exp_neg (-K), neg_neg]
      have hK2 : Real.exp (2 * K) = Real.exp K * Real.exp K := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hK2]; ring
    linarith
  have hexp_cmp_lo : ∀ {g : GaugeConfig N L → ℝ}, Continuous g → (∀ U, 0 ≤ g U) →
      wilsonExpectation N L 0 g ≤ Real.exp (2 * K) * wilsonExpectation N L β g := by
    intro g hg hgnn
    unfold wilsonExpectation
    rw [hZ0, div_one]
    simp_rw [boltzmannWeight_zero_eq_one, mul_one]
    have hint_ge :
        Real.exp (-K) * (∫ U, g U ∂(configHaar N L)) ≤
          ∫ U, g U * boltzmannWeight β U ∂(configHaar N L) := by
      rw [← integral_const_mul]
      refine integral_mono
        ((continuous_const.mul hg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => ?_
      calc Real.exp (-K) * g U = g U * Real.exp (-K) := mul_comm _ _
        _ ≤ g U * boltzmannWeight β U := mul_le_mul_of_nonneg_left (hbw_lo U) (hgnn U)
    have hdiv_ge :
        (Real.exp (-K) * ∫ U, g U ∂(configHaar N L)) / Real.exp K ≤
          (∫ U, g U * boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β := by
      have hnum_nn : 0 ≤ ∫ U, g U * boltzmannWeight β U ∂(configHaar N L) :=
        integral_nonneg fun U => mul_nonneg (hgnn U) (le_of_lt (boltzmannWeight_pos β U))
      exact le_trans
        (div_le_div_of_nonneg_right hint_ge (le_of_lt (Real.exp_pos K)))
        (div_le_div_of_nonneg_left hnum_nn (partitionFunction_pos N L β) hZ_hi)
    have hexp2 : Real.exp (2 * K) *
        ((Real.exp (-K) * ∫ U, g U ∂(configHaar N L)) / Real.exp K) =
        ∫ U, g U ∂(configHaar N L) := by
      have h1 : Real.exp (2 * K) * Real.exp (-K) = Real.exp K := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (2 * K) * ((Real.exp (-K) * ∫ U, g U ∂(configHaar N L)) / Real.exp K)
          = ((Real.exp (2 * K) * Real.exp (-K)) * ∫ U, g U ∂(configHaar N L)) / Real.exp K := by
            ring
        _ = (Real.exp K * ∫ U, g U ∂(configHaar N L)) / Real.exp K := by rw [h1]
        _ = ∫ U, g U ∂(configHaar N L) := mul_div_cancel_left₀ _ (ne_of_gt (Real.exp_pos K))
    calc (∫ U, g U ∂(configHaar N L))
        = Real.exp (2 * K) * ((Real.exp (-K) * ∫ U, g U ∂(configHaar N L)) / Real.exp K) :=
          hexp2.symm
      _ ≤ Real.exp (2 * K) *
            ((∫ U, g U * boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β) :=
          mul_le_mul_of_nonneg_left hdiv_ge (le_of_lt (Real.exp_pos _))
  let cardE : ℕ := Fintype.card (Link4D L)
  have hcardE_pos : 0 < cardE := Fintype.card_pos
  set ε₀ : ℝ := Real.exp (-4 * K) / (cardE : ℝ)
  have hε₀_pos : 0 < ε₀ := div_pos (Real.exp_pos _) (Nat.cast_pos.mpr hcardE_pos)
  refine ⟨ε₀, hε₀_pos, fun w hw hw0 => ?_⟩
  -- Step 1: Mean-zero `w` minimizes `𝔼_β[(w - c)²]`, so `𝔼_β[w²] ≤ 𝔼_β[(w - c₀)²] ≤ e^{2K} 𝔼_0[(w - c₀)²]`
  set c₀ : ℝ := wilsonExpectation N L 0 w
  have hvar_min :
      wilsonExpectation N L β (fun U => (w U) ^ 2) ≤
        wilsonExpectation N L β (fun U => (w U - c₀) ^ 2) := by
    have hexp : (fun U => (w U - c₀) ^ 2) =
        fun U => ((w U) ^ 2 + (-2 * c₀) * w U) + c₀ ^ 2 := by funext U; ring
    rw [hexp,
      wilsonExpectation_add β
        (f := fun U => (w U) ^ 2 + (-2 * c₀) * w U) (g := fun _ => c₀ ^ 2)
        ((hw.pow 2).add (continuous_const.mul hw)) continuous_const,
      wilsonExpectation_add β
        (f := fun U => (w U) ^ 2) (g := fun U => (-2 * c₀) * w U)
        (hw.pow 2) (continuous_const.mul hw),
      wilsonExpectation_const_mul, hw0, mul_zero, add_zero]
    have hconst : wilsonExpectation N L β (fun _ => c₀ ^ 2) = c₀ ^ 2 := by
      let U₀ : GaugeConfig N L := fun _ => 1
      rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun _ => c₀ ^ 2) U₀,
        regionGibbsProject_const]
    rw [hconst]
    nlinarith [sq_nonneg c₀]
  let es : List (Link4D L) := (Finset.univ : Finset (Link4D L)).toList
  have hes_toFinset : es.toFinset = Finset.univ := Finset.toList_toFinset _
  have hsw_c0 : linkSweepZero es w = fun _ => c₀ := by
    rw [linkSweepZero_eq_project_toFinset es hw, hes_toFinset]
    funext U
    exact regionGibbsProject_univ_eq_wilsonExpectation 0 w U
  have hES := productHaar_efronStein_list_le es hw
  rw [hsw_c0] at hES
  have hlist_eq_sum :
      (es.map fun e =>
        wilsonExpectation N L 0
          (fun U => (regionGibbsResidual ({e} : Finset (Link4D L)) 0 w U) ^ 2)).sum =
      ∑ e : Link4D L,
        wilsonExpectation N L 0
          (fun U => (regionGibbsResidual ({e} : Finset (Link4D L)) 0 w U) ^ 2) := by
    dsimp only [es]
    rw [Finset.sum_map_toList]
  rw [hlist_eq_sum] at hES
  -- Step 2: By 100% link coverage, each `{e} ⊆ B_{i(e)}`, so `‖Q_{e}^0 w‖_0^2 ≤ ‖Q_{B_{i(e)}}^0 w‖_0^2 ≤ ∑_i ‖Q_{B_i}^0 w‖_0^2`
  have hlink_to_blocks :
      ∀ e : Link4D L,
        wilsonExpectation N L 0
          (fun U => (regionGibbsResidual ({e} : Finset (Link4D L)) 0 w U) ^ 2) ≤
        ∑ i : BlockGrid4D k,
          wilsonExpectation N L 0
            (fun U => (regionGibbsResidual (overlapBlockLinks L k i) 0 w U) ^ 2) := by
    intro e
    rcases exists_mem_overlapBlockLinks (L := L) (k := k) e with ⟨i₀, hi₀⟩
    have hsub : ({e} : Finset (Link4D L)) ⊆ overlapBlockLinks L k i₀ :=
      Finset.singleton_subset_iff.mpr hi₀
    have hle_i₀ :
        wilsonExpectation N L 0
          (fun U => (regionGibbsResidual ({e} : Finset (Link4D L)) 0 w U) ^ 2) ≤
        wilsonExpectation N L 0
          (fun U => (regionGibbsResidual (overlapBlockLinks L k i₀) 0 w U) ^ 2) := by
      have hdecomp :
          (fun U => (regionGibbsResidual (overlapBlockLinks L k i₀) 0 w U) ^ 2) =
          fun U =>
            ((regionGibbsResidual ({e}) 0 w U) ^ 2 +
              (regionGibbsProject ({e}) 0 w U -
                regionGibbsProject (overlapBlockLinks L k i₀) 0 w U) ^ 2) +
            2 * (regionGibbsResidual ({e}) 0 w U *
              (regionGibbsProject ({e}) 0 w U -
                regionGibbsProject (overlapBlockLinks L k i₀) 0 w U)) := by
        funext U; unfold regionGibbsResidual; ring
      have horth_sub :
          wilsonExpectation N L 0
            (fun U =>
              regionGibbsResidual ({e}) 0 w U *
                (regionGibbsProject ({e}) 0 w U -
                  regionGibbsProject (overlapBlockLinks L k i₀) 0 w U)) = 0 := by
        have hdiff_proj :
            ∀ U,
              regionGibbsProject ({e}) 0 w U -
                regionGibbsProject (overlapBlockLinks L k i₀) 0 w U =
            regionGibbsProject ({e}) 0
              (fun U' => w U' - regionGibbsProject (overlapBlockLinks L k i₀) 0 w U') U := by
          intro U
          rw [regionGibbsProject_sub ({e}) 0 hw
            (continuous_regionGibbsProject _ 0 hw) U,
            regionGibbsProject_subset_left hsub 0 w U]
        simp_rw [hdiff_proj]
        rw [
          wilsonExpectation_mul_regionGibbsResidual ({e}) 0
            (f := w)
            (g := regionGibbsProject ({e}) 0
              (fun U' => w U' - regionGibbsProject (overlapBlockLinks L k i₀) 0 w U'))
            hw
            (continuous_regionGibbsProject ({e}) 0
              (hw.sub (continuous_regionGibbsProject _ 0 hw)))]
        simp_rw [regionGibbsResidual_project_eq_zero, mul_zero]
        have h0 : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 := by funext _; ring
        rw [h0, wilsonExpectation_const_mul, zero_mul]
      have hQe_cont := continuous_regionGibbsResidual ({e}) 0 hw
      have hPe_diff_cont := (continuous_regionGibbsProject ({e}) 0 hw).sub
        (continuous_regionGibbsProject (overlapBlockLinks L k i₀) 0 hw)
      rw [hdecomp,
        wilsonExpectation_add 0
          (f := fun U => (regionGibbsResidual ({e}) 0 w U) ^ 2 +
            (regionGibbsProject ({e}) 0 w U -
              regionGibbsProject (overlapBlockLinks L k i₀) 0 w U) ^ 2)
          (g := fun U => 2 * (regionGibbsResidual ({e}) 0 w U *
            (regionGibbsProject ({e}) 0 w U -
              regionGibbsProject (overlapBlockLinks L k i₀) 0 w U)))
          ((hQe_cont.pow 2).add (hPe_diff_cont.pow 2))
          (continuous_const.mul (hQe_cont.mul hPe_diff_cont)),
        wilsonExpectation_add 0
          (f := fun U => (regionGibbsResidual ({e}) 0 w U) ^ 2)
          (g := fun U => (regionGibbsProject ({e}) 0 w U -
            regionGibbsProject (overlapBlockLinks L k i₀) 0 w U) ^ 2)
          (hQe_cont.pow 2) (hPe_diff_cont.pow 2),
        wilsonExpectation_const_mul, horth_sub, mul_zero, add_zero]
      have hnn_extra : 0 ≤ wilsonExpectation N L 0
          (fun U => (regionGibbsProject ({e}) 0 w U -
            regionGibbsProject (overlapBlockLinks L k i₀) 0 w U) ^ 2) :=
        wilsonExpectation_nonneg_of_pointwise 0 fun _ => sq_nonneg _
      linarith
    exact le_trans hle_i₀
      (Finset.single_le_sum
        (f := fun i : BlockGrid4D k =>
          wilsonExpectation N L 0
            (fun U => (regionGibbsResidual (overlapBlockLinks L k i) 0 w U) ^ 2))
        (fun i _ => wilsonExpectation_nonneg_of_pointwise 0 fun _ => sq_nonneg _)
        (Finset.mem_univ i₀))
  -- Step 3: Compare each `‖Q_{B_i}^0 w‖_0^2 ≤ 𝔼_0[(w - P_{B_i}^β w)²] ≤ e^{2K} ‖Q_{B_i}^β w‖_β^2`
  have hblock_cmp :
      ∀ i : BlockGrid4D k,
        wilsonExpectation N L 0
          (fun U => (regionGibbsResidual (overlapBlockLinks L k i) 0 w U) ^ 2) ≤
        Real.exp (2 * K) *
          wilsonExpectation N L β
            (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β w U) ^ 2) := by
    intro i
    set Bi := overlapBlockLinks L k i
    have hmin0 :
        wilsonExpectation N L 0 (fun U => (regionGibbsResidual Bi 0 w U) ^ 2) ≤
          wilsonExpectation N L 0 (fun U => (regionGibbsResidual Bi β w U) ^ 2) := by
      have hdecomp :
          (fun U => (regionGibbsResidual Bi β w U) ^ 2) =
          fun U =>
            ((regionGibbsResidual Bi 0 w U) ^ 2 +
              (regionGibbsProject Bi 0 w U - regionGibbsProject Bi β w U) ^ 2) +
            2 * (regionGibbsResidual Bi 0 w U *
              (regionGibbsProject Bi 0 w U - regionGibbsProject Bi β w U)) := by
        funext U; unfold regionGibbsResidual; ring
      have horth_b :
          wilsonExpectation N L 0
            (fun U => regionGibbsResidual Bi 0 w U *
              (regionGibbsProject Bi 0 w U - regionGibbsProject Bi β w U)) = 0 := by
        have hcompl_eq :
            ∀ U, regionGibbsProject Bi 0 w U - regionGibbsProject Bi β w U =
            regionGibbsProject Bi 0 (fun U' => w U' - regionGibbsProject Bi β w U') U := by
          intro U
          rw [regionGibbsProject_sub Bi 0 hw (continuous_regionGibbsProject Bi β hw) U,
            regionGibbsProject_of_compl Bi 0
              (fun _ _ heq => regionGibbsProject_congr_compl Bi β w heq) U]
        simp_rw [hcompl_eq]
        rw [
          wilsonExpectation_mul_regionGibbsResidual Bi 0
            (f := w)
            (g := regionGibbsProject Bi 0 (fun U' => w U' - regionGibbsProject Bi β w U'))
            hw
            (continuous_regionGibbsProject Bi 0
              (hw.sub (continuous_regionGibbsProject Bi β hw)))]
        simp_rw [regionGibbsResidual_project_eq_zero, mul_zero]
        have h0 : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 := by funext _; ring
        rw [h0, wilsonExpectation_const_mul, zero_mul]
      have hQ0_cont := continuous_regionGibbsResidual Bi 0 hw
      have hPd_cont := (continuous_regionGibbsProject Bi 0 hw).sub
        (continuous_regionGibbsProject Bi β hw)
      rw [hdecomp,
        wilsonExpectation_add 0
          (f := fun U => (regionGibbsResidual Bi 0 w U) ^ 2 +
            (regionGibbsProject Bi 0 w U - regionGibbsProject Bi β w U) ^ 2)
          (g := fun U => 2 * (regionGibbsResidual Bi 0 w U *
            (regionGibbsProject Bi 0 w U - regionGibbsProject Bi β w U)))
          ((hQ0_cont.pow 2).add (hPd_cont.pow 2))
          (continuous_const.mul (hQ0_cont.mul hPd_cont)),
        wilsonExpectation_add 0
          (f := fun U => (regionGibbsResidual Bi 0 w U) ^ 2)
          (g := fun U => (regionGibbsProject Bi 0 w U - regionGibbsProject Bi β w U) ^ 2)
          (hQ0_cont.pow 2) (hPd_cont.pow 2),
        wilsonExpectation_const_mul, horth_b, mul_zero, add_zero]
      have hnn_d : 0 ≤ wilsonExpectation N L 0
          (fun U => (regionGibbsProject Bi 0 w U - regionGibbsProject Bi β w U) ^ 2) :=
        wilsonExpectation_nonneg_of_pointwise 0 fun _ => sq_nonneg _
      linarith
    exact le_trans hmin0
      (hexp_cmp_lo ((continuous_regionGibbsResidual Bi β hw).pow 2) fun _ => sq_nonneg _)
  have hDir_w :
      wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U) =
        ∑ i : BlockGrid4D k,
          wilsonExpectation N L β
            (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β w U) ^ 2) := by
    have hpt : (fun U => w U * auxBlockHamiltonian L k β w U) =
        fun U => ∑ i : BlockGrid4D k,
          regionGibbsResidual (overlapBlockLinks L k i) β w U * w U := by
      funext U; unfold auxBlockHamiltonian; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hpt, wilsonExpectation_finsetSum_cont β Finset.univ
      (fun i U => regionGibbsResidual (overlapBlockLinks L k i) β w U * w U)
      (fun i _ => (continuous_regionGibbsResidual _ β hw).mul hw)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [sq] using
      wilsonExpectation_mul_regionGibbsResidual (overlapBlockLinks L k i) β hw hw
  have htot_chain :
      wilsonExpectation N L β (fun U => (w U) ^ 2) ≤
        ((cardE : ℝ) * Real.exp (4 * K)) *
          wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U) := by
    have h1 : wilsonExpectation N L β (fun U => (w U) ^ 2) ≤
        Real.exp (2 * K) * wilsonExpectation N L 0 (fun U => (w U - c₀) ^ 2) :=
      le_trans hvar_min (hexp_cmp_hi ((hw.sub continuous_const).pow 2) fun _ => sq_nonneg _)
    have h2 : (∑ e : Link4D L,
        wilsonExpectation N L 0
          (fun U => (regionGibbsResidual ({e} : Finset (Link4D L)) 0 w U) ^ 2)) ≤
        (cardE : ℝ) * ∑ i : BlockGrid4D k,
          wilsonExpectation N L 0
            (fun U => (regionGibbsResidual (overlapBlockLinks L k i) 0 w U) ^ 2) := by
      calc (∑ e : Link4D L,
          wilsonExpectation N L 0
            (fun U => (regionGibbsResidual ({e} : Finset (Link4D L)) 0 w U) ^ 2))
          ≤ ∑ _e : Link4D L,
              (∑ i : BlockGrid4D k,
                wilsonExpectation N L 0
                  (fun U => (regionGibbsResidual (overlapBlockLinks L k i) 0 w U) ^ 2)) :=
            Finset.sum_le_sum fun e _ => hlink_to_blocks e
        _ = (cardE : ℝ) * ∑ i : BlockGrid4D k,
              wilsonExpectation N L 0
                (fun U => (regionGibbsResidual (overlapBlockLinks L k i) 0 w U) ^ 2) := by
            simp [cardE]
    have h3 : (∑ i : BlockGrid4D k,
        wilsonExpectation N L 0
          (fun U => (regionGibbsResidual (overlapBlockLinks L k i) 0 w U) ^ 2)) ≤
        Real.exp (2 * K) *
          wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U) := by
      rw [hDir_w, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hblock_cmp i
    have he4 : Real.exp (2 * K) * ((cardE : ℝ) * (Real.exp (2 * K) *
        wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U))) =
        ((cardE : ℝ) * Real.exp (4 * K)) *
          wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U) := by
      have hexp4 : Real.exp (2 * K) * Real.exp (2 * K) = Real.exp (4 * K) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (2 * K) * ((cardE : ℝ) * (Real.exp (2 * K) *
              wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U)))
          = ((cardE : ℝ) * (Real.exp (2 * K) * Real.exp (2 * K))) *
              wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U) := by ring
        _ = _ := by rw [hexp4]
    calc wilsonExpectation N L β (fun U => (w U) ^ 2)
        ≤ Real.exp (2 * K) * wilsonExpectation N L 0 (fun U => (w U - c₀) ^ 2) := h1
      _ ≤ Real.exp (2 * K) *
            ∑ e : Link4D L,
              wilsonExpectation N L 0
                (fun U => (regionGibbsResidual ({e} : Finset (Link4D L)) 0 w U) ^ 2) :=
          mul_le_mul_of_nonneg_left hES (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (2 * K) *
            ((cardE : ℝ) * ∑ i : BlockGrid4D k,
              wilsonExpectation N L 0
                (fun U => (regionGibbsResidual (overlapBlockLinks L k i) 0 w U) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (2 * K) *
            ((cardE : ℝ) * (Real.exp (2 * K) *
              wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) (le_of_lt (Real.exp_pos _))
      _ = ((cardE : ℝ) * Real.exp (4 * K)) *
            wilsonExpectation N L β (fun U => w U * auxBlockHamiltonian L k β w U) := he4
  have hinv_prod : ε₀ * ((cardE : ℝ) * Real.exp (4 * K)) = 1 := by
    dsimp only [ε₀]
    have hc_ne : (cardE : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hcardE_pos)
    have he_inv : Real.exp (-4 * K) * Real.exp (4 * K) = 1 := by
      rw [← Real.exp_add]; norm_num
    calc (Real.exp (-4 * K) / (cardE : ℝ)) * ((cardE : ℝ) * Real.exp (4 * K))
        = ((Real.exp (-4 * K) * Real.exp (4 * K)) * (cardE : ℝ)) / (cardE : ℝ) := by ring
      _ = 1 := by rw [he_inv, one_mul, div_self hc_ne]
  have hmul := mul_le_mul_of_nonneg_left htot_chain (le_of_lt hε₀_pos)
  rwa [← mul_assoc, hinv_prod, one_mul] at hmul


/-! ### Monotone Moment-Ratio Spectral-Gap Bootstrap (`H² ≥ γ H ⟹ ⟨u, H u⟩ ≥ γ ‖u‖²` on `1⊥`) -/

/-- **Finite-Volume Spectral-Gap Bootstrap for `auxBlockHamiltonian`**:
On any finite 4D torus `L` and block grid `k`, if `0 < γ` and
`γ * 𝔼_β[v · H v] ≤ 𝔼_β[(H v)²]` holds for every continuous globally `SU(N)` gauge-invariant
observable `v` (in particular under `HasJointPatchShellCoercivity`), then every continuous
globally `SU(N)` gauge-invariant mean-zero observable `u` (`𝔼_β[u] = 0`) satisfies
`γ * 𝔼_β[u²] ≤ 𝔼_β[u · H u]`. -/
theorem auxBlockHamiltonian_dirichlet_ge_of_sq_ge
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β γ : ℝ} (hγ : 0 < γ)
    (hsq_gap : ∀ (v : GaugeConfig N L → ℝ), Continuous v →
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), v (gaugeTransform g U) = v U) →
      γ * wilsonExpectation N L β (fun U => v U * auxBlockHamiltonian L k β v U) ≤
        wilsonExpectation N L β (fun U => (auxBlockHamiltonian L k β v U) ^ 2))
    {u : GaugeConfig N L → ℝ} (hu_cont : Continuous u)
    (hu_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), u (gaugeTransform g U) = u U)
    (hu_mean : wilsonExpectation N L β u = 0) :
    γ * wilsonExpectation N L β (fun U => (u U) ^ 2) ≤
      wilsonExpectation N L β (fun U => u U * auxBlockHamiltonian L k β u U) := by
  classical
  by_contra hlt
  push Not at hlt
  set M : ℝ := (Fintype.card (BlockGrid4D k) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let H := auxBlockHamiltonian (N := N) L k β
  let B : (GaugeConfig N L → ℝ) → GaugeConfig N L → ℝ :=
    fun v U => M * v U - H v U
  have hH_dir : ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      wilsonExpectation N L β (fun U => v U * H v U) =
        ∑ i : BlockGrid4D k,
          wilsonExpectation N L β
            (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β v U) ^ 2) := by
    intro v hv
    have hpt : (fun U => v U * H v U) =
        fun U => ∑ i : BlockGrid4D k,
          regionGibbsResidual (overlapBlockLinks L k i) β v U * v U := by
      funext U; dsimp only [H]; unfold auxBlockHamiltonian; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hpt, wilsonExpectation_finsetSum_cont β Finset.univ
      (fun i U => regionGibbsResidual (overlapBlockLinks L k i) β v U * v U)
      (fun i _ => (continuous_regionGibbsResidual _ β hv).mul hv)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [sq] using
      wilsonExpectation_mul_regionGibbsResidual (overlapBlockLinks L k i) β hv hv
  have hH_nonneg : ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      0 ≤ wilsonExpectation N L β (fun U => v U * H v U) := by
    intro v hv
    rw [hH_dir hv]
    exact Finset.sum_nonneg fun i _ =>
      wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _
  have hH_le_M : ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      wilsonExpectation N L β (fun U => v U * H v U) ≤
        M * wilsonExpectation N L β (fun U => (v U) ^ 2) := by
    intro v hv
    rw [hH_dir hv]
    calc (∑ i : BlockGrid4D k,
        wilsonExpectation N L β
          (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β v U) ^ 2))
        ≤ ∑ _i : BlockGrid4D k, wilsonExpectation N L β (fun U => (v U) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hpyth := wilsonExpectation_sq_eq_regionGibbs_pythagoras
            (overlapBlockLinks L k i) β hv
          have hp_nn : 0 ≤ wilsonExpectation N L β
              (fun U => (regionGibbsProject (overlapBlockLinks L k i) β v U) ^ 2) :=
            wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _
          linarith
      _ = M * wilsonExpectation N L β (fun U => (v U) ^ 2) := by simp [M]
  have hH_sq_le_M : ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      wilsonExpectation N L β (fun U => (H v U) ^ 2) ≤
        M * wilsonExpectation N L β (fun U => v U * H v U) := by
    intro v hv
    rw [hH_dir hv, ← wilsonExpectation_finsetSum_cont β Finset.univ
      (fun i U => (regionGibbsResidual (overlapBlockLinks L k i) β v U) ^ 2)
      (fun i _ => (continuous_regionGibbsResidual _ β hv).pow 2),
      ← wilsonExpectation_const_mul]
    refine wilsonExpectation_mono_of_pointwise β
      ((continuous_auxBlockHamiltonian L k β hv).pow 2)
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_regionGibbsResidual _ β hv).pow 2))
      fun U => ?_
    dsimp only [H, M]
    unfold auxBlockHamiltonian
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BlockGrid4D k))
      (fun i => regionGibbsResidual (overlapBlockLinks L k i) β v U) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
    linarith
  have hB_cont : ∀ {v : GaugeConfig N L → ℝ}, Continuous v → Continuous (B v) :=
    fun hv => (continuous_const.mul hv).sub (continuous_auxBlockHamiltonian L k β hv)
  have hB_gauge : ∀ {v : GaugeConfig N L → ℝ},
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), v (gaugeTransform g U) = v U) →
      ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), B v (gaugeTransform g U) = B v U := by
    intro v hvg g U
    dsimp only [B, H]
    unfold auxBlockHamiltonian
    rw [hvg g U]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      regionGibbsResidual_gaugeTransform (overlapBlockLinks L k i) β hvg g U
  have hB_mean : ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      wilsonExpectation N L β v = 0 → wilsonExpectation N L β (B v) = 0 := by
    intro v hv hv0
    dsimp only [B]
    rw [wilsonExpectation_sub_cont β (f := fun U => M * v U) (g := fun U => H v U)
        (continuous_const.mul hv) (continuous_auxBlockHamiltonian L k β hv),
      wilsonExpectation_const_mul, hv0, mul_zero]
    dsimp only [H]
    unfold auxBlockHamiltonian
    rw [wilsonExpectation_finsetSum_cont β Finset.univ
      (fun i U => regionGibbsResidual (overlapBlockLinks L k i) β v U)
      (fun i _ => continuous_regionGibbsResidual _ β hv)]
    simp_rw [wilsonExpectation_regionGibbsResidual_eq_zero _ β hv]
    simp
  have hB_symm : ∀ {v₁ v₂ : GaugeConfig N L → ℝ}, Continuous v₁ → Continuous v₂ →
      wilsonExpectation N L β (fun U => B v₁ U * v₂ U) =
        wilsonExpectation N L β (fun U => v₁ U * B v₂ U) := by
    intro v₁ v₂ hv₁ hv₂
    have hH_symm :
        wilsonExpectation N L β (fun U => H v₁ U * v₂ U) =
          wilsonExpectation N L β (fun U => v₁ U * H v₂ U) := by
      have hp1 : (fun U => H v₁ U * v₂ U) =
          fun U => ∑ i : BlockGrid4D k,
            regionGibbsResidual (overlapBlockLinks L k i) β v₁ U * v₂ U := by
        funext U; dsimp only [H]; unfold auxBlockHamiltonian; exact Finset.sum_mul _ _ _
      have hp2 : (fun U => v₁ U * H v₂ U) =
          fun U => ∑ i : BlockGrid4D k,
            v₁ U * regionGibbsResidual (overlapBlockLinks L k i) β v₂ U := by
        funext U; dsimp only [H]; unfold auxBlockHamiltonian; exact Finset.mul_sum _ _ _
      rw [hp1, hp2,
        wilsonExpectation_finsetSum_cont β Finset.univ
          (fun i U => regionGibbsResidual (overlapBlockLinks L k i) β v₁ U * v₂ U)
          (fun i _ => (continuous_regionGibbsResidual _ β hv₁).mul hv₂),
        wilsonExpectation_finsetSum_cont β Finset.univ
          (fun i U => v₁ U * regionGibbsResidual (overlapBlockLinks L k i) β v₂ U)
          (fun i _ => hv₁.mul (continuous_regionGibbsResidual _ β hv₂))]
      refine Finset.sum_congr rfl fun i _ =>
        wilsonExpectation_regionGibbsResidual_symm (overlapBlockLinks L k i) β hv₁ hv₂
    have hb1 : (fun U => B v₁ U * v₂ U) = fun U => M * (v₁ U * v₂ U) - H v₁ U * v₂ U := by
      funext U; dsimp only [B]; ring
    have hb2 : (fun U => v₁ U * B v₂ U) = fun U => M * (v₁ U * v₂ U) - v₁ U * H v₂ U := by
      funext U; dsimp only [B]; ring
    rw [hb1, hb2,
      wilsonExpectation_sub_cont β (f := fun U => M * (v₁ U * v₂ U)) (g := fun U => H v₁ U * v₂ U)
        (continuous_const.mul (hv₁.mul hv₂))
        ((continuous_auxBlockHamiltonian L k β hv₁).mul hv₂),
      wilsonExpectation_sub_cont β (f := fun U => M * (v₁ U * v₂ U)) (g := fun U => v₁ U * H v₂ U)
        (continuous_const.mul (hv₁.mul hv₂))
        (hv₁.mul (continuous_auxBlockHamiltonian L k β hv₂)),
      hH_symm]
  have hB_psd : ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      0 ≤ wilsonExpectation N L β (fun U => v U * B v U) := by
    intro v hv
    have hexp : (fun U => v U * B v U) = fun U => M * (v U) ^ 2 - v U * H v U := by
      funext U; dsimp only [B]; ring
    rw [hexp,
      wilsonExpectation_sub_cont β (f := fun U => M * (v U) ^ 2) (g := fun U => v U * H v U)
        (continuous_const.mul (hv.pow 2))
        (hv.mul (continuous_auxBlockHamiltonian L k β hv)),
      wilsonExpectation_const_mul]
    linarith [hH_le_M hv]
  have hB_cs : ∀ {v₁ v₂ : GaugeConfig N L → ℝ}, Continuous v₁ → Continuous v₂ →
      (wilsonExpectation N L β (fun U => v₁ U * B v₂ U)) ^ 2 ≤
        wilsonExpectation N L β (fun U => v₁ U * B v₁ U) *
          wilsonExpectation N L β (fun U => v₂ U * B v₂ U) := by
    intro v₁ v₂ hv₁ hv₂
    have ha : 0 ≤ wilsonExpectation N L β (fun U => v₁ U * B v₁ U) := hB_psd hv₁
    have hquad : ∀ x y : ℝ,
        0 ≤ x ^ 2 * wilsonExpectation N L β (fun U => v₁ U * B v₁ U) +
          2 * x * y * wilsonExpectation N L β (fun U => v₁ U * B v₂ U) +
          y ^ 2 * wilsonExpectation N L β (fun U => v₂ U * B v₂ U) := by
      intro x y
      let wxy : GaugeConfig N L → ℝ := fun U => x * v₁ U + y * v₂ U
      have hwxy_cont : Continuous wxy := (continuous_const.mul hv₁).add (continuous_const.mul hv₂)
      have hnn : 0 ≤ wilsonExpectation N L β (fun U => wxy U * B wxy U) := hB_psd hwxy_cont
      have hB_lin : ∀ U, B wxy U = x * B v₁ U + y * B v₂ U := by
        intro U
        dsimp only [B, H, wxy]
        unfold auxBlockHamiltonian regionGibbsResidual
        have hsum_lin :
            (∑ i : BlockGrid4D k,
              ((x * v₁ U + y * v₂ U) -
                regionGibbsProject (overlapBlockLinks L k i) β
                  (fun U' => x * v₁ U' + y * v₂ U') U)) =
            x * (∑ i : BlockGrid4D k,
              (v₁ U - regionGibbsProject (overlapBlockLinks L k i) β v₁ U)) +
            y * (∑ i : BlockGrid4D k,
              (v₂ U - regionGibbsProject (overlapBlockLinks L k i) β v₂ U)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [regionGibbsProject_add (overlapBlockLinks L k i) β
              (f := fun U' => x * v₁ U') (g := fun U' => y * v₂ U')
              (continuous_const.mul hv₁) (continuous_const.mul hv₂) U,
            regionGibbsProject_const_mul, regionGibbsProject_const_mul]
          ring
        rw [hsum_lin]; ring
      have hexp :
          (fun U => wxy U * B wxy U) =
          fun U =>
            ((x ^ 2 * (v₁ U * B v₁ U) + (x * y) * (v₁ U * B v₂ U)) +
              (x * y) * (B v₁ U * v₂ U)) +
            y ^ 2 * (v₂ U * B v₂ U) := by
        funext U
        rw [hB_lin U]
        dsimp only [wxy]
        ring
      have hc11 : Continuous (fun U => v₁ U * B v₁ U) := hv₁.mul (hB_cont hv₁)
      have hc12 : Continuous (fun U => v₁ U * B v₂ U) := hv₁.mul (hB_cont hv₂)
      have hc21 : Continuous (fun U => B v₁ U * v₂ U) := (hB_cont hv₁).mul hv₂
      have hc22 : Continuous (fun U => v₂ U * B v₂ U) := hv₂.mul (hB_cont hv₂)
      rw [hexp,
        wilsonExpectation_add β
          (f := fun U => (x ^ 2 * (v₁ U * B v₁ U) + (x * y) * (v₁ U * B v₂ U)) +
            (x * y) * (B v₁ U * v₂ U))
          (g := fun U => y ^ 2 * (v₂ U * B v₂ U))
          (((continuous_const.mul hc11).add (continuous_const.mul hc12)).add
            (continuous_const.mul hc21))
          (continuous_const.mul hc22),
        wilsonExpectation_add β
          (f := fun U => x ^ 2 * (v₁ U * B v₁ U) + (x * y) * (v₁ U * B v₂ U))
          (g := fun U => (x * y) * (B v₁ U * v₂ U))
          ((continuous_const.mul hc11).add (continuous_const.mul hc12))
          (continuous_const.mul hc21),
        wilsonExpectation_add β
          (f := fun U => x ^ 2 * (v₁ U * B v₁ U))
          (g := fun U => (x * y) * (v₁ U * B v₂ U))
          (continuous_const.mul hc11) (continuous_const.mul hc12),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul,
        wilsonExpectation_const_mul, wilsonExpectation_const_mul,
        hB_symm hv₁ hv₂] at hnn
      linarith
    by_cases ha0 : wilsonExpectation N L β (fun U => v₁ U * B v₁ U) = 0
    · by_cases hb0 : wilsonExpectation N L β (fun U => v₁ U * B v₂ U) = 0
      · simp [ha0, hb0]
      · set b := wilsonExpectation N L β (fun U => v₁ U * B v₂ U)
        set c := wilsonExpectation N L β (fun U => v₂ U * B v₂ U)
        have hq := hquad (-((c + 1) / (2 * b))) 1
        rw [ha0] at hq
        have hlin : 2 * (-((c + 1) / (2 * b))) * 1 * b = -(c + 1) := by field_simp [hb0]
        linarith
    · have ha_pos : 0 < wilsonExpectation N L β (fun U => v₁ U * B v₁ U) :=
        lt_of_le_of_ne ha (Ne.symm ha0)
      set a := wilsonExpectation N L β (fun U => v₁ U * B v₁ U)
      set b := wilsonExpectation N L β (fun U => v₁ U * B v₂ U)
      set c := wilsonExpectation N L β (fun U => v₂ U * B v₂ U)
      have hq := hquad (-b) a
      have hfac : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
      rw [hfac] at hq
      linarith [nonneg_of_mul_nonneg_right hq ha_pos]
  rcases exists_pos_dirichlet_floor_auxBlockHamiltonian (N := N) (L := L) (k := k) β with
    ⟨ε₀, hε₀_pos, hε₀_floor⟩
  -- Iterates `w n = B^n u` and moments `a m = 𝔼_β[u * w m]`
  let w : ℕ → GaugeConfig N L → ℝ := fun n => B^[n] u
  have hw_props : ∀ n : ℕ,
      Continuous (w n) ∧
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), w n (gaugeTransform g U) = w n U) ∧
      wilsonExpectation N L β (w n) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨hu_cont, hu_gauge, hu_mean⟩
    | succ n ih =>
        have hstep : w (n + 1) = B (w n) := Function.iterate_succ_apply' B n u
        rw [hstep]
        exact ⟨hB_cont ih.1, hB_gauge ih.2.1, hB_mean ih.1 ih.2.2⟩
  let a : ℕ → ℝ := fun m => wilsonExpectation N L β (fun U => u U * w m U)
  have ha_pair : ∀ j l : ℕ,
      wilsonExpectation N L β (fun U => w j U * w l U) = a (j + l) := by
    intro j
    induction j with
    | zero =>
        intro l
        simp [w, a]
    | succ j ih =>
        intro l
        have hj1 : w (j + 1) = B (w j) := Function.iterate_succ_apply' B j u
        have hl1 : w (l + 1) = B (w l) := Function.iterate_succ_apply' B l u
        rw [hj1, hB_symm (hw_props j).1 (hw_props l).1, ← hl1, ih (l + 1)]
        congr 1; omega
  have ha_even : ∀ n : ℕ, a (2 * n) = wilsonExpectation N L β (fun U => (w n U) ^ 2) := by
    intro n
    have h := (ha_pair n n).symm
    have h2n : n + n = 2 * n := by omega
    rw [h2n] at h
    simpa only [sq] using h
  have ha_odd : ∀ n : ℕ, a (2 * n + 1) = wilsonExpectation N L β (fun U => w n U * B (w n) U) := by
    intro n
    have h := (ha_pair n (n + 1)).symm
    have h2n1 : n + (n + 1) = 2 * n + 1 := by omega
    have hn1 : w (n + 1) = B (w n) := Function.iterate_succ_apply' B n u
    rw [h2n1, hn1] at h
    exact h
  have ha_lc : ∀ m : ℕ, (a (m + 1)) ^ 2 ≤ a m * a (m + 2) := by
    intro m
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · have h2 : 2 * n + 2 = 2 * (n + 1) := by omega
      rw [ha_odd n, ha_even n, h2, ha_even (n + 1)]
      have hn1 : w (n + 1) = B (w n) := Function.iterate_succ_apply' B n u
      rw [hn1]
      exact wilsonExpectation_mul_sq_le β (hw_props n).1 (hB_cont (hw_props n).1)
    · have h1 : (2 * n + 1) + 1 = 2 * (n + 1) := by omega
      have h2 : (2 * n + 1) + 2 = 2 * (n + 1) + 1 := by omega
      rw [h1, h2, ha_odd n, ha_odd (n + 1)]
      have hlhs : a (2 * (n + 1)) = wilsonExpectation N L β (fun U => w n U * B (w (n + 1)) U) := by
        have hp := (ha_pair n (n + 2)).symm
        have hidx : n + (n + 2) = 2 * (n + 1) := by omega
        have hn2 : w (n + 2) = B (w (n + 1)) := Function.iterate_succ_apply' B (n + 1) u
        rw [hidx, hn2] at hp
        exact hp
      rw [hlhs]
      exact hB_cs (hw_props n).1 (hw_props (n + 1)).1
  have ha0_pos : 0 < a 0 := by
    have hnn : 0 ≤ wilsonExpectation N L β (fun U => u U * H u U) := hH_nonneg hu_cont
    have h0_eq : a 0 = wilsonExpectation N L β (fun U => (u U) ^ 2) := ha_even 0
    rw [h0_eq]
    nlinarith
  have hγ_le_M : γ ≤ M := by
    have hHu_pos : 0 < wilsonExpectation N L β (fun U => u U * H u U) := by
      have hfl := hε₀_floor u hu_cont hu_mean
      have h0_eq : a 0 = wilsonExpectation N L β (fun U => (u U) ^ 2) := ha_even 0
      nlinarith
    have h1 := hsq_gap u hu_cont hu_gauge
    have h2 := hH_sq_le_M hu_cont
    nlinarith
  have ha1_gt : (M - γ) * a 0 < a 1 := by
    have ha1_eq : a 1 = M * a 0 - wilsonExpectation N L β (fun U => u U * H u U) := by
      have ho := ha_odd 0
      simp only [Nat.mul_zero, zero_add] at ho
      have hw0 : w 0 = u := rfl
      rw [ho, hw0]
      have hexp : (fun U => u U * B u U) = fun U => M * (u U) ^ 2 - u U * H u U := by
        funext U; dsimp only [B]; ring
      rw [hexp,
        wilsonExpectation_sub_cont β (f := fun U => M * (u U) ^ 2) (g := fun U => u U * H u U)
          (continuous_const.mul (hu_cont.pow 2))
          (hu_cont.mul (continuous_auxBlockHamiltonian L k β hu_cont)),
        wilsonExpectation_const_mul]
      have h0_eq : a 0 = wilsonExpectation N L β (fun U => (u U) ^ 2) := ha_even 0
      rw [← h0_eq]
    have hlt' : wilsonExpectation N L β (fun U => u U * H u U) < γ * a 0 := by
      rw [ha_even 0]; exact hlt
    linarith
  have ha1_pos : 0 < a 1 := by nlinarith
  have ha_pos_and_mono : ∀ m : ℕ, 0 < a m ∧ a (m + 1) / a m ≤ a (m + 2) / a (m + 1) := by
    intro m
    have hpos : ∀ t : ℕ, 0 < a t ∧ 0 < a (t + 1) := by
      intro t
      induction t with
      | zero => exact ⟨ha0_pos, ha1_pos⟩
      | succ t ih =>
          refine ⟨ih.2, ?_⟩
          have hlc := ha_lc t
          have hsq_pos : 0 < (a (t + 1)) ^ 2 := sq_pos_of_pos ih.2
          exact pos_of_mul_pos_right (lt_of_lt_of_le hsq_pos hlc) (le_of_lt ih.1)
    rcases hpos m with ⟨hm0, hm1⟩
    rcases hpos (m + 1) with ⟨_, hm2⟩
    refine ⟨hm0, ?_⟩
    rw [div_le_div_iff₀ hm0 hm1]
    have hlc := ha_lc m
    linarith [show a (m + 1) * a (m + 1) = (a (m + 1)) ^ 2 by ring]
  let q : ℕ → ℝ := fun m => a (m + 1) / a m
  have hq_mono : Monotone q := monotone_nat_of_le_succ fun m => (ha_pos_and_mono m).2
  have hq_even_le : ∀ n : ℕ, q (2 * n) ≤ M - ε₀ := by
    intro n
    dsimp only [q]
    have ha2n_pos : 0 < a (2 * n) := (ha_pos_and_mono (2 * n)).1
    rw [div_le_iff₀ ha2n_pos, ha_odd n, ha_even n]
    have hexp : (fun U => w n U * B (w n) U) =
        fun U => M * (w n U) ^ 2 - w n U * H (w n) U := by
      funext U; dsimp only [B]; ring
    rw [hexp,
      wilsonExpectation_sub_cont β
        (f := fun U => M * (w n U) ^ 2) (g := fun U => w n U * H (w n) U)
        (continuous_const.mul ((hw_props n).1.pow 2))
        ((hw_props n).1.mul (continuous_auxBlockHamiltonian L k β (hw_props n).1)),
      wilsonExpectation_const_mul]
    have hfl : ε₀ * wilsonExpectation N L β (fun U => (w n U) ^ 2) ≤
        wilsonExpectation N L β (fun U => w n U * H (w n) U) :=
      hε₀_floor (w n) (hw_props n).1 (hw_props n).2.2
    linarith
  have hq_le : ∀ m : ℕ, q m ≤ M - ε₀ := by
    intro m
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · exact hq_even_le n
    · have hstep : q (2 * n + 1) ≤ q (2 * (n + 1)) := hq_mono (by omega)
      exact le_trans hstep (hq_even_le (n + 1))
  have hq_bdd : BddAbove (Set.range q) := ⟨M - ε₀, by rintro _ ⟨m, rfl⟩; exact hq_le m⟩
  set q_lim : ℝ := ⨆ m : ℕ, q m
  have hq_tendsto : Tendsto q atTop (nhds q_lim) := tendsto_atTop_ciSup hq_mono hq_bdd
  have hq0_le : q 0 ≤ q_lim := le_ciSup hq_bdd 0
  have hqlim_le : q_lim ≤ M - ε₀ := ciSup_le hq_le
  have hq0_gt : M - γ < q 0 := by
    dsimp only [q]
    exact (lt_div_iff₀ ha0_pos).mpr ha1_gt
  have hquad_n : ∀ n : ℕ,
      0 ≤ M * (M - γ) - (2 * M - γ) * q (2 * n) + q (2 * n) * q (2 * n + 1) := by
    intro n
    rcases hw_props n with ⟨hwn_c, hwn_g, _⟩
    have hgap_n := hsq_gap (w n) hwn_c hwn_g
    have hHw : ∀ U, H (w n) U = M * w n U - w (n + 1) U := by
      intro U
      have hn1 : w (n + 1) = B (w n) := Function.iterate_succ_apply' B n u
      rw [hn1]; dsimp only [B]; ring
    have hwn1_c : Continuous (w (n + 1)) := (hw_props (n + 1)).1
    have hDir_n :
        wilsonExpectation N L β (fun U => w n U * H (w n) U) =
          M * a (2 * n) - a (2 * n + 1) := by
      have hexp : (fun U => w n U * H (w n) U) =
          fun U => M * (w n U) ^ 2 - w n U * w (n + 1) U := by
        funext U; rw [hHw U]; ring
      have ha2n1 : wilsonExpectation N L β (fun U => w n U * w (n + 1) U) = a (2 * n + 1) := by
        rw [ha_pair n (n + 1)]; congr 1; omega
      rw [hexp,
        wilsonExpectation_sub_cont β
          (f := fun U => M * (w n U) ^ 2) (g := fun U => w n U * w (n + 1) U)
          (continuous_const.mul (hwn_c.pow 2)) (hwn_c.mul hwn1_c),
        wilsonExpectation_const_mul, ← ha_even n, ha2n1]
    have hSq_n :
        wilsonExpectation N L β (fun U => (H (w n) U) ^ 2) =
          M ^ 2 * a (2 * n) - 2 * M * a (2 * n + 1) + a (2 * n + 2) := by
      have hexp : (fun U => (H (w n) U) ^ 2) =
          fun U => (M ^ 2 * (w n U) ^ 2 - (2 * M) * (w n U * w (n + 1) U)) + (w (n + 1) U) ^ 2 := by
        funext U; rw [hHw U]; ring
      have ha2n1 : wilsonExpectation N L β (fun U => w n U * w (n + 1) U) = a (2 * n + 1) := by
        rw [ha_pair n (n + 1)]; congr 1; omega
      have ha2n2 : wilsonExpectation N L β (fun U => (w (n + 1) U) ^ 2) = a (2 * n + 2) :=
        (ha_even (n + 1)).symm
      rw [hexp,
        wilsonExpectation_add β
          (f := fun U => M ^ 2 * (w n U) ^ 2 - (2 * M) * (w n U * w (n + 1) U))
          (g := fun U => (w (n + 1) U) ^ 2)
          ((continuous_const.mul (hwn_c.pow 2)).sub (continuous_const.mul (hwn_c.mul hwn1_c)))
          (hwn1_c.pow 2),
        wilsonExpectation_sub_cont β
          (f := fun U => M ^ 2 * (w n U) ^ 2)
          (g := fun U => (2 * M) * (w n U * w (n + 1) U))
          (continuous_const.mul (hwn_c.pow 2))
          (continuous_const.mul (hwn_c.mul hwn1_c)),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul,
        ← ha_even n, ha2n1, ha2n2]
    rw [hDir_n, hSq_n] at hgap_n
    have ha2n_pos : 0 < a (2 * n) := (ha_pos_and_mono (2 * n)).1
    have ha2n1_pos : 0 < a (2 * n + 1) := (ha_pos_and_mono (2 * n + 1)).1
    have hprod_q : q (2 * n) * q (2 * n + 1) = a (2 * n + 2) / a (2 * n) := by
      dsimp only [q]
      field_simp [ne_of_gt ha2n_pos, ne_of_gt ha2n1_pos]
    have hrew_poly :
        M * (M - γ) - (2 * M - γ) * q (2 * n) + q (2 * n) * q (2 * n + 1) =
        ((M ^ 2 * a (2 * n) - 2 * M * a (2 * n + 1) + a (2 * n + 2)) -
          γ * (M * a (2 * n) - a (2 * n + 1))) / a (2 * n) := by
      rw [hprod_q]
      dsimp only [q]
      field_simp [ne_of_gt ha2n_pos]
      ring
    rw [hrew_poly]
    exact div_nonneg (by linarith) (le_of_lt ha2n_pos)
  have heven_mono : StrictMono (fun n : ℕ => 2 * n) := fun _ _ h => by dsimp only; omega
  have hodd_mono : StrictMono (fun n : ℕ => 2 * n + 1) := fun _ _ h => by dsimp only; omega
  have hq_even_lim : Tendsto (fun n : ℕ => q (2 * n)) atTop (nhds q_lim) :=
    hq_tendsto.comp heven_mono.tendsto_atTop
  have hq_odd_lim : Tendsto (fun n : ℕ => q (2 * n + 1)) atTop (nhds q_lim) :=
    hq_tendsto.comp hodd_mono.tendsto_atTop
  have hpoly_lim :
      Tendsto
        (fun n : ℕ => M * (M - γ) - (2 * M - γ) * q (2 * n) + q (2 * n) * q (2 * n + 1))
        atTop
        (nhds (M * (M - γ) - (2 * M - γ) * q_lim + q_lim * q_lim)) :=
    ((tendsto_const_nhds.sub (hq_even_lim.const_mul (2 * M - γ))).add
      (hq_even_lim.mul hq_odd_lim))
  have hlim_nn : 0 ≤ M * (M - γ) - (2 * M - γ) * q_lim + q_lim * q_lim :=
    ge_of_tendsto hpoly_lim (Filter.Eventually.of_forall hquad_n)
  have hfac_lim :
      M * (M - γ) - (2 * M - γ) * q_lim + q_lim * q_lim =
        (q_lim - M) * (q_lim - (M - γ)) := by ring
  rw [hfac_lim] at hlim_nn
  have hneg1 : q_lim - M < 0 := by linarith
  have hpos2 : 0 < q_lim - (M - γ) := by linarith
  have hprod_neg : (q_lim - M) * (q_lim - (M - γ)) < 0 :=
    mul_neg_of_neg_of_pos hneg1 hpos2
  linarith

/-! ### 30-Neighbor Arbitrary-Order Detectability Contraction and Full 4D Centered Slab Decay -/

private noncomputable def l2NormBeta {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (v : GaugeConfig N L → ℝ) : ℝ :=
  Real.sqrt (wilsonExpectation N L β (fun U => (v U) ^ 2))

private theorem l2NormBeta_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (v : GaugeConfig N L → ℝ) :
    0 ≤ l2NormBeta β v := Real.sqrt_nonneg _

private theorem l2NormBeta_sq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (v : GaugeConfig N L → ℝ) :
    (l2NormBeta β v) ^ 2 = wilsonExpectation N L β (fun U => (v U) ^ 2) :=
  Real.sq_sqrt (wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _)

private theorem l2NormBeta_sub_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {v₁ v₂ : GaugeConfig N L → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    l2NormBeta β (fun U => v₁ U - v₂ U) ≤ l2NormBeta β v₁ + l2NormBeta β v₂ := by
  have hcs := wilsonExpectation_mul_sq_le β hv₁ hv₂
  have habs_le : |wilsonExpectation N L β (fun U => v₁ U * v₂ U)| ≤
      l2NormBeta β v₁ * l2NormBeta β v₂ := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _)] at h1
    exact h1
  have hsq_le :
      wilsonExpectation N L β (fun U => (v₁ U - v₂ U) ^ 2) ≤
        (l2NormBeta β v₁ + l2NormBeta β v₂) ^ 2 := by
    have hexp : (fun U => (v₁ U - v₂ U) ^ 2) =
        fun U => ((v₁ U) ^ 2 + (v₂ U) ^ 2) - 2 * (v₁ U * v₂ U) := by
      funext U; ring
    rw [hexp,
      wilsonExpectation_sub_cont β
        (f := fun U => (v₁ U) ^ 2 + (v₂ U) ^ 2)
        (g := fun U => 2 * (v₁ U * v₂ U))
        ((hv₁.pow 2).add (hv₂.pow 2))
        (continuous_const.mul (hv₁.mul hv₂)),
      wilsonExpectation_add β
        (f := fun U => (v₁ U) ^ 2) (g := fun U => (v₂ U) ^ 2)
        (hv₁.pow 2) (hv₂.pow 2),
      wilsonExpectation_const_mul]
    have hrhs : (l2NormBeta β v₁ + l2NormBeta β v₂) ^ 2 =
        (l2NormBeta β v₁) ^ 2 + (l2NormBeta β v₂) ^ 2 + 2 * (l2NormBeta β v₁ * l2NormBeta β v₂) := by
      ring
    rw [hrhs, l2NormBeta_sq, l2NormBeta_sq]
    linarith [(abs_le.mp habs_le).1]
  have hrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (add_nonneg (l2NormBeta_nonneg β v₁) (l2NormBeta_nonneg β v₂))] at hrt

private theorem l2NormBeta_project_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {v : GaugeConfig N L → ℝ} (hv : Continuous v) :
    l2NormBeta β (regionGibbsProject S β v) ≤ l2NormBeta β v := by
  apply Real.sqrt_le_sqrt
  have hp := wilsonExpectation_sq_eq_regionGibbs_pythagoras S β hv
  have hnn := wilsonExpectation_nonneg_of_pointwise β
    (f := fun U => (regionGibbsResidual S β v U) ^ 2) (fun _ => sq_nonneg _)
  linarith

private theorem l2NormBeta_residual_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {v : GaugeConfig N L → ℝ} (hv : Continuous v) :
    l2NormBeta β (regionGibbsResidual S β v) ≤ l2NormBeta β v := by
  apply Real.sqrt_le_sqrt
  have hp := wilsonExpectation_sq_eq_regionGibbs_pythagoras S β hv
  have hnn := wilsonExpectation_nonneg_of_pointwise β
    (f := fun U => (regionGibbsProject S β v U) ^ 2) (fun _ => sq_nonneg _)
  linarith

private noncomputable def blockSweep {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) : List (BlockGrid4D k) → (GaugeConfig N L → ℝ) → GaugeConfig N L → ℝ
  | [], v => v
  | z :: xs, v => blockSweep β xs (regionGibbsProject (overlapBlockLinks L k z) β v)

private theorem blockSweep_append {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (xs ys : List (BlockGrid4D k)) (v : GaugeConfig N L → ℝ) :
    blockSweep β (xs ++ ys) v = blockSweep β ys (blockSweep β xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons z xs ih => exact ih _

private theorem continuous_blockSweep {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (xs : List (BlockGrid4D k)) :
    ∀ {v : GaugeConfig N L → ℝ}, Continuous v → Continuous (blockSweep β xs v) := by
  induction xs with
  | nil => intro v hv; exact hv
  | cons z xs ih =>
      intro v hv
      exact ih (continuous_regionGibbsProject _ β hv)

private theorem blockSweep_gaugeTransform {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (xs : List (BlockGrid4D k)) :
    ∀ {v : GaugeConfig N L → ℝ},
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), v (gaugeTransform g U) = v U) →
      ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
        blockSweep β xs v (gaugeTransform g U) = blockSweep β xs v U := by
  induction xs with
  | nil => intro v hvg; exact hvg
  | cons z xs ih =>
      intro v hvg
      exact ih (regionGibbsProject_gaugeTransform (overlapBlockLinks L k z) β hvg)

private theorem wilsonExpectation_blockSweep {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (xs : List (BlockGrid4D k)) :
    ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      wilsonExpectation N L β (blockSweep β xs v) = wilsonExpectation N L β v := by
  induction xs with
  | nil => intro _ _; rfl
  | cons z xs ih =>
      intro v hv
      rw [blockSweep, ih (continuous_regionGibbsProject _ β hv),
        wilsonExpectation_regionGibbsProject _ β hv]

private noncomputable def sweepRemovedSqSum {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) : List (BlockGrid4D k) → (GaugeConfig N L → ℝ) → ℝ
  | [], _ => 0
  | z :: xs, v =>
      wilsonExpectation N L β
        (fun U => (regionGibbsResidual (overlapBlockLinks L k z) β v U) ^ 2) +
      sweepRemovedSqSum β xs (regionGibbsProject (overlapBlockLinks L k z) β v)

private theorem blockSweep_pythagoras {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (xs : List (BlockGrid4D k)) :
    ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      wilsonExpectation N L β (fun U => (blockSweep β xs v U) ^ 2) +
        sweepRemovedSqSum β xs v =
      wilsonExpectation N L β (fun U => (v U) ^ 2) := by
  induction xs with
  | nil => intro _ _; simp [blockSweep, sweepRemovedSqSum]
  | cons z xs ih =>
      intro v hv
      simp only [blockSweep, sweepRemovedSqSum]
      have hih := ih (continuous_regionGibbsProject (overlapBlockLinks L k z) β hv)
      have hpy := wilsonExpectation_sq_eq_regionGibbs_pythagoras
        (overlapBlockLinks L k z) β hv
      linarith

private noncomputable def sweepNeighborNormSum {N : ℕ} {L k : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (i : BlockGrid4D k) : List (BlockGrid4D k) → (GaugeConfig N L → ℝ) → ℝ
  | [], _ => 0
  | z :: xs, v =>
      (if gridRangeDist (z - i) = 1 then
        l2NormBeta β (regionGibbsResidual (overlapBlockLinks L k z) β v) else 0) +
      sweepNeighborNormSum β i xs (regionGibbsProject (overlapBlockLinks L k z) β v)

private noncomputable def sweepNeighborSqSum {N : ℕ} {L k : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (i : BlockGrid4D k) : List (BlockGrid4D k) → (GaugeConfig N L → ℝ) → ℝ
  | [], _ => 0
  | z :: xs, v =>
      (if gridRangeDist (z - i) = 1 then
        wilsonExpectation N L β
          (fun U => (regionGibbsResidual (overlapBlockLinks L k z) β v U) ^ 2) else 0) +
      sweepNeighborSqSum β i xs (regionGibbsProject (overlapBlockLinks L k z) β v)

private noncomputable def sweepNeighborCount {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (i : BlockGrid4D k) : List (BlockGrid4D k) → ℕ
  | [] => 0
  | z :: xs => (if gridRangeDist (z - i) = 1 then 1 else 0) + sweepNeighborCount i xs

private theorem sweepNeighborNormSum_nonneg {N : ℕ} {L k : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (i : BlockGrid4D k) (xs : List (BlockGrid4D k)) (v : GaugeConfig N L → ℝ) :
    0 ≤ sweepNeighborNormSum β i xs v := by
  induction xs generalizing v with
  | nil => simp [sweepNeighborNormSum]
  | cons z xs ih =>
      simp only [sweepNeighborNormSum]
      refine add_nonneg ?_ (ih _)
      split_ifs
      · exact l2NormBeta_nonneg β _
      · exact le_rfl

private theorem sweepNeighborSqSum_nonneg {N : ℕ} {L k : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (i : BlockGrid4D k) (xs : List (BlockGrid4D k)) (v : GaugeConfig N L → ℝ) :
    0 ≤ sweepNeighborSqSum β i xs v := by
  induction xs generalizing v with
  | nil => simp [sweepNeighborSqSum]
  | cons z xs ih =>
      simp only [sweepNeighborSqSum]
      refine add_nonneg ?_ (ih _)
      split_ifs
      · exact wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _
      · exact le_rfl

private theorem sweepNeighborNormSum_append {N : ℕ} {L k : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (i : BlockGrid4D k) (xs ys : List (BlockGrid4D k)) (v : GaugeConfig N L → ℝ) :
    sweepNeighborNormSum β i (xs ++ ys) v =
      sweepNeighborNormSum β i xs v + sweepNeighborNormSum β i ys (blockSweep β xs v) := by
  induction xs generalizing v with
  | nil => simp [sweepNeighborNormSum, blockSweep]
  | cons z xs ih =>
      simp only [List.cons_append, sweepNeighborNormSum, blockSweep]
      rw [ih]
      ring

private theorem l2NormBeta_residual_blockSweep_le_of_not_mem
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    (β : ℝ) (i : BlockGrid4D k) (xs : List (BlockGrid4D k)) (hnot : i ∉ xs) :
    ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
      l2NormBeta β (regionGibbsResidual (overlapBlockLinks L k i) β (blockSweep β xs v)) ≤
        l2NormBeta β (regionGibbsResidual (overlapBlockLinks L k i) β v) +
          sweepNeighborNormSum β i xs v := by
  induction xs with
  | nil =>
      intro v _
      simp [blockSweep, sweepNeighborNormSum]
  | cons z xs ih =>
      intro v hv
      have hzi : z ≠ i := fun h => hnot (by simp [h])
      have hnot' : i ∉ xs := fun h => hnot (by simp [h])
      set Pz := regionGibbsProject (overlapBlockLinks L k z) β v
      set Qz := regionGibbsResidual (overlapBlockLinks L k z) β v
      have hPz_cont : Continuous Pz := continuous_regionGibbsProject _ β hv
      have hQz_cont : Continuous Qz := continuous_regionGibbsResidual _ β hv
      simp only [blockSweep, sweepNeighborNormSum]
      refine le_trans (ih hnot' hPz_cont) ?_
      rw [← add_assoc]
      refine add_le_add ?_ le_rfl
      split_ifs with hd1
      · have hsub_eq :
            regionGibbsResidual (overlapBlockLinks L k i) β Pz =
              fun U => regionGibbsResidual (overlapBlockLinks L k i) β v U -
                regionGibbsResidual (overlapBlockLinks L k i) β Qz U := by
          funext U
          have hpz : Pz = fun U' => v U' - Qz U' := by
            funext U'; dsimp only [Pz, Qz]; unfold regionGibbsResidual; ring
          rw [hpz]
          unfold regionGibbsResidual
          rw [regionGibbsProject_sub (overlapBlockLinks L k i) β hv hQz_cont U]
          ring
        rw [hsub_eq]
        have htri := l2NormBeta_sub_le β
          (continuous_regionGibbsResidual (overlapBlockLinks L k i) β hv)
          (continuous_regionGibbsResidual (overlapBlockLinks L k i) β hQz_cont)
        have hres := l2NormBeta_residual_le (overlapBlockLinks L k i) β hQz_cont
        dsimp only [Qz] at htri hres
        linarith
      · rw [add_zero (l2NormBeta β (regionGibbsResidual (overlapBlockLinks L k i) β v))]
        have hd0 : gridRangeDist (z - i) ≠ 0 :=
          fun h0 => hzi (sub_eq_zero.mp ((gridRangeDist_eq_zero_iff (z - i)).mp h0))
        have hd2 : 2 ≤ gridRangeDist (i - z) := by
          have hneg : i - z = -(z - i) := (neg_sub z i).symm
          rw [hneg, gridRangeDist_neg]; omega
        have hdisj := arePlaquetteDisjoint_overlapBlockLinks_of_two_le hscale hd2
        have hcomm :
            regionGibbsResidual (overlapBlockLinks L k i) β Pz =
              regionGibbsProject (overlapBlockLinks L k z) β
                (regionGibbsResidual (overlapBlockLinks L k i) β v) := by
          funext U
          exact regionGibbsProject_residual_comm_of_plaquetteDisjoint hdisj β hv U
        rw [hcomm]
        exact l2NormBeta_project_le _ β (continuous_regionGibbsResidual _ β hv)

private theorem sweepNeighborNormSum_sq_le_count_mul_sqSum
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (i : BlockGrid4D k) (xs : List (BlockGrid4D k)) (v : GaugeConfig N L → ℝ) :
    (sweepNeighborNormSum β i xs v) ^ 2 ≤
      (sweepNeighborCount i xs : ℝ) * sweepNeighborSqSum β i xs v := by
  induction xs generalizing v with
  | nil => simp [sweepNeighborNormSum, sweepNeighborCount, sweepNeighborSqSum]
  | cons z xs ih =>
      set Pz := regionGibbsProject (overlapBlockLinks L k z) β v
      set Qz := regionGibbsResidual (overlapBlockLinks L k z) β v
      simp only [sweepNeighborNormSum, sweepNeighborCount, sweepNeighborSqSum]
      have hih := ih Pz
      by_cases hd1 : gridRangeDist (z - i) = 1
      · simp only [hd1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        set a := l2NormBeta β Qz
        set s := sweepNeighborNormSum β i xs Pz
        set c : ℝ := (sweepNeighborCount i xs : ℝ)
        set S := sweepNeighborSqSum β i xs Pz
        have ha2 : a ^ 2 = wilsonExpectation N L β (fun U => (Qz U) ^ 2) := l2NormBeta_sq β Qz
        rw [← ha2]
        have hc_nn : 0 ≤ c := Nat.cast_nonneg _
        -- `(a + s)² ≤ (1 + c) (a² + S)` since `(1 + c)(a² + S) - (a + s)² = (c a² - 2 a s + s²) + (1 + c)(S - s²/c?)`:
        -- simpler: `c * a² - 2 * a * s + S ≥ c * a² - 2 * a * s + s² / c` or multiply by `c`:
        by_cases hc0 : c = 0
        · rw [hc0] at hih ⊢
          have hs0 : s = 0 := by
            nlinarith [sweepNeighborNormSum_nonneg β i xs Pz]
          have hS_nn : 0 ≤ S := sweepNeighborSqSum_nonneg β i xs Pz
          rw [hs0]; nlinarith
        · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
          have hcs_step : 0 ≤ c * (1 + c) * (a ^ 2 + S) - c * (a + s) ^ 2 := by
            have hident :
                c * (1 + c) * (a ^ 2 + S) - c * (a + s) ^ 2 =
                (c * a - s) ^ 2 + (1 + c) * (c * S - s ^ 2) := by ring
            rw [hident]
            refine add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          have hpos_diff : 0 ≤ (1 + c) * (a ^ 2 + S) - (a + s) ^ 2 := by
            have hrew : c * ((1 + c) * (a ^ 2 + S) - (a + s) ^ 2) =
                c * (1 + c) * (a ^ 2 + S) - c * (a + s) ^ 2 := by ring
            exact nonneg_of_mul_nonneg_right (by linarith) hc_pos
          linarith
      · simp only [hd1, ↓reduceIte, zero_add]
        exact hih

private theorem sweepNeighborCount_le_thirty {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 2 < k μ) (i : BlockGrid4D k)
    {xs : List (BlockGrid4D k)} (hnodup : xs.Nodup) :
    sweepNeighborCount i xs ≤ 30 := by
  classical
  have heq_card :
      sweepNeighborCount i xs =
        (xs.toFinset.filter (fun z : BlockGrid4D k => gridRangeDist (z - i) = 1)).card := by
    induction xs with
    | nil => simp [sweepNeighborCount]
    | cons z xs ih =>
        rcases List.nodup_cons.mp hnodup with ⟨hz_not, hnodup'⟩
        simp only [sweepNeighborCount, ih hnodup', List.toFinset_cons, Finset.filter_insert]
        have hz_not_fs : z ∉ xs.toFinset.filter (fun w => gridRangeDist (w - i) = 1) := by
          simp [hz_not]
        split_ifs
        · rw [Finset.card_insert_of_notMem hz_not_fs, add_comm]
        · rw [zero_add]
  rw [heq_card]
  have hsub_le :
      (xs.toFinset.filter (fun z : BlockGrid4D k => gridRangeDist (z - i) = 1)).card ≤
      (Finset.univ.filter (fun z : BlockGrid4D k => gridRangeDist (z - i) = 1)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have hbij30 :
      (Finset.univ.filter (fun z : BlockGrid4D k => gridRangeDist (z - i) = 1)).card =
      (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d = 1)).card := by
    refine Finset.card_bij (fun z _ => z - i)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun z₁ _ z₂ _ h => sub_left_inj.mp h)
      (fun d hd => ⟨d + i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hd).2]⟩,
        by simp⟩)
  rw [hbij30, card_gridRangeDist_eq_one hk] at hsub_le
  exact hsub_le

private theorem sum_univ_sweepNeighborSqSum_eq
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 2 < k μ) (β : ℝ) (xs : List (BlockGrid4D k)) (v : GaugeConfig N L → ℝ) :
    (∑ i : BlockGrid4D k, sweepNeighborSqSum β i xs v) =
      30 * sweepRemovedSqSum β xs v := by
  induction xs generalizing v with
  | nil => simp [sweepNeighborSqSum, sweepRemovedSqSum]
  | cons z xs ih =>
      simp only [sweepNeighborSqSum, sweepRemovedSqSum, Finset.sum_add_distrib, ih]
      have hcnt30 :
          (∑ i : BlockGrid4D k,
            if gridRangeDist (z - i) = 1 then
              wilsonExpectation N L β
                (fun U => (regionGibbsResidual (overlapBlockLinks L k z) β v U) ^ 2)
            else 0) =
          30 * wilsonExpectation N L β
            (fun U => (regionGibbsResidual (overlapBlockLinks L k z) β v U) ^ 2) := by
        classical
        set c := wilsonExpectation N L β
          (fun U => (regionGibbsResidual (overlapBlockLinks L k z) β v U) ^ 2)
        have hrew :
            (∑ i : BlockGrid4D k, if gridRangeDist (z - i) = 1 then c else 0) =
            ((Finset.univ.filter (fun i : BlockGrid4D k => gridRangeDist (z - i) = 1)).card : ℝ) *
              c := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard :
            (Finset.univ.filter (fun i : BlockGrid4D k => gridRangeDist (z - i) = 1)).card = 30 := by
          rw [← card_gridRangeDist_eq_one hk]
          refine Finset.card_bij (fun i _ => z - i)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
            (fun i₁ _ i₂ _ h => sub_right_inj.mp h)
            (fun d hd => ⟨z - d,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by rw [sub_sub_cancel]; exact (Finset.mem_filter.mp hd).2⟩,
              sub_sub_cancel z d⟩)
        rw [hrew, hcard]; norm_num
      rw [hcnt30]; ring

/-- **30-Neighbor Arbitrary-Order Detectability Contraction for Spatial Boundary Collars**:
Under `HasJointPatchShellCoercivity N L k β θ` with `0 < jointPatchShellGap θ`, `∀ μ, 40 ≤ k μ`,
`∀ μ, 5 ∣ k μ`, `∀ μ, 20 * k μ ≤ L μ`, `L 0 = 2 * M`, `k₁ + ℓ = k₂ ≤ M`, and
`9 * L 0 < 5 * k 0 * ℓ`, every pair of continuous globally `SU(N)` gauge-invariant observables on
the two folded 3D spatial boundary collars satisfies `HasSpatialBoundarySliceCovarianceDecay` with
universal contraction factor `jointPatchShellCollarContraction θ = (1 + γ(θ) / 900)^{-1/2} < 1`. -/
theorem hasSpatialBoundarySliceCovarianceDecay_of_jointPatchShell
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {M k₁ k₂ ℓ : ℕ} (heven : L 0 = 2 * M) (hk₂_eq : k₁ + ℓ = k₂) (hk₂_le : k₂ ≤ M)
    (hsep : 9 * L 0 < 5 * k 0 * ℓ)
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (hscale : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    {β θ : ℝ} (hJ : HasJointPatchShellCoercivity N L k β θ)
    (hγ : 0 < jointPatchShellGap θ) :
    HasSpatialBoundarySliceCovarianceDecay N L M k₁ k₂ β
      (jointPatchShellCollarContraction θ) := by
  classical
  have hk2 : ∀ μ : Fin 4, 2 < k μ := fun μ => by have := hk μ; omega
  intro h g hh hg hhg hgg hh_supp hg_supp
  set μh := wilsonExpectation N L β h
  set μg := wilsonExpectation N L β g
  let f₀ : GaugeConfig N L → ℝ := fun U => h U - μh
  let g₀ : GaugeConfig N L → ℝ := fun U => g U - μg
  have hf₀_cont : Continuous f₀ := hh.sub continuous_const
  have hg₀_cont : Continuous g₀ := hg.sub continuous_const
  have hf₀_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      f₀ (gaugeTransform γ U) = f₀ U := fun γ U => by dsimp only [f₀]; rw [hhg γ U]
  have hf₀_mean : wilsonExpectation N L β f₀ = 0 := by
    dsimp only [f₀]
    rw [wilsonExpectation_sub_cont β hh continuous_const]
    have hc : wilsonExpectation N L β (fun _ => μh) = μh := by
      let U₀ : GaugeConfig N L := fun _ => 1
      rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun _ => μh) U₀,
        regionGibbsProject_const]
    rw [hc, sub_self]
  -- Partition `BlockGrid4D k` into blocks `S₁` missing collar `k₁` and blocks `S₂` touching collar `k₁`
  let misses₁ (z : BlockGrid4D k) : Prop :=
    ∀ e ∈ overlapBlockLinks L k z, ¬IsFoldedBoundarySpatialLink M k₁ e
  let S₁ : Finset (BlockGrid4D k) := Finset.univ.filter misses₁
  let S₂ : Finset (BlockGrid4D k) := Finset.univ.filter (fun z => ¬misses₁ z)
  have hdisj_S : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro z _ hz1 hz2; exact hz2 hz1
  have hunion_S : S₁ ∪ S₂ = Finset.univ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
    exact iff_true_intro (em (misses₁ z))
  let zs : List (BlockGrid4D k) := S₁.toList ++ S₂.toList
  have hzs_nodup : zs.Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList S₁, Finset.nodup_toList S₂, fun z hz1 z' hz2 hzz => ?_⟩
    subst hzz
    rw [Finset.mem_toList] at hz1 hz2
    exact Finset.disjoint_left.mp hdisj_S hz1 hz2
  have hzs_mem : ∀ i : BlockGrid4D k, i ∈ zs := by
    intro i
    have hi : i ∈ S₁ ∪ S₂ := by rw [hunion_S]; exact Finset.mem_univ i
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact List.mem_append_left _ (Finset.mem_toList.mpr hi1)
    · exact List.mem_append_right _ (Finset.mem_toList.mpr hi2)
  set fm := blockSweep β zs f₀
  have hfm_cont : Continuous fm := continuous_blockSweep β zs hf₀_cont
  have hfm_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      fm (gaugeTransform γ U) = fm U := blockSweep_gaugeTransform β zs hf₀_gauge
  have hfm_mean : wilsonExpectation N L β fm = 0 := by
    rw [wilsonExpectation_blockSweep β zs hf₀_cont, hf₀_mean]
  -- Step A: `Cov_β(h, g) = 𝔼_β[fm * g₀]`
  have hS₁_fix : ∀ xs : List (BlockGrid4D k),
      (∀ z ∈ xs, misses₁ z) → blockSweep β xs f₀ = f₀ := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons z xs ih =>
        intro hxs
        have hz : misses₁ z := hxs z (by simp)
        have hPz_f0 : regionGibbsProject (overlapBlockLinks L k z) β f₀ = f₀ := by
          funext U
          refine regionGibbsProject_of_compl _ β (fun U₁ U₂ heq => ?_) U
          dsimp only [f₀]
          rw [hh_supp U₁ U₂ fun e he1 => heq e fun hez => hz e hez he1]
        rw [blockSweep, hPz_f0]
        exact ih fun w hw => hxs w (by simp [hw])
  have hS₂_adj : ∀ xs : List (BlockGrid4D k),
      (∀ z ∈ xs, ¬misses₁ z) →
      ∀ {v : GaugeConfig N L → ℝ}, Continuous v →
        wilsonExpectation N L β (fun U => blockSweep β xs v U * g₀ U) =
          wilsonExpectation N L β (fun U => v U * g₀ U) := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons z xs ih =>
        intro hxs v hv
        have hz_touch : ¬misses₁ z := hxs z (by simp)
        dsimp only [misses₁] at hz_touch
        push Not at hz_touch
        rcases hz_touch with ⟨e₁, he₁_blk, hc₁⟩
        have hz_miss₂ : ∀ e₂ ∈ overlapBlockLinks L k z, ¬IsFoldedBoundarySpatialLink M k₂ e₂ :=
          fun e₂ he₂_blk hc₂ =>
            not_both_foldedBoundarySpatialCollars_of_mem_overlapBlockLinks
              heven hk₂_eq hk₂_le hsep z he₁_blk he₂_blk hc₁ hc₂
        have hPz_g0 : regionGibbsProject (overlapBlockLinks L k z) β g₀ = g₀ := by
          funext U
          refine regionGibbsProject_of_compl _ β (fun U₁ U₂ heq => ?_) U
          dsimp only [g₀]
          rw [hg_supp U₁ U₂ fun e he2 => heq e fun hez => hz_miss₂ e hez he2]
        rw [blockSweep,
          ih (fun w hw => hxs w (by simp [hw])) (continuous_regionGibbsProject _ β hv),
          wilsonExpectation_mul_regionGibbsProject (overlapBlockLinks L k z) β hv hg₀_cont]
        have h2 := wilsonExpectation_mul_regionGibbsProject (overlapBlockLinks L k z) β hg₀_cont hv
        rw [hPz_g0] at h2 ⊢
        calc wilsonExpectation N L β
              (fun U => regionGibbsProject (overlapBlockLinks L k z) β v U * g₀ U)
            = wilsonExpectation N L β
                (fun U => g₀ U * regionGibbsProject (overlapBlockLinks L k z) β v U) := by
              congr 1; funext _; ring
          _ = wilsonExpectation N L β (fun U => g₀ U * v U) := h2.symm
          _ = wilsonExpectation N L β (fun U => v U * g₀ U) := by
              congr 1; funext _; ring
  have hcov_eq : wilsonCovariance N L β h g = wilsonExpectation N L β (fun U => fm U * g₀ U) := by
    unfold wilsonCovariance
    change wilsonExpectation N L β (fun U => f₀ U * g₀ U) = _
    dsimp only [fm, zs]
    rw [blockSweep_append,
      hS₁_fix S₁.toList (fun z hz => (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2),
      hS₂_adj S₂.toList (fun z hz => (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2) hf₀_cont]
  -- Step B & C: For every `i : BlockGrid4D k`, `‖Q_i fm‖² ≤ 30 * sweepNeighborSqSum β i zs f₀`
  have hper_block :
      ∀ i : BlockGrid4D k,
        wilsonExpectation N L β
          (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β fm U) ^ 2) ≤
        30 * sweepNeighborSqSum β i zs f₀ := by
    intro i
    rcases List.append_of_mem (hzs_mem i) with ⟨pre, post, hzs_split⟩
    have hnodup_split : (pre ++ i :: post).Nodup := hzs_split ▸ hzs_nodup
    have hi_not_post : i ∉ post :=
      (List.nodup_cons.mp (List.nodup_append.mp hnodup_split).2.1).1
    have hfm_split : fm = blockSweep β post
        (regionGibbsProject (overlapBlockLinks L k i) β (blockSweep β pre f₀)) := by
      dsimp only [fm]
      rw [hzs_split, blockSweep_append]
      rfl
    set v_after := regionGibbsProject (overlapBlockLinks L k i) β (blockSweep β pre f₀)
    have hv_after_cont : Continuous v_after :=
      continuous_regionGibbsProject _ β (continuous_blockSweep β pre hf₀_cont)
    have hQi_zero : l2NormBeta β (regionGibbsResidual (overlapBlockLinks L k i) β v_after) = 0 := by
      unfold l2NormBeta
      dsimp only [v_after]
      simp_rw [regionGibbsResidual_project_eq_zero, zero_pow (by decide : 2 ≠ 0)]
      have h0 : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 := by funext _; ring
      rw [h0, wilsonExpectation_const_mul, zero_mul, Real.sqrt_zero]
    have hnorm_le_post :
        l2NormBeta β (regionGibbsResidual (overlapBlockLinks L k i) β fm) ≤
          sweepNeighborNormSum β i post v_after := by
      rw [hfm_split]
      have h := l2NormBeta_residual_blockSweep_le_of_not_mem hscale β i post hi_not_post
        hv_after_cont
      rw [hQi_zero, zero_add] at h
      exact h
    have hpost_le_full :
        sweepNeighborNormSum β i post v_after ≤ sweepNeighborNormSum β i zs f₀ := by
      rw [hzs_split, sweepNeighborNormSum_append]
      dsimp only [sweepNeighborNormSum, v_after]
      have hd0 : gridRangeDist (i - i) ≠ 1 := by
        rw [sub_self, gridRangeDist_zero]; decide
      have hite0 :
          (if gridRangeDist (i - i) = 1 then
            l2NormBeta β (regionGibbsResidual (overlapBlockLinks L k i) β (blockSweep β pre f₀))
          else 0) = 0 := ite_eq_right_iff.mpr fun h => absurd h hd0
      linarith [hite0, sweepNeighborNormSum_nonneg β i pre f₀]
    have hnorm_le_full := le_trans hnorm_le_post hpost_le_full
    have hsq_le :
        (l2NormBeta β (regionGibbsResidual (overlapBlockLinks L k i) β fm)) ^ 2 ≤
          (sweepNeighborNormSum β i zs f₀) ^ 2 :=
      pow_le_pow_left₀ (l2NormBeta_nonneg β _) hnorm_le_full 2
    rw [l2NormBeta_sq] at hsq_le
    refine le_trans hsq_le (le_trans (sweepNeighborNormSum_sq_le_count_mul_sqSum β i zs f₀) ?_)
    have hcnt30 : (sweepNeighborCount i zs : ℝ) ≤ 30 := by
      exact_mod_cast sweepNeighborCount_le_thirty hk2 i hzs_nodup
    have hsqSum_nn : 0 ≤ sweepNeighborSqSum β i zs f₀ := sweepNeighborSqSum_nonneg β i zs f₀
    exact mul_le_mul_of_nonneg_right hcnt30 hsqSum_nn
  -- Step D: Combine `γ ‖fm‖² ≤ ⟨fm, H fm⟩ ≤ 900 (‖f₀‖² - ‖fm‖²)` with Cauchy–Schwarz!
  have hDir_fm :
      wilsonExpectation N L β (fun U => fm U * auxBlockHamiltonian L k β fm U) ≤
        900 * (wilsonExpectation N L β (fun U => (f₀ U) ^ 2) -
          wilsonExpectation N L β (fun U => (fm U) ^ 2)) := by
    have hdir_eq :
        wilsonExpectation N L β (fun U => fm U * auxBlockHamiltonian L k β fm U) =
          ∑ i : BlockGrid4D k,
            wilsonExpectation N L β
              (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β fm U) ^ 2) := by
      have hpt : (fun U => fm U * auxBlockHamiltonian L k β fm U) =
          fun U => ∑ i : BlockGrid4D k,
            regionGibbsResidual (overlapBlockLinks L k i) β fm U * fm U := by
        funext U; unfold auxBlockHamiltonian; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hpt, wilsonExpectation_finsetSum_cont β Finset.univ
        (fun i U => regionGibbsResidual (overlapBlockLinks L k i) β fm U * fm U)
        (fun i _ => (continuous_regionGibbsResidual _ β hfm_cont).mul hfm_cont)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [sq] using
        wilsonExpectation_mul_regionGibbsResidual (overlapBlockLinks L k i) β hfm_cont hfm_cont
    rw [hdir_eq]
    have hsum_le :
        (∑ i : BlockGrid4D k,
          wilsonExpectation N L β
            (fun U => (regionGibbsResidual (overlapBlockLinks L k i) β fm U) ^ 2)) ≤
        30 * ∑ i : BlockGrid4D k, sweepNeighborSqSum β i zs f₀ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hper_block i
    rw [sum_univ_sweepNeighborSqSum_eq hk2 β zs f₀] at hsum_le
    have hpyth_zs := blockSweep_pythagoras β zs hf₀_cont
    dsimp only [fm] at hsum_le ⊢
    linarith
  have hboot := auxBlockHamiltonian_dirichlet_ge_of_sq_ge (L := L) (k := k) (β := β) hγ
    (fun v hv hvg => auxBlockHamiltonian_sq_ge_of_jointPatchShell hk hdvd hscale hJ hv hvg)
    hfm_cont hfm_gauge hfm_mean
  have hfm_contract :
      wilsonExpectation N L β (fun U => (fm U) ^ 2) ≤
        (jointPatchShellCollarContraction θ) ^ 2 *
          wilsonExpectation N L β (fun U => (f₀ U) ^ 2) := by
    have hq_sq :
        (jointPatchShellCollarContraction θ) ^ 2 =
          (1 : ℝ) / (1 + jointPatchShellGap θ / 900) := by
      unfold jointPatchShellCollarContraction
      exact Real.sq_sqrt (by positivity)
    rw [hq_sq]
    have hden_pos : 0 < 1 + jointPatchShellGap θ / 900 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith [hboot, hDir_fm]
  have hcs_cov := wilsonExpectation_mul_sq_le β hfm_cont hg₀_cont
  have hVg_nn : 0 ≤ wilsonVariance N L β g :=
    wilsonExpectation_nonneg_of_pointwise β fun _ => sq_nonneg _
  rw [hcov_eq]
  calc (wilsonExpectation N L β (fun U => fm U * g₀ U)) ^ 2
      ≤ wilsonExpectation N L β (fun U => (fm U) ^ 2) *
          wilsonExpectation N L β (fun U => (g₀ U) ^ 2) := hcs_cov
    _ = wilsonExpectation N L β (fun U => (fm U) ^ 2) * wilsonVariance N L β g := rfl
    _ ≤ ((jointPatchShellCollarContraction θ) ^ 2 * wilsonVariance N L β h) *
          wilsonVariance N L β g :=
        mul_le_mul_of_nonneg_right hfm_contract hVg_nn
    _ = (jointPatchShellCollarContraction θ) ^ 2 *
          wilsonVariance N L β h * wilsonVariance N L β g := by ring

/-- **Full 4D Centered Gauge-Invariant Slab Covariance Decay from Overlapping-Block Joint
Patch-Shell Coercivity `(J)`**:
Combines `hasSpatialBoundarySliceCovarianceDecay_of_jointPatchShell` with
`hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices` (`CenterNeutralClusterGap`)
to upgrade local finite-patch `(J)` (`9,031` overlapping blocks) directly to full 4D bulk
`HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β (jointPatchShellCollarContraction θ)`
at separation `ℓ ≥ 2` whenever `9 * L 0 < 5 * k 0 * ℓ`. -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {M ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ)
    (hsep : 9 * L 0 < 5 * k 0 * ℓ)
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (hscale : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    {β θ : ℝ} (hJ : HasJointPatchShellCoercivity N L k β θ)
    (hγ : 0 < jointPatchShellGap θ) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (jointPatchShellCollarContraction θ) :=
  hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices heven hℓ β _
    fun s hs =>
      hasSpatialBoundarySliceCovarianceDecay_of_jointPatchShell heven
        (by rw [Nat.succ_mul]) hs hsep hk hdvd hscale hJ hγ


/-! ### Concrete Instantiation of `WilsonOverlappingProjectorFamily` by 4D Range-Metric Block Gibbs Expectations -/

/-- Concrete instantiation of `WilsonOverlappingProjectorFamily` (`JointPatchShellDetectabilityAndBoxFlowContinuumBridge`)
by the exact 4D `SU(N)` overlapping-block conditional Gibbs expectations
`P_t = regionGibbsProject (overlapBlockLinks L k (idx t)) β` along any enumeration
`idx : Fin m → BlockGrid4D k`. -/
noncomputable def overlapBlockProjectorFamily
    (N : ℕ) (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ)
    {m : ℕ} (idx : Fin m → BlockGrid4D k) :
    WilsonOverlappingProjectorFamily N L β m where
  P t := regionGibbsProject (overlapBlockLinks L k (idx t)) β
  cont _ {_} hf := continuous_regionGibbsProject _ β hf
  map_sub _ {_ _} hf hg := funext (regionGibbsProject_sub _ β hf hg)
  map_const _ c := funext (regionGibbsProject_const _ β c)
  idem _ {f} _ := funext (regionGibbsProject_idem _ β f)
  symm t {f g} hf hg := by
    rw [wilsonExpectation_mul_regionGibbsProject (overlapBlockLinks L k (idx t)) β hf hg]
    have h2 := wilsonExpectation_mul_regionGibbsProject (overlapBlockLinks L k (idx t)) β hg hf
    have hc1 :
        (fun U => f U * regionGibbsProject (overlapBlockLinks L k (idx t)) β g U) =
          fun U => regionGibbsProject (overlapBlockLinks L k (idx t)) β g U * f U := by
      funext _; ring
    have hc2 :
        (fun U =>
          regionGibbsProject (overlapBlockLinks L k (idx t)) β f U *
            regionGibbsProject (overlapBlockLinks L k (idx t)) β g U) =
          fun U =>
            regionGibbsProject (overlapBlockLinks L k (idx t)) β g U *
              regionGibbsProject (overlapBlockLinks L k (idx t)) β f U := by
      funext _; ring
    rw [hc1, h2, hc2]

/-- Exact range-1 nearest-neighbor conflict predicate (`gridRangeDist (idx i - idx t) = 1`) for
`overlapBlockProjectorFamily`. -/
noncomputable def overlapBlockConflictBool
    {k : Fin 4 → ℕ} {m : ℕ} (idx : Fin m → BlockGrid4D k) (i t : Fin m) : Bool :=
  decide (gridRangeDist (idx i - idx t) = 1)

theorem overlapBlockProjectorFamily_Q_eq
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {m : ℕ} (idx : Fin m → BlockGrid4D k) (t : Fin m) (f : GaugeConfig N L → ℝ) :
    (overlapBlockProjectorFamily N L k β idx).Q t f =
      regionGibbsResidual (overlapBlockLinks L k (idx t)) β f := rfl

theorem overlapBlockProjectorFamily_H_eq_auxBlockHamiltonian
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] (β : ℝ)
    {m : ℕ} (idx : Fin m ≃ BlockGrid4D k) (f : GaugeConfig N L → ℝ) :
    (overlapBlockProjectorFamily N L k β idx).H f = auxBlockHamiltonian L k β f := by
  funext U
  dsimp only [WilsonOverlappingProjectorFamily.H, WilsonOverlappingProjectorFamily.Q,
    overlapBlockProjectorFamily, auxBlockHamiltonian, regionGibbsResidual]
  exact Equiv.sum_comp idx fun z => f U - regionGibbsProject (overlapBlockLinks L k z) β f U

theorem overlapBlockProjectorFamily_comm_of_conflict_false
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν) (β : ℝ)
    {m : ℕ} {idx : Fin m → BlockGrid4D k} (hinj : Function.Injective idx)
    (i t : Fin m) (hne : i ≠ t) (hconf : overlapBlockConflictBool idx i t = false)
    {g : GaugeConfig N L → ℝ} (hg : Continuous g) :
    (overlapBlockProjectorFamily N L k β idx).Q i ((overlapBlockProjectorFamily N L k β idx).P t g) =
      (overlapBlockProjectorFamily N L k β idx).P t ((overlapBlockProjectorFamily N L k β idx).Q i g) := by
  have hne_idx : idx i ≠ idx t := fun h => hne (hinj h)
  have hd0 : gridRangeDist (idx i - idx t) ≠ 0 :=
    fun h0 => hne_idx (sub_eq_zero.mp ((gridRangeDist_eq_zero_iff _).mp h0))
  have hd1 : gridRangeDist (idx i - idx t) ≠ 1 := by
    unfold overlapBlockConflictBool at hconf
    exact of_decide_eq_false hconf
  have hd2 : 2 ≤ gridRangeDist (idx i - idx t) := by omega
  have hdisj := arePlaquetteDisjoint_overlapBlockLinks_of_two_le hscale hd2
  funext U
  exact regionGibbsProject_residual_comm_of_plaquetteDisjoint hdisj β hg U

theorem overlapBlockConflictBool_degree_le_thirty
    {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (hk : ∀ μ : Fin 4, 2 < k μ)
    {m : ℕ} {idx : Fin m → BlockGrid4D k} (hinj : Function.Injective idx) (i : Fin m) :
    (Finset.univ.filter (fun t : Fin m => overlapBlockConflictBool idx i t)).card ≤ 30 ∧
      (Finset.univ.filter (fun t : Fin m => overlapBlockConflictBool idx t i)).card ≤ 30 := by
  classical
  have hout :
      (Finset.univ.filter (fun t : Fin m => overlapBlockConflictBool idx i t)).card ≤
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d = 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => idx i - idx t)
      (fun t ht => ?_) (fun t₁ _ t₂ _ h => hinj (sub_right_inj.mp h))
    have hc : overlapBlockConflictBool idx i t = true := (Finset.mem_filter.mp ht).2
    unfold overlapBlockConflictBool at hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hc⟩
  have hin :
      (Finset.univ.filter (fun t : Fin m => overlapBlockConflictBool idx t i)).card ≤
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d = 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => idx t - idx i)
      (fun t ht => ?_) (fun t₁ _ t₂ _ h => hinj (sub_left_inj.mp h))
    have hc : overlapBlockConflictBool idx t i = true := (Finset.mem_filter.mp ht).2
    unfold overlapBlockConflictBool at hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hc⟩
  rw [card_gridRangeDist_eq_one hk] at hout hin
  exact ⟨hout, hin⟩


/-! ## Section 5: Paired `(J) + (U)` Continuum 4D `SU(N)` Osterwalder–Schrader Mass-Gap Sandwich -/

/-- Canonical `5`-divisible periodic block-grid count `k_ν = 5 * max 1 ⌈L_ν / (5 * b)⌉` at lattice
block scale `b : ℕ` (`20261220T172419Z-w-7ad3.md`, §3). -/
def canonicalBlockGridCount (b : ℕ) (L : Fin 4 → ℕ) (ν : Fin 4) : ℕ :=
  5 * max 1 ((L ν + (5 * b - 1)) / (5 * b))

instance instNeZeroCanonicalBlockGridCount (b : ℕ) (L : Fin 4 → ℕ) (ν : Fin 4) :
    NeZero (canonicalBlockGridCount b L ν) :=
  ⟨by unfold canonicalBlockGridCount; omega⟩

theorem canonicalBlockGridCount_properties {b : ℕ} (hb : 24 ≤ b)
    {L : Fin 4 → ℕ} (hL : ∀ ν : Fin 4, 40 * b ≤ L ν) :
    (∀ ν : Fin 4, 40 ≤ canonicalBlockGridCount b L ν) ∧
    (∀ ν : Fin 4, 5 ∣ canonicalBlockGridCount b L ν) ∧
    (∀ ν : Fin 4, 20 * canonicalBlockGridCount b L ν ≤ L ν) ∧
    (∀ ν : Fin 4, L ν ≤ b * canonicalBlockGridCount b L ν) := by
  have hb5_pos : 0 < 5 * b := by omega
  have hq8_all : ∀ ν : Fin 4, 8 ≤ (L ν + (5 * b - 1)) / (5 * b) := fun ν => by
    have h40 := hL ν
    rw [Nat.le_div_iff_mul_le hb5_pos]; omega
  have hmax_eq : ∀ ν : Fin 4,
      canonicalBlockGridCount b L ν = 5 * ((L ν + (5 * b - 1)) / (5 * b)) := fun ν => by
    unfold canonicalBlockGridCount
    rw [max_eq_right (by have := hq8_all ν; omega)]
  refine ⟨fun ν => ?_, fun ν => ⟨_, rfl⟩, fun ν => ?_, fun ν => ?_⟩
  · rw [hmax_eq ν]; have := hq8_all ν; omega
  · rw [hmax_eq ν]
    set q : ℕ := (L ν + (5 * b - 1)) / (5 * b)
    set r : ℕ := (L ν + (5 * b - 1)) % (5 * b)
    have hq8 : (8 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq8_all ν
    have hbZ : (24 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hmod : 5 * b * q + r = L ν + (5 * b - 1) := Nat.div_add_mod (L ν + (5 * b - 1)) (5 * b)
    have h1 : 1 ≤ 5 * b := hb5_pos
    have hmodZ : (5 : ℤ) * (b : ℤ) * (q : ℤ) + (r : ℤ) = (L ν : ℤ) + (5 * (b : ℤ) - 1) := by
      exact_mod_cast hmod
    have hrZ : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
    have hgoalZ : (20 : ℤ) * (5 * (q : ℤ)) ≤ (L ν : ℤ) := by
      have hprod : (20 : ℤ) * 7 ≤ (5 * (b : ℤ) - 100) * ((q : ℤ) - 1) := by nlinarith
      linarith
    exact_mod_cast hgoalZ
  · rw [hmax_eq ν]
    set q : ℕ := (L ν + (5 * b - 1)) / (5 * b)
    set r : ℕ := (L ν + (5 * b - 1)) % (5 * b)
    have hmod : 5 * b * q + r = L ν + (5 * b - 1) := Nat.div_add_mod (L ν + (5 * b - 1)) (5 * b)
    have hrem : r < 5 * b := Nat.mod_lt (L ν + (5 * b - 1)) hb5_pos
    have h1 : 1 ≤ 5 * b := hb5_pos
    have hmodZ : (5 : ℤ) * (b : ℤ) * (q : ℤ) + (r : ℤ) = (L ν : ℤ) + (5 * (b : ℤ) - 1) := by
      exact_mod_cast hmod
    have hremZ : (r : ℤ) ≤ 5 * (b : ℤ) - 1 := by
      have hltZ : (r : ℤ) < 5 * (b : ℤ) := by exact_mod_cast hrem
      omega
    have hgoalZ : (L ν : ℤ) ≤ (b : ℤ) * (5 * (q : ℤ)) := by linarith
    exact_mod_cast hgoalZ

/-- Finite-lattice OS norm non-collapse from bounded-variance positive-time window overlap `(U)`:
if `F` is an `IsMultiTimePosWindowObservable r F` on `L 0 = 2 * M` (`m + r ≤ M`) with
`wilsonVariance N L β F ≤ 1` and `c_uv ≤ osCorrelator N L β F m` (`0 ≤ c_uv`), then
`c_uv ^ 2 ≤ osCorrelator N L β F 0 ∧ osCorrelator N L β F 0 ≤ 1`. -/
theorem osCorrelator_zero_sandwich_of_boundedVariance_and_stepFloor
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r m : ℕ}
    (heven : L 0 = 2 * M) (hmr : m + r ≤ M)
    (β : ℝ) {c_uv : ℝ} (hc_nn : 0 ≤ c_uv)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    (hvar : wilsonVariance N L β F ≤ 1)
    (hstep : c_uv ≤ osCorrelator N L β F m) :
    c_uv ^ 2 ≤ osCorrelator N L β F 0 ∧ osCorrelator N L β F 0 ≤ 1 := by
  have hos_le_var : ∀ τ : ℕ, osCorrelator N L β F τ ≤ 1 := by
    intro τ
    exact le_trans (osCorrelator_le_wilsonVariance β hF.continuous τ) hvar
  have hC0_nn : 0 ≤ osCorrelator N L β F 0 := by
    have h := (osCorrelator_hankel_sampled_complex_nonneg heven β hF
      (K := 0) (fun _ => 0) (fun _ => by omega) (fun _ => 1)).2
    simpa using h
  have hC2m_nn : 0 ≤ osCorrelator N L β F (2 * m) := by
    have h := (osCorrelator_hankel_sampled_complex_nonneg heven β hF
      (K := 0) (fun _ => m) (fun _ => hmr) (fun _ => 1)).2
    have h2m : m + m = 2 * m := by omega
    simpa [h2m] using h
  have hhankel2 :
      (osCorrelator N L β F m) ^ 2 ≤
        osCorrelator N L β F 0 * osCorrelator N L β F (2 * m) := by
    let τs : Fin 2 → ℕ := ![0, m]
    have hτs : ∀ j : Fin 2, τs j + r ≤ M := fun j => by
      fin_cases j <;> (dsimp [τs]; omega)
    have hquad : ∀ x y : ℝ,
        0 ≤ x ^ 2 * osCorrelator N L β F 0 +
          2 * x * y * osCorrelator N L β F m +
          y ^ 2 * osCorrelator N L β F (2 * m) := by
      intro x y
      let cs : Fin 2 → ℂ := ![(x : ℂ), (y : ℂ)]
      have hre := (osCorrelator_hankel_sampled_complex_nonneg heven β hF τs hτs cs).2
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hre
      have h2m : m + m = 2 * m := by omega
      simp only [τs, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_add, add_zero, h2m, Complex.star_def, Complex.conj_ofReal] at hre
      have hre_eq :
          (((x : ℂ) * (x : ℂ) * (osCorrelator N L β F 0 : ℂ) +
              (x : ℂ) * (y : ℂ) * (osCorrelator N L β F m : ℂ)) +
            ((y : ℂ) * (x : ℂ) * (osCorrelator N L β F m : ℂ) +
              (y : ℂ) * (y : ℂ) * (osCorrelator N L β F (2 * m) : ℂ))).re =
          x ^ 2 * osCorrelator N L β F 0 +
            2 * x * y * osCorrelator N L β F m +
            y ^ 2 * osCorrelator N L β F (2 * m) := by
        push_cast [← Complex.ofReal_mul, ← Complex.ofReal_add]
        simp only [Complex.ofReal_re]
        ring
      linarith
    by_cases ha0 : osCorrelator N L β F 0 = 0
    · by_cases hb0 : osCorrelator N L β F m = 0
      · simp [ha0, hb0]
      · set b := osCorrelator N L β F m
        set c := osCorrelator N L β F (2 * m)
        have hq := hquad (-((c + 1) / (2 * b))) 1
        rw [ha0] at hq
        have hlin : 2 * (-((c + 1) / (2 * b))) * 1 * b = -(c + 1) := by field_simp [hb0]
        linarith
    · have ha_pos : 0 < osCorrelator N L β F 0 := lt_of_le_of_ne hC0_nn (Ne.symm ha0)
      set a := osCorrelator N L β F 0
      set b := osCorrelator N L β F m
      set c := osCorrelator N L β F (2 * m)
      have hq := hquad (-b) a
      have hfac : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
      rw [hfac] at hq
      linarith [nonneg_of_mul_nonneg_right hq ha_pos]
  refine ⟨?_, hos_le_var 0⟩
  calc c_uv ^ 2
      ≤ (osCorrelator N L β F m) ^ 2 := pow_le_pow_left₀ hc_nn hstep 2
    _ ≤ osCorrelator N L β F 0 * osCorrelator N L β F (2 * m) := hhankel2
    _ ≤ osCorrelator N L β F 0 * 1 := mul_le_mul_of_nonneg_left (hos_le_var (2 * m)) hC0_nn
    _ = osCorrelator N L β F 0 := mul_one _


/-- **Culmination Paired `(J) + (U)` Continuum 4D `SU(N)` Osterwalder–Schrader Mass-Gap Theorem**:
Given:
- **Macroscopic IR Overlapping-Block Joint Patch-Shell Coercivity `(J)`** (`hmacro_J`) at physical
  two-collar separation `d_blk > 0` (`b_k = ⌈d_blk / a(β_k)⌉ / 2`, `5`-divisible periodic grid
  `canonicalBlockGridCount b_k L'`) with parameter `θ` satisfying `0 < jointPatchShellGap θ`;
- **Short-Distance UV Renormalization-Free (`Z ≡ 1`) Bounded-Window Overlap `(U)`** (`Wseq`, `wseq`)
  with bounded physical window `w_k · a(β_k) ≤ R_win`, bounded Euclidean variance
  `wilsonVariance N (Lseq k) (βseq k) (Wseq k) ≤ 1`, and step-`m_k` (`m_k · a(β_k) → δ > 0`)
  reflection-positive overlap `c_uv ≤ osCorrelator N (Lseq k) (βseq k) (Wseq k) (mseq k)` (`0 < c_uv`);
- Together with any finite auxiliary multi-time observable family `(rseq, Fseq, Zseq)` indexed by `ι`
  satisfying `hR_phys`, `hos_bd`, and `huv_os`;

there exists a common strictly increasing subsequence `φ` and a joint multi-channel continuum OS
Gram family `Γ` on `Option ι` (`none` = renormalization-free physical `(U)` channel with `Z ≡ 1`,
`some α` = auxiliary channels) whose OS Hilbert quotient `OSQuotientSpace hΓ` is strictly
non-trivial (`osChannelClass hΓ none ≠ 0`, `c_uv² ≤ Γ none none 0 ≤ 1`, `c_uv ≤ Γ none none 1`),
carries a self-adjoint contraction semigroup `osQuotientShift hΓ hbd` contracting across **all**
sectors at physical mass rate `m_IR = (-ln (jointPatchShellCollarContraction θ)) / d_blk > 0`, and
satisfies the sharp two-sided continuum physical mass-gap sandwich
`0 < (-ln (jointPatchShellCollarContraction θ)) / d_blk ≤ m_gap ≤ (-ln c_uv) / δ`. -/
theorem exists_subseq_continuum_osQuotient_massGap_of_jointPatchShell_and_boundedWindow
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk θ c_uv : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hγ : 0 < jointPatchShellGap θ) (hc_pos : 0 < c_uv)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasJointPatchShellCoercivity N L'
          (canonicalBlockGridCount
            (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2) L')
          (βseq k) θ)
    (wseq : ℕ → ℕ)
    (hW_phys : ∃ R_win : ℝ, 0 ≤ R_win ∧ ∀ᶠ k in atTop,
      (wseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_win)
    (Wseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hW : ∀ k : ℕ, IsMultiTimePosWindowObservable (wseq k) (Wseq k))
    (hW_var : ∀ᶠ k in atTop, wilsonVariance N (Lseq k) (βseq k) (Wseq k) ≤ 1)
    (hW_step : ∀ᶠ k in atTop, c_uv ≤ osCorrelator N (Lseq k) (βseq k) (Wseq k) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ (k : ℕ) (α : ι), IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
            (Mseq k : ℝ))
        atTop (nhds 0)) :
    let q₀ : ℝ := jointPatchShellCollarContraction θ
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => Wseq k
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => 1
      | some α => Zseq k α
    c_uv ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        0 < (-Real.log q₀) / d_blk ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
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
            Γ none none n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          (-Real.log q₀) / d_blk ≤ m_gap ∧
            m_gap ≤ (-Real.log c_uv) / δ ∧
            Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) ∧
        (∀ Ψ : OSQuotientSpace hΓ,
          0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
        (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
          ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
            Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
              Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            osQuotientNormSq hΓ Ψ *
              Real.exp (-2 * ((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) := by
  intro q₀ Fext Zext
  rcases jointPatchShellCollarContraction_pos_and_lt_one hγ with ⟨hq_pos, hq_lt1⟩
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  -- Step 1: Upgrade macroscopic local `(J)` to `hmacro_4d_slab` at `q₀ = jointPatchShellCollarContraction θ`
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
  have hmacro_4d_slab : ∃ D_phys' D_time' : ℝ, 0 < D_phys' ∧ 0 < D_time' ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time' ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys' ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    rcases hmacro_J with ⟨D_phys, D_time, hDp_pos, hDt_pos, hJ_ev⟩
    refine ⟨max D_phys (40 * d_blk), max D_time (20 * d_blk),
      lt_of_lt_of_le hDp_pos (le_max_left _ _),
      lt_of_lt_of_le hDt_pos (le_max_left _ _), ?_⟩
    filter_upwards [hJ_ev, hb24_ev,
      hℓ_phys.eventually (gt_mem_nhds (by linarith : d_blk < 2 * d_blk)),
      hβ_top.eventually_gt_atTop 0] with k hJk hℓ48 hℓ_ub hβk
    intro L' _ M' heven' hDt' hDp'
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hJk_L' := hJk L' M' heven'
      (le_trans (le_max_left _ _) hDt')
      (fun i => le_trans (le_max_left _ _) (hDp' i))
    have hb24 : 24 ≤ bseq k := by dsimp only [bseq]; omega
    have h2b_le : 2 * bseq k ≤ ℓseq k := Nat.mul_div_le (ℓseq k) 2
    have h40b_phys :
        ((40 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ 40 * d_blk := by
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
    rcases canonicalBlockGridCount_properties hb24 hL'_40b with
      ⟨hk40, hdvd5, hscale20, hub_b⟩
    have hsep : 9 * L' 0 < 5 * canonicalBlockGridCount (bseq k) L' 0 * ℓseq k := by
      have h0_ub := hub_b 0
      have hk0_40 := hk40 0
      nlinarith
    exact hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell
      heven' (by omega : 2 ≤ ℓseq k) hsep hk40 hdvd5 hscale20 hJk_L' hγ
  -- Step 2: Establish finite-lattice `c_uv² ≤ osCorrelator ... (Wseq k) 0 ≤ 1` eventually
  rcases hW_phys with ⟨R_win, hRwin_nn, hW_ev⟩
  have hmw_M : ∀ᶠ k in atTop, mseq k + wseq k ≤ Mseq k := by
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      hW_ev,
      (hphys_vol 0).eventually_ge_atTop (2 * (δ + 1 + R_win + 1)),
      hβ_top.eventually_gt_atTop 0] with k hkm hkW hk0 hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_lt :
        ((mseq k + wseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((mseq k + wseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) +
            (wseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by push_cast; ring
      linarith
    exact le_of_lt (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hprod_lt (le_of_lt ha_pos)))
  have hW_sand_ev : ∀ᶠ k in atTop,
      c_uv ^ 2 ≤ osCorrelator N (Lseq k) (βseq k) (Wseq k) 0 ∧
        osCorrelator N (Lseq k) (βseq k) (Wseq k) 0 ≤ 1 := by
    filter_upwards [hmw_M, hW_var, hW_step] with k hmwk hvark hstepk
    exact osCorrelator_zero_sandwich_of_boundedVariance_and_stepFloor
      (heven k) hmwk (βseq k) (le_of_lt hc_pos) (hW k) hvark hstepk
  have hc_le1 : c_uv ≤ 1 := by
    obtain ⟨k₀, hk₀⟩ := hW_sand_ev.exists
    have hsq1 : c_uv ^ 2 ≤ 1 := le_trans hk₀.1 hk₀.2
    nlinarith
  -- Step 3: Package `Option ι` channels (`Zext k none = 1`, `log(max 1 Var) = 0` eventually!)
  let rext : ℕ → Option ι → ℕ := fun k o =>
    match o with
    | none => wseq k
    | some α => rseq k α
  have hFext : ∀ (k : ℕ) (o : Option ι), IsMultiTimePosWindowObservable (rext k o) (Fext k o) := by
    intro k o
    cases o with
    | none => exact hW k
    | some α => exact hF k α
  have hRext : ∃ R_ext : ℝ, 0 ≤ R_ext ∧ ∀ᶠ k in atTop,
      ∀ o : Option ι, (rext k o : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_ext := by
    rcases hR_phys with ⟨R_phys, hR_nn, hR_ev⟩
    refine ⟨max R_phys R_win, le_trans hR_nn (le_max_left _ _), ?_⟩
    filter_upwards [hR_ev, hW_ev] with k hkR hkW o
    cases o with
    | none => exact le_trans hkW (le_max_right _ _)
    | some α => exact le_trans (hkR α) (le_max_left _ _)
  have hos_ext : ∃ B_ext : ℝ, 0 ≤ B_ext ∧ ∀ᶠ k in atTop,
      ∀ o : Option ι, (Zext k o) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k o) 0 ≤ B_ext := by
    rcases hos_bd with ⟨B_os, hBos_nn, hos_ev⟩
    refine ⟨max B_os 1, le_trans hBos_nn (le_max_left _ _), ?_⟩
    filter_upwards [hos_ev, hW_sand_ev] with k hosk hsandk o
    cases o with
    | none =>
        dsimp only [Zext, Fext]
        rw [one_pow, one_mul]
        exact le_trans hsandk.2 (le_max_right _ _)
    | some α => exact le_trans (hosk α) (le_max_left _ _)
  have huv_ext : ∀ o : Option ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zext k o) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fext k o)))) /
            (Mseq k : ℝ))
        atTop (nhds 0) := by
    intro o
    cases o with
    | some α => exact huv_os α
    | none =>
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hW_var] with k hvark
        dsimp only [Zext, Fext]
        rw [one_pow, one_mul, max_eq_left hvark, Real.log_one, mul_zero, zero_div]
  -- Step 4: Extract joint multi-channel continuum OS quotient and deduce two-sided mass-gap sandwich
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound
    hN hΛ hδ hd hq_pos hq_lt1 Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hmacro_4d_slab rext hRext Fext hFext Zext hos_ext huv_ext with
    ⟨φ, Γ, hΓ, hbd, hφ_mono, hm_pos, hlim, hdiag_props, hq_pd, hT0, hTcomp, hTsa, hTch,
      hTcs, hTnorm, hΓ_dec⟩
  have hΓ0_lb : c_uv ^ 2 ≤ Γ none none 0 := by
    refine ge_of_tendsto (hlim none none 0) ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hW_sand_ev] with j hj
    dsimp only [Zext, Fext]
    simpa only [osCorrelator, Nat.zero_mul, one_mul] using hj.1
  have hΓ0_ub : Γ none none 0 ≤ 1 := by
    refine le_of_tendsto (hlim none none 0) ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hW_sand_ev] with j hj
    dsimp only [Zext, Fext]
    simpa only [osCorrelator, Nat.zero_mul, one_mul] using hj.2
  have hΓ1_lb : c_uv ≤ Γ none none 1 := by
    refine ge_of_tendsto (hlim none none 1) ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hW_step] with j hj
    dsimp only [Zext, Fext]
    simpa only [osCorrelator, Nat.one_mul, one_mul] using hj
  have hΓ0_pos : 0 < Γ none none 0 := lt_of_lt_of_le (sq_pos_of_pos hc_pos) hΓ0_lb
  have hΓ1_pos : 0 < Γ none none 1 := lt_of_lt_of_le hc_pos hΓ1_lb
  have hnone_ne0 : osChannelClass hΓ none ≠ 0 := by
    intro h0
    have hnorm0 : osQuotientNormSq hΓ (osChannelClass hΓ none) = 0 :=
      (hq_pd (osChannelClass hΓ none)).2.mpr h0
    have hnorm_eq : osQuotientNormSq hΓ (osChannelClass hΓ none) = Γ none none 0 := by
      unfold osQuotientNormSq
      have h := hTch none none 0
      rw [hT0] at h
      rw [h, Complex.ofReal_re]
    linarith
  have hOS_none : IsContinuumOSCorrelator (Γ none none) := (hdiag_props none).2.1
  have hupper_none : ∀ n : ℕ,
      Γ none none n ≤ Γ none none 0 * Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) := by
    intro n
    have h := le_trans (le_abs_self _) (hΓ_dec none none n)
    rwa [← sq, Real.sqrt_sq (le_of_lt hΓ0_pos)] at h
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS_none hδ hupper_none hΓ1_pos with
    ⟨_, htwo_all, _, ⟨m_gap, hm_lb, hm_ub0, hm_lim⟩⟩
  have hmeff0_le : continuumEffectiveMass δ (Γ none none) 0 ≤ (-Real.log c_uv) / δ := by
    unfold continuumEffectiveMass
    rw [Nat.zero_add]
    have hrat_ge : c_uv ≤ Γ none none 1 / Γ none none 0 := by
      rw [le_div_iff₀ hΓ0_pos]
      calc c_uv * Γ none none 0
          ≤ c_uv * 1 := mul_le_mul_of_nonneg_left hΓ0_ub (le_of_lt hc_pos)
        _ = c_uv := mul_one _
        _ ≤ Γ none none 1 := hΓ1_lb
    have hlog_le : Real.log c_uv ≤ Real.log (Γ none none 1 / Γ none none 0) :=
      Real.log_le_log hc_pos hrat_ge
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ)
  have hc_pow_le : ∀ n : ℕ, c_uv ^ (n + 2) ≤ Γ none none n := by
    intro n
    have hlow_eff := (htwo_all n).1
    have hexp_ge :
        c_uv ^ n ≤ Real.exp (-continuumEffectiveMass δ (Γ none none) 0 * ((n : ℝ) * δ)) := by
      have hc_pow_eq : c_uv ^ n = Real.exp (-((-Real.log c_uv) / δ) * ((n : ℝ) * δ)) := by
        conv_lhs => rw [← Real.exp_log hc_pos]
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [ne_of_gt hδ]
      rw [hc_pow_eq]
      apply Real.exp_le_exp.mpr
      have hnδ_nn : 0 ≤ (n : ℝ) * δ := by positivity
      have hm := mul_le_mul_of_nonneg_right hmeff0_le hnδ_nn
      linarith
    have hpow_split : c_uv ^ (n + 2) = c_uv ^ 2 * c_uv ^ n := by ring
    rw [hpow_split]
    exact le_trans
      (mul_le_mul hΓ0_lb hexp_ge (pow_nonneg (le_of_lt hc_pos) n) (le_of_lt hΓ0_pos))
      hlow_eff
  have hshift_props : ∀ n : ℕ,
      osQuotientShift hΓ hbd n (osChannelClass hΓ none) ≠ 0 ∧
        c_uv ^ (2 * n + 2) ≤
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ none)) ∧
        c_uv ^ (n + 2) ≤ Γ none none n ∧
        Γ none none n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) := by
    intro n
    have hnorm_n :
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ none)) =
          Γ none none (2 * n) := by
      unfold osQuotientNormSq
      rw [hTsa n, hTcomp n n, show n + n = 2 * n by omega, hTch none none (2 * n),
        Complex.ofReal_re]
    have hlb_2n : c_uv ^ (2 * n + 2) ≤
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ none)) := by
      rw [hnorm_n]; exact hc_pow_le (2 * n)
    have hne0 : osQuotientShift hΓ hbd n (osChannelClass hΓ none) ≠ 0 := by
      intro h0
      have hz := (hq_pd _).2.mpr h0
      have hp : 0 < c_uv ^ (2 * n + 2) := pow_pos hc_pos (2 * n + 2)
      linarith
    have hub_n : Γ none none n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) := by
      calc Γ none none n
          ≤ Γ none none 0 * Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) := hupper_none n
        _ ≤ 1 * Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_right hΓ0_ub (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) := one_mul _
    exact ⟨hne0, hlb_2n, hc_pow_le n, hub_n⟩
  exact ⟨hc_le1, φ, Γ, hΓ, hbd, hφ_mono, hm_pos, hlim, hΓ0_lb, hΓ0_ub, hΓ1_lb,
    hnone_ne0, hshift_props,
    ⟨m_gap, hm_lb, le_trans hm_ub0 hmeff0_le, hm_lim⟩,
    hq_pd, hTcs, hTnorm⟩

/-- **Radius-6 Target Specialization (`θ = 57 / 1000 > d_0 = 44455583 / 788232500`)**:
Instantiates `exists_subseq_continuum_osQuotient_massGap_of_jointPatchShell_and_boundedWindow`
at the certified radius-6 threshold `θ = 57 / 1000`, discharging `0 < jointPatchShellGap (57 / 1000)`
unconditionally via the GMP `Nat` `996`-tuple certificate (`γ_6 = 947339 / 534125884 > 0`) and
evaluating the two-collar contraction factor to
`jointPatchShellTargetContraction = √(480713295600 / 480714242939) < 1`. -/
theorem exists_subseq_continuum_osQuotient_massGap_of_targetJointPatchShell_and_boundedWindow
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk c_uv : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk) (hc_pos : 0 < c_uv)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasJointPatchShellCoercivity N L'
          (canonicalBlockGridCount
            (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2) L')
          (βseq k) ((57 : ℝ) / 1000))
    (wseq : ℕ → ℕ)
    (hW_phys : ∃ R_win : ℝ, 0 ≤ R_win ∧ ∀ᶠ k in atTop,
      (wseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_win)
    (Wseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hW : ∀ k : ℕ, IsMultiTimePosWindowObservable (wseq k) (Wseq k))
    (hW_var : ∀ᶠ k in atTop, wilsonVariance N (Lseq k) (βseq k) (Wseq k) ≤ 1)
    (hW_step : ∀ᶠ k in atTop, c_uv ≤ osCorrelator N (Lseq k) (βseq k) (Wseq k) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ (k : ℕ) (α : ι), IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
            (Mseq k : ℝ))
        atTop (nhds 0)) :
    let q_J : ℝ := jointPatchShellTargetContraction
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => Wseq k
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => 1
      | some α => Zseq k α
    c_uv ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        0 < (-Real.log q_J) / d_blk ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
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
  simpa only [jointPatchShellCollarContraction_target_eq] using
    exists_subseq_continuum_osQuotient_massGap_of_jointPatchShell_and_boundedWindow
      hN hΛ hδ hd jointPatchShellGap_target_pos hc_pos
      Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh hmacro_J
      wseq hW_phys Wseq hW hW_var hW_step rseq hR_phys Fseq hF Zseq hos_bd huv_os

end TruthMines.YangMills4DMassGap
