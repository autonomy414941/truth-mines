module

public import TruthMines.YangMills4DMassGap.OpenBoxSmoothedFlowAndRankWitnessContinuumBridge
public import TruthMines.YangMills4DMassGap.ZeroSliceSpectralChordAndPeeling

/-!
# Zero-Slice 3D Spatial `SU(N)` Lie-Exponential Stout/Wilson Flow and Lag-1-Deficit Continuum `(U)_δ` Bridge

Specializes multi-step Lie-exponential `SU(N)` Wilson flow (`openBoxLieFlow`) and the smoothed
antisymmetric marginal-rank witness (`smoothedMarginalRankWitness`) to the **purely zero-slice 3D
spatial submanifold** (`t = 0`, touching zero temporal links) on 4D periodic `SU(N)` tori
(`L 0 = 2 * M`), and wires it directly into the finite-torus zero-slice spectral chord and
continuum `(U)_δ` bridge of `ZeroSliceSpectralChordAndPeeling`:

1. **Exact Equivalence Between Window-`0` OS Locality and Zero-Slice Spatial Locality**:
   - `isClosedPosHalfLink_zero_iff`: `IsClosedPosHalfLink 0 e ↔ e.2 ≠ 0 ∧ e.1 0 = 0`;
   - `isZeroSliceSpatialObservable_of_isMultiTimePosWindowObservable_zero`: upgrades
     `IsMultiTimePosWindowObservable 0 F` back to `IsZeroSliceSpatialObservable F`;
   - `mem_zeroSliceSpatialPlaquettes_iff`: characterizes `zeroSliceSpatialPlaquettes L`
     (`posWindowSubboxPlaquettes 0 (fun _ => true)`) as the exact full set of 3D spatial
     plaquettes on slice `t = 0` (`p.1.2.1 ≠ 0 ∧ p.1.1 0 = 0`), with zero spatial boundary
     truncation on the periodic spatial 3-torus.
2. **Multi-Step Zero-Slice 3D Spatial `SU(N)` Lie-Exponential Stout/Wilson Flow & Smoothed Rank
   Witness**:
   - `zeroSliceSpatialLieFlow`, `zeroSliceFlowPlaquetteDefect`, `zeroSliceFlowMagneticEnergy`,
     and `zeroSliceFlowSmoothedRankWitness`: defines arbitrary `S`-step 3D spatial Lie-exponential
     flow on slice `t = 0`, proving exact 3D slice-action steepest descent
     (`hasDerivAt_zeroSliceSpatialAction_singleLink_flow_zero`), continuity, 4D gauge invariance,
     strict `IsZeroSliceSpatialObservable` locality for all `S : ℕ` and `dt : ℝ`, exact mean zero,
     and universal distribution-free variance upper bound `Var_β(W) ≤ 1`.
3. **Concrete Zero-Slice 3D-Flow Spectral Chord & Continuum Two-Sided Mass-Gap Bridge**:
   - `osCorrelator_zeroSliceFlowSmoothedRankWitness_ge_of_adjDiffSq` and
     `exists_continuum_osQuotient_twoSidedMassGap_of_zeroSliceFlow_lagOneDeficit`: discharges
     zero-slice locality, continuity, gauge invariance, and `Var ≤ 1` automatically for any
     `S_k`-step 3D spatial Lie-flowed smoothed rank witness sequence, reducing `(U)_δ` solely to
     a variance floor `0 < v₀ ≤ Var` and `O(1 / m_k)` lag-1 regularity.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Window-`0` OS Locality ↔ Zero-Slice 3D Spatial Locality -/

/-- At window radius `M = 0`, `IsClosedPosHalfLink 0 e` holds iff `e` is a spatial link (`e.2 ≠ 0`)
based on time slice `e.1 0 = 0`. -/
theorem isClosedPosHalfLink_zero_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    IsClosedPosHalfLink 0 e ↔ e.2 ≠ 0 ∧ e.1 0 = 0 := by
  unfold IsClosedPosHalfLink
  by_cases hμ : e.2 = 0
  · simp [hμ]
  · simp only [hμ, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Nat.le_zero]
    constructor
    · intro hval
      rw [← ZMod.natCast_zmod_val (e.1 0), hval, Nat.cast_zero]
    · intro hx0
      rw [hx0, ZMod.val_zero]

/-- Every `IsMultiTimePosWindowObservable 0` observable is a genuine `IsZeroSliceSpatialObservable`
depending exclusively on spatial links at `t = 0`. -/
theorem isZeroSliceSpatialObservable_of_isMultiTimePosWindowObservable_zero
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable 0 F) :
    IsZeroSliceSpatialObservable F := by
  intro U₁ U₂ heq
  refine hF.posWindow U₁ U₂ fun e he => ?_
  rcases (isClosedPosHalfLink_zero_iff e).mp he with ⟨hμ, hx0⟩
  exact heq e hμ hx0

/-- Full finite set of 3D spatial links on time slice `t = 0` (`3 * L₁ * L₂ * L₃` links). -/
def zeroSliceSpatialLinks (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Finset (Link4D L) :=
  Finset.univ.filter (fun e : Link4D L => e.2 ≠ 0 ∧ e.1 0 = 0)

/-- Full finite set of 3D spatial plaquettes on time slice `t = 0` (`3 * L₁ * L₂ * L₃` plaquettes),
constructed via `posWindowSubboxPlaquettes 0 (fun _ => true)`. -/
def zeroSliceSpatialPlaquettes (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Finset (Plaquette4D L) :=
  posWindowSubboxPlaquettes 0 (fun _ => true)

/-- Exact geometric characterization: `p ∈ zeroSliceSpatialPlaquettes L` iff `p` is a spatial
plaquette (`p.1.2.1 ≠ 0`) based on time slice `p.1.1 0 = 0` (no spatial boundary truncation occurs
on the periodic 3-torus). -/
theorem mem_zeroSliceSpatialPlaquettes_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (p : Plaquette4D L) :
    p ∈ zeroSliceSpatialPlaquettes L ↔ p.1.2.1 ≠ 0 ∧ p.1.1 0 = 0 := by
  unfold zeroSliceSpatialPlaquettes posWindowSubboxPlaquettes
  simp only [Finset.mem_filter, Finset.mem_univ, Bool.true_and, decide_eq_true_eq, true_and]
  constructor
  · intro h
    have h0 := h (p.1.1, p.1.2.1) (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    exact (isClosedPosHalfLink_zero_iff _).mp h0
  · rintro ⟨hμ, hx0⟩ e he
    rw [isClosedPosHalfLink_zero_iff]
    rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
    dsimp only at hμ hx0
    have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    fin_cases k
    · exact ⟨hμ, hx0⟩
    · exact ⟨hν, by simp [plaquetteBoundaryLinks, shiftSite, Function.update_of_ne (Ne.symm hμ), hx0]⟩
    · exact ⟨hμ, by simp [plaquetteBoundaryLinks, shiftSite, Function.update_of_ne (Ne.symm hν), hx0]⟩
    · exact ⟨hν, hx0⟩

/-! ## Section 2: Multi-Step Zero-Slice 3D Spatial `SU(N)` Lie-Exponential Flow & Smoothed Rank Witness -/

/-- `S`-step purely 3D spatial `SU(N)` Lie-exponential stout/Wilson gradient flow on time slice
`t = 0`, evolving `zeroSliceSpatialLinks L` under the 3D spatial Wilson action on
`zeroSliceSpatialPlaquettes L` while leaving all off-slice and temporal links untouched. -/
noncomputable def zeroSliceSpatialLieFlow {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (dt : ℝ) (S : ℕ) (U : GaugeConfig N L) : GaugeConfig N L :=
  openBoxLieFlow hN (zeroSliceSpatialLinks L) (zeroSliceSpatialPlaquettes L) dt S U

/-- Exact single-link steepest-descent derivative of the 3D slice-`0` spatial Wilson action along
the Lie-exponential flow direction. -/
theorem hasDerivAt_zeroSliceSpatialAction_singleLink_flow_zero
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    (U : GaugeConfig N L) (e₀ : Link4D L) :
    let M := boxRootedHolonomySum (zeroSliceSpatialPlaquettes L) U e₀
    let B := suForceProj M
    HasDerivAt
      (fun t : ℝ =>
        ∑ p ∈ zeroSliceSpatialPlaquettes L,
          (1 - ((plaquetteHolonomy
            (singleLinkMultiplier e₀
              (sunExp B (suForceProj_isHermitian M) (suForceProj_trace_eq_zero hN M) (-t)) * U)
            p).1.trace.re) / (N : ℝ)))
      (-((∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) / (N : ℝ)))
      0 :=
  hasDerivAt_boxWilsonAction_singleLink_flow_zero hN hL (zeroSliceSpatialPlaquettes L) U e₀

/-- `S`-step 3D-flowed spatial plaquette defect `1 - Re Tr(V_{p₀}^{(S)}) / N ∈ [0, 2]` on slice `0`. -/
noncomputable def zeroSliceFlowPlaquetteDefect {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (dt : ℝ) (S : ℕ) (p₀ : Plaquette4D L) (U : GaugeConfig N L) : ℝ :=
  openBoxFlowPlaquetteDefect hN (zeroSliceSpatialLinks L) (zeroSliceSpatialPlaquettes L) dt S p₀ U

/-- `S`-step 3D-flowed localized or slice-summed magnetic energy over a subset `P_sub` of slice-`0`
spatial plaquettes. -/
noncomputable def zeroSliceFlowMagneticEnergy {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (dt : ℝ) (S : ℕ) (P_sub : Finset (Plaquette4D L)) (U : GaugeConfig N L) : ℝ :=
  ∑ p ∈ P_sub, zeroSliceFlowPlaquetteDefect hN dt S p U

theorem isMultiTimePosWindowObservable_zero_zeroSliceFlowPlaquetteDefect
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (dt : ℝ) (S : ℕ) {p₀ : Plaquette4D L} (hp₀ : p₀ ∈ zeroSliceSpatialPlaquettes L) :
    IsMultiTimePosWindowObservable 0 (zeroSliceFlowPlaquetteDefect (N := N) hN dt S p₀) :=
  isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect hN
    (zeroSliceSpatialLinks L) (zeroSliceSpatialPlaquettes L)
    (fun _ hp => mem_posWindowSubboxPlaquettes_isClosedPosHalfLink 0 (fun _ => true) hp)
    dt S p₀ (mem_posWindowSubboxPlaquettes_isClosedPosHalfLink 0 (fun _ => true) hp₀)

theorem isMultiTimePosWindowObservable_zero_zeroSliceFlowMagneticEnergy
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (dt : ℝ) (S : ℕ) {P_sub : Finset (Plaquette4D L)}
    (hP : P_sub ⊆ zeroSliceSpatialPlaquettes L) :
    IsMultiTimePosWindowObservable 0 (zeroSliceFlowMagneticEnergy (N := N) hN dt S P_sub) where
  continuous := by
    unfold zeroSliceFlowMagneticEnergy
    exact continuous_finsetSum P_sub fun p hp =>
      (isMultiTimePosWindowObservable_zero_zeroSliceFlowPlaquetteDefect hN dt S (hP hp)).continuous
  gaugeInvariant g U := by
    unfold zeroSliceFlowMagneticEnergy
    refine Finset.sum_congr rfl fun p hp =>
      (isMultiTimePosWindowObservable_zero_zeroSliceFlowPlaquetteDefect hN dt S (hP hp)).gaugeInvariant g U
  posWindow U₁ U₂ heq := by
    unfold zeroSliceFlowMagneticEnergy
    refine Finset.sum_congr rfl fun p hp =>
      (isMultiTimePosWindowObservable_zero_zeroSliceFlowPlaquetteDefect hN dt S (hP hp)).posWindow U₁ U₂ heq

theorem isZeroSliceSpatialObservable_zeroSliceFlowMagneticEnergy
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (dt : ℝ) (S : ℕ) {P_sub : Finset (Plaquette4D L)}
    (hP : P_sub ⊆ zeroSliceSpatialPlaquettes L) :
    IsZeroSliceSpatialObservable (zeroSliceFlowMagneticEnergy (N := N) hN dt S P_sub) :=
  isZeroSliceSpatialObservable_of_isMultiTimePosWindowObservable_zero
    (isMultiTimePosWindowObservable_zero_zeroSliceFlowMagneticEnergy hN dt S hP)

/-- Continuous, gauge-invariant, mean-zero, unit-variance-bounded zero-slice witness obtained by
applying `smoothedMarginalRankWitness` (`ε > 0`) to `S`-step 3D-flowed magnetic energy on `t = 0`. -/
noncomputable def zeroSliceFlowSmoothedRankWitness {N : ℕ} (hN : 1 ≤ N)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β ε dt : ℝ) (S : ℕ) (P_sub : Finset (Plaquette4D L)) : GaugeConfig N L → ℝ :=
  smoothedMarginalRankWitness N L β ε (zeroSliceFlowMagneticEnergy hN dt S P_sub)

theorem isMultiTimePosWindowObservable_zero_zeroSliceFlowSmoothedRankWitness
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) (dt : ℝ) (S : ℕ)
    {P_sub : Finset (Plaquette4D L)} (hP : P_sub ⊆ zeroSliceSpatialPlaquettes L) :
    IsMultiTimePosWindowObservable 0
      (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub) :=
  isMultiTimePosWindowObservable_smoothedMarginalRankWitness β hε
    (isMultiTimePosWindowObservable_zero_zeroSliceFlowMagneticEnergy hN dt S hP)

theorem isZeroSliceSpatialObservable_zeroSliceFlowSmoothedRankWitness
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) (dt : ℝ) (S : ℕ)
    {P_sub : Finset (Plaquette4D L)} (hP : P_sub ⊆ zeroSliceSpatialPlaquettes L) :
    IsZeroSliceSpatialObservable (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub) :=
  isZeroSliceSpatialObservable_of_isMultiTimePosWindowObservable_zero
    (isMultiTimePosWindowObservable_zero_zeroSliceFlowSmoothedRankWitness hN β hε dt S hP)

theorem wilsonExpectation_zeroSliceFlowSmoothedRankWitness_eq_zero
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β ε dt : ℝ) (S : ℕ)
    {P_sub : Finset (Plaquette4D L)} (hP : P_sub ⊆ zeroSliceSpatialPlaquettes L) :
    wilsonExpectation N L β (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub) = 0 :=
  wilsonExpectation_smoothedMarginalRankWitness_eq_zero β ε
    (isMultiTimePosWindowObservable_zero_zeroSliceFlowMagneticEnergy hN dt S hP).continuous

theorem wilsonVariance_zeroSliceFlowSmoothedRankWitness_le_one
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) (dt : ℝ) (S : ℕ)
    {P_sub : Finset (Plaquette4D L)} (hP : P_sub ⊆ zeroSliceSpatialPlaquettes L) :
    wilsonVariance N L β (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub) ≤ 1 :=
  wilsonVariance_smoothedMarginalRankWitness_le_one β hε
    (isMultiTimePosWindowObservable_zero_zeroSliceFlowMagneticEnergy hN dt S hP).continuous

/-! ## Section 3: Concrete Zero-Slice 3D-Flow Spectral Chord & Continuum Mass-Gap Bridge -/

/-- Finite-torus positive-lag lower bound for `zeroSliceFlowSmoothedRankWitness` from adjacent-slice
`L²`-difference regularity `𝔼[(W(T¹ U) - W(U))²] ≤ η * Var(W)`. -/
theorem osCorrelator_zeroSliceFlowSmoothedRankWitness_ge_of_adjDiffSq
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (dt : ℝ) (S : ℕ)
    {P_sub : Finset (Plaquette4D L)} (hP : P_sub ⊆ zeroSliceSpatialPlaquettes L)
    (hvar_pos : 0 < wilsonVariance N L β (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub))
    {η : ℝ} (hη_nn : 0 ≤ η) (hη_le2 : η ≤ 2)
    (hadj : wilsonExpectation N L β
        (fun U =>
          (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub
              (timeShiftConfig (1 : ZMod (L 0)) U) -
            zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub U) ^ 2) ≤
      η * wilsonVariance N L β (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub))
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    wilsonVariance N L β (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub) *
        (1 - η / 2) ^ m ≤
      osCorrelator N L β (zeroSliceFlowSmoothedRankWitness hN L β ε dt S P_sub) m := by
  have hwin := isMultiTimePosWindowObservable_zero_zeroSliceFlowSmoothedRankWitness hN β hε dt S hP
  exact osCorrelator_zeroSlice_ge_of_adjDiffSq heven hM2 hβ
    (isZeroSliceSpatialObservable_of_isMultiTimePosWindowObservable_zero hwin)
    hwin.gaugeInvariant hwin.continuous hvar_pos hη_nn hη_le2 hadj hm1 hmM

/-- **Concrete End-to-End Two-Scale Continuum OS Mass-Gap Theorem for Zero-Slice 3D Spatial
`SU(N)` Lie-Exponential Flow (`(J)_{d_blk}` + `O(1 / m)` 3D-Flow Lag-1 Regularity)**:
Automatically discharges zero-slice spatial locality (`r = 0`), continuity, 4D `SU(N)` gauge
invariance, and the universal `Var ≤ 1` bound for any sequence of `S_k`-step 3D spatial
Lie-exponential stout/Wilson-flowed rank witnesses
`W_k = zeroSliceFlowSmoothedRankWitness hN (Lseq k) (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)`. -/
theorem exists_continuum_osQuotient_twoSidedMassGap_of_zeroSliceFlow_lagOneDeficit
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk γ v₀ B : ℝ} {Δ : ℕ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hΔ : 1 ≤ Δ) (hγ : 0 < γ) (hv₀_pos : 0 < v₀) (hv₀_le1 : v₀ ≤ 1) (hB_nn : 0 ≤ B)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_detect : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k)
          (1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))))
    (εseq : ℕ → ℝ) (hε_pos : ∀ k, 0 < εseq k)
    (dtseq : ℕ → ℝ) (Sseq : ℕ → ℕ)
    (Pseq : ∀ k, Finset (Plaquette4D (Lseq k)))
    (hPseq : ∀ k, Pseq k ⊆ zeroSliceSpatialPlaquettes (Lseq k))
    (hvar_lb : ∀ᶠ k in atTop,
      v₀ ≤ wilsonVariance N (Lseq k) (βseq k)
        (zeroSliceFlowSmoothedRankWitness hN (Lseq k) (βseq k) (εseq k)
          (dtseq k) (Sseq k) (Pseq k)))
    (hdef : ∀ᶠ k in atTop,
      wilsonVariance N (Lseq k) (βseq k)
          (zeroSliceFlowSmoothedRankWitness hN (Lseq k) (βseq k) (εseq k)
            (dtseq k) (Sseq k) (Pseq k)) -
        osCorrelator N (Lseq k) (βseq k)
          (zeroSliceFlowSmoothedRankWitness hN (Lseq k) (βseq k) (εseq k)
            (dtseq k) (Sseq k) (Pseq k)) 1 ≤ B / (mseq k : ℝ)) :
    let Wseq : ∀ k, GaugeConfig N (Lseq k) → ℝ := fun k =>
      zeroSliceFlowSmoothedRankWitness hN (Lseq k) (βseq k) (εseq k)
        (dtseq k) (Sseq k) (Pseq k)
    let q₀ : ℝ := 1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))
    let c₀ : ℝ := v₀ * Real.exp (-2 * B / v₀)
    ∃ (φ : ℕ → ℕ) (Γ : Unit → Unit → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α' γ' : Unit, ∃ B_bd : ℝ, ∀ n : ℕ, |Γ α' γ' n| ≤ B_bd),
      StrictMono φ ∧
      0 < (-Real.log q₀) / d_blk ∧
      (∀ (α' γ' : Unit) (n : ℕ),
        Tendsto
          (fun j =>
            osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
              (Wseq (φ j)) (Wseq (φ j)) (n * mseq (φ j)))
          atTop (nhds (Γ α' γ' n))) ∧
      c₀ ^ 2 ≤ Γ () () 0 ∧
      Γ () () 0 ≤ 1 ∧
      c₀ ≤ Γ () () 1 ∧
      osChannelClass hΓ () ≠ 0 ∧
      Γ () () 0 * Real.exp (-((-Real.log c₀) / δ) * δ) ≤ Γ () () 1 ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * ((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) := by
  let Wseq : ∀ k, GaugeConfig N (Lseq k) → ℝ := fun k =>
    zeroSliceFlowSmoothedRankWitness hN (Lseq k) (βseq k) (εseq k)
      (dtseq k) (Sseq k) (Pseq k)
  have hwin : ∀ k, IsMultiTimePosWindowObservable 0 (Wseq k) := fun k =>
    isMultiTimePosWindowObservable_zero_zeroSliceFlowSmoothedRankWitness hN (βseq k)
      (hε_pos k) (dtseq k) (Sseq k) (hPseq k)
  exact exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_lagOneDeficit
    hN hΛ hδ hd hΔ hγ hv₀_pos hv₀_le1 hB_nn Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hmacro_detect Wseq
    (fun k => isZeroSliceSpatialObservable_of_isMultiTimePosWindowObservable_zero (hwin k))
    (fun k => (hwin k).continuous)
    (fun k => (hwin k).gaugeInvariant)
    hvar_lb
    (Filter.Eventually.of_forall fun k =>
      wilsonVariance_zeroSliceFlowSmoothedRankWitness_le_one hN (βseq k) (hε_pos k)
        (dtseq k) (Sseq k) (hPseq k))
    hdef

end TruthMines.YangMills4DMassGap
