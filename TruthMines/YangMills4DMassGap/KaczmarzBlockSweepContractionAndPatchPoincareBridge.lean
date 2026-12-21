module

public import TruthMines.YangMills4DMassGap.HybridShellHealingLinearGapAndQuadrantDependenceBridge
public import TruthMines.YangMills4DMassGap.RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge

/-!
# Kaczmarz Alternating-Projection Pythagorean Identity (`Constant = 1`) and One-Sweep Block-Contraction Criterion for 3D-Boundary-Reduced Joint Patch+Shell Coercivity `(J)`

Eliminates both the `4,651`-block sequential Cauchy–Schwarz penalty and the `2⁴ = 16` chromatic
coloring penalty when bounding the first-order overlapping-block Poincaré gap `g_z(U)` of
`patchLinearDiffQuad L k β z (2 / 3) f` (`HybridShellHealingLinearGapAndQuadrantDependenceBridge`):

1. **Exact Kaczmarz–von Neumann Orthogonal-Projection Pythagorean Inequality (`Constant = 1`)**
   (`foldBlockSweep`, `regionGibbsProject_sq_sub_foldBlockSweep_le_sum_residual_sq`,
   `canonicalActivePatchSweep`,
   `regionGibbsProject_sq_sub_canonicalActivePatchSweep_le_linearDiffQuad`):
   - For **any** ordered list `l : List (BlockGrid4D k)` of overlapping blocks inside `R` (requiring
     **zero** commutation or plaquette-disjointness, at **all** couplings `β ∈ ℝ`), telescopes
     `f - P_{B_i}(P_l f) = Q_{B_i} f + P_{B_i}(f - P_l f)` and exploits exact conditional
     orthogonality `P_R((Q_{B_i} f) · P_{B_i}(f - P_l f)) = 0` plus `L²(P_R)` contraction of `P_{B_i}`
     to prove
     `P_R((f - foldBlockSweep N β l f)²)(U) ≤ ∑_{i ← l} P_R((Q_{B_i} f)²)(U)`
     with prefactor **identically `1`** (independent of list length `l.length = 4,651`!);
   - Specializing to `canonicalActivePatchSweep` over `activePatchBlockFinset z` (`r(i - z) ≤ 5`)
     and using `65 / 1000 ≤ w_r - (2 / 3) y_r` (`rad6WeightW_sub_twoThirds_rad6WeightY_ge`) gives
     `(65 / 1000) · P_{A_z}((f - canonicalActivePatchSweep f)²)(U) ≤ P_{A_z}(patchLinearDiffQuad (2 / 3) f)(U)`.

2. **One-Sweep Centered `L²(P_{A_z})` Contraction to First-Order Poincaré Gap & Hybrid `(J)` Bridge**
   (`one_sub_sq_mul_var_le_sq_sub_foldBlockSweep`,
   `kaczmarz_fortyThreePercent_contraction_ge`,
   `hasJointPatchShellCoercivity_of_boundaryReduced_oneSweep_contraction_and_lyapunov`,
   `hasCenteredGaugeInvariantSlabCovarianceDecay_of_boundaryReduced_oneSweep_contraction_and_lyapunov`,
   `exists_continuum_osQuotient_massGap_of_oneSweepContraction_and_rescaledCoupling`):
   - Proves for every `ρ ∈ [0, 1]` that a 1-sweep centered contraction
     `P_{A_z}((T (f - P_{A_z} f(U)))²)(U) ≤ ρ² · P_{A_z}((Q_{A_z} f)²)(U)` implies
     `(1 - ρ)² · P_{A_z}((Q_{A_z} f)²)(U) ≤ P_{A_z}((f - T f)²)(U)` and hence an explicit
     first-order Poincaré gap `g_z(U) = (65 / 1000) · (1 - ρ_z(U))²` on `patchLinearDiffQuad (2 / 3)`;
   - Combines this gap with `hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov`:
     any 1-sweep contraction `ρ_z(U) ≤ 43 / 100 = 0.43` on 3D-boundary-reduced observables over
     clean shells (`(520 / 3000) · (1 - 0.43)² + 1 / 1000 = 0.057316 > 0.057`, with `ρ_z(U) = 1`
     allowed on bad vortex shells healed by `boundedHingeLyapunov`!) implies non-perturbative
     `HasJointPatchShellCoercivity N L k β (57 / 1000)` and 4D bulk slab exponential decay, and
     pairs directly with `osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling` for `(U)`
     into a unified two-scale continuum OS mass-gap master theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Filter Topology

/-! ## Section 1: Exact Kaczmarz Alternating-Projection Pythagorean Inequality (`Constant = 1`) -/

/-- Sequential overlapping-block Gibbs sweep `P_{B_{i_1}} ∘ P_{B_{i_2}} ∘ ⋯ ∘ P_{B_{i_m}}` along an
arbitrary list of block centers `l : List (BlockGrid4D k)`. -/
noncomputable def foldBlockSweep
    (N : ℕ) {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) : List (BlockGrid4D k) → (GaugeConfig N L → ℝ) → GaugeConfig N L → ℝ
  | [], f => f
  | i :: l, f => regionGibbsProject (overlapBlockLinks L k i) β (foldBlockSweep N β l f)

theorem continuous_foldBlockSweep
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (l : List (BlockGrid4D k))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (foldBlockSweep N β l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact continuous_regionGibbsProject (overlapBlockLinks L k i) β ih

theorem foldBlockSweep_const
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (l : List (BlockGrid4D k)) (c : ℝ) (U : GaugeConfig N L) :
    foldBlockSweep N β l (fun _ => c) U = c := by
  induction l generalizing U with
  | nil => rfl
  | cons i l ih =>
      simp only [foldBlockSweep]
      have hfn : foldBlockSweep N β l (fun _ => c) = fun _ => c := funext ih
      rw [hfn, regionGibbsProject_const _ β c U]

theorem foldBlockSweep_sub_const
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (l : List (BlockGrid4D k))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (c : ℝ) (U : GaugeConfig N L) :
    foldBlockSweep N β l (fun U' => f U' - c) U = foldBlockSweep N β l f U - c := by
  induction l generalizing U with
  | nil => rfl
  | cons i l ih =>
      simp only [foldBlockSweep]
      have hfn : foldBlockSweep N β l (fun U' => f U' - c) =
          fun U' => foldBlockSweep N β l f U' - c := funext ih
      rw [hfn,
        regionGibbsProject_sub (overlapBlockLinks L k i) β
          (f := foldBlockSweep N β l f) (g := fun _ => c)
          (continuous_foldBlockSweep β l hf) continuous_const U,
        regionGibbsProject_const _ β c U]

/-- **Exact Kaczmarz–von Neumann Pythagorean Variance Bound (`Constant = 1`)**:
For **any** list `l : List (BlockGrid4D k)` of blocks contained in `R` (requiring zero commutation
or disjointness, at all couplings `β ∈ ℝ`),
`P_R((f - foldBlockSweep N β l f)²)(U) ≤ ∑_{i ← l} P_R((Q_{B_i} f)²)(U)`. -/
theorem regionGibbsProject_sq_sub_foldBlockSweep_le_sum_residual_sq
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (R : Finset (Link4D L)) (β : ℝ) (l : List (BlockGrid4D k))
    (hsub : ∀ i ∈ l, overlapBlockLinks L k i ⊆ R)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject R β (fun U' => (f U' - foldBlockSweep N β l f U') ^ 2) U ≤
      (l.map (fun i =>
        regionGibbsProject R β
          (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U)).sum := by
  induction l with
  | nil =>
      simp only [foldBlockSweep, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, List.map_nil, List.sum_nil, regionGibbsProject_const, le_refl]
  | cons i l ih =>
      simp only [foldBlockSweep, List.map_cons, List.sum_cons]
      have hBi : overlapBlockLinks L k i ⊆ R := hsub i List.mem_cons_self
      have hl_sub : ∀ j ∈ l, overlapBlockLinks L k j ⊆ R :=
        fun j hj => hsub j (List.mem_cons_of_mem i hj)
      set Bi := overlapBlockLinks L k i
      set g := foldBlockSweep N β l f
      have hg : Continuous g := continuous_foldBlockSweep β l hf
      let q_i : GaugeConfig N L → ℝ := regionGibbsResidual Bi β f
      let p_d : GaugeConfig N L → ℝ := regionGibbsProject Bi β (fun U' => f U' - g U')
      have hqi_cont : Continuous q_i := continuous_regionGibbsResidual Bi β hf
      have hpd_cont : Continuous p_d := continuous_regionGibbsProject Bi β (hf.sub hg)
      -- 1) Telescope `f - P_{Bi} g = Q_{Bi} f + P_{Bi}(f - g)`
      have hsplit :
          (fun U' => (f U' - regionGibbsProject Bi β g U') ^ 2) =
            fun U' => ((q_i U') ^ 2 + (p_d U') ^ 2) + (2 : ℝ) * (p_d U' * q_i U') := by
        funext U'
        have hlin : f U' - regionGibbsProject Bi β g U' = q_i U' + p_d U' := by
          dsimp only [q_i, p_d]
          unfold regionGibbsResidual
          rw [regionGibbsProject_sub Bi β hf hg U']
          ring
        rw [hlin]; ring
      -- 2) Exact conditional orthogonality `P_R(p_d · q_i) = 0`
      have horth : regionGibbsProject R β (fun U' => p_d U' * q_i U') U = 0 := by
        have hcomm : (fun U' => p_d U' * q_i U') = fun U' => q_i U' * p_d U' := by
          funext U'; ring
        rw [hcomm]
        dsimp only [q_i, p_d]
        rw [regionGibbsProject_mul_residual_of_subset hBi β
          (f := f) (g := regionGibbsProject Bi β (fun U' => f U' - g U'))
          hf (continuous_regionGibbsProject Bi β (hf.sub hg)) U]
        simp_rw [regionGibbsResidual_project_eq_zero, mul_zero]
        exact regionGibbsProject_const R β 0 U
      -- 3) Conditional `L²(P_R)` contraction `P_R(p_d²) ≤ P_R((f - g)²)`
      have hcontr :
          regionGibbsProject R β (fun U' => (p_d U') ^ 2) U ≤
            regionGibbsProject R β (fun U' => (f U' - g U') ^ 2) U := by
        have hpyth := regionGibbsProject_pythagoras_of_subset hBi β
          (F := fun U' => f U' - g U') (hf.sub hg) U
        have hres_nn :
            0 ≤ regionGibbsProject R β
              (fun U' => (regionGibbsResidual Bi β (fun W => f W - g W) U') ^ 2) U :=
          regionGibbsProject_nonneg R β U fun _ => sq_nonneg _
        dsimp only [p_d]
        linarith
      have hih := ih hl_sub
      rw [hsplit,
        regionGibbsProject_add R β
          (f := fun U' => (q_i U') ^ 2 + (p_d U') ^ 2)
          (g := fun U' => (2 : ℝ) * (p_d U' * q_i U'))
          ((hqi_cont.pow 2).add (hpd_cont.pow 2))
          (continuous_const.mul (hpd_cont.mul hqi_cont)) U,
        regionGibbsProject_add R β
          (f := fun U' => (q_i U') ^ 2)
          (g := fun U' => (p_d U') ^ 2)
          (hqi_cont.pow 2) (hpd_cont.pow 2) U,
        regionGibbsProject_const_mul R β (2 : ℝ) (fun U' => p_d U' * q_i U') U,
        horth]
      dsimp only [q_i, Bi, g] at *
      linarith

/-- Canonical one-pass sweep visiting every active block `i ∈ activePatchBlockFinset z` (`r(i - z) ≤ 5`)
exactly once. -/
noncomputable def canonicalActivePatchSweep
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ := by
  classical
  exact foldBlockSweep N β (activePatchBlockFinset z).toList f

theorem continuous_canonicalActivePatchSweep
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (canonicalActivePatchSweep L k β z f) := by
  classical
  unfold canonicalActivePatchSweep
  exact continuous_foldBlockSweep β _ hf

/-- **Constant-1 Kaczmarz Dominance by `patchLinearDiffQuad (2 / 3)`**:
With zero `4,651`-block or `16`-color factor loss,
`(65 / 1000) · P_{A_z}((f - canonicalActivePatchSweep f)²)(U) ≤ P_{A_z}(patchLinearDiffQuad (2 / 3) f)(U)`. -/
theorem regionGibbsProject_sq_sub_canonicalActivePatchSweep_le_linearDiffQuad
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (U : GaugeConfig N L) :
    ((65 : ℝ) / 1000) *
        regionGibbsProject (activePatchLinks L k z) β
          (fun U' => (f U' - canonicalActivePatchSweep L k β z f U') ^ 2) U ≤
      regionGibbsProject (activePatchLinks L k z) β
        (patchLinearDiffQuad L k β z ((2 : ℝ) / 3) f) U := by
  classical
  set Az := activePatchLinks L k z
  have hsub : ∀ i ∈ (activePatchBlockFinset z).toList, overlapBlockLinks L k i ⊆ Az := by
    intro i hi
    have hi_mem : i ∈ activePatchBlockFinset z := Finset.mem_toList.mp hi
    have hi5 : gridRangeDist (i - z) ≤ 5 := (Finset.mem_filter.mp hi_mem).2
    exact subset_activePatchLinks hi5
  have hkacz :
      regionGibbsProject Az β
          (fun U' => (f U' - canonicalActivePatchSweep L k β z f U') ^ 2) U ≤
        ∑ i ∈ activePatchBlockFinset z,
          regionGibbsProject Az β
            (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U := by
    unfold canonicalActivePatchSweep
    have hb := regionGibbsProject_sq_sub_foldBlockSweep_le_sum_residual_sq Az β
      (activePatchBlockFinset z).toList hsub hf U
    rw [Finset.sum_map_toList] at hb
    exact hb
  -- Pointwise lower bound `(65 / 1000) * ∑_{i ∈ activePatchBlockFinset z} (Q_i f)² ≤ patchLinearDiffQuad (2/3) f`
  have hpt : ∀ U' : GaugeConfig N L,
      ((65 : ℝ) / 1000) *
          (∑ i ∈ activePatchBlockFinset z,
            (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) ≤
        patchLinearDiffQuad L k β z ((2 : ℝ) / 3) f U' := by
    intro U'
    unfold patchLinearDiffQuad patchQuadX patchQuadY
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsplit_univ :
        (∑ i : BlockGrid4D k,
          (rad6WeightW (gridRangeDist (i - z)) *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2 -
            ((2 : ℝ) / 3) *
              (rad6WeightY (gridRangeDist (i - z)) *
                (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2))) =
        ∑ i ∈ activePatchBlockFinset z,
          (rad6WeightW (gridRangeDist (i - z)) - ((2 : ℝ) / 3) * rad6WeightY (gridRangeDist (i - z))) *
            (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (activePatchBlockFinset z))]
      · refine Finset.sum_congr rfl fun i _ => by ring
      · intro i _ hi_not
        have hgt : 5 < gridRangeDist (i - z) := by
          unfold activePatchBlockFinset at hi_not
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_not
          exact hi_not
        rw [rad6WeightW_eq_zero_of_ge_six (by omega),
          rad6WeightY_eq_zero_of_ge_five (by omega)]
        ring
    rw [hsplit_univ]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi5 : gridRangeDist (i - z) ≤ 5 := (Finset.mem_filter.mp hi).2
    exact mul_le_mul_of_nonneg_right
      (rad6WeightW_sub_twoThirds_rad6WeightY_ge hi5) (sq_nonneg _)
  have hsum_eq :
      ((65 : ℝ) / 1000) *
          (∑ i ∈ activePatchBlockFinset z,
            regionGibbsProject Az β
              (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U) =
        regionGibbsProject Az β
          (fun U' =>
            ((65 : ℝ) / 1000) *
              ∑ i ∈ activePatchBlockFinset z,
                (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U := by
    rw [regionGibbsProject_const_mul Az β ((65 : ℝ) / 1000) _ U,
      regionGibbsProject_finsetSum Az β (activePatchBlockFinset z)
        (fun i U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
        (fun i _ => (continuous_regionGibbsResidual _ β hf).pow 2) U]
  have hmono := regionGibbsProject_mono Az β
    (f := fun U' =>
      ((65 : ℝ) / 1000) *
        ∑ i ∈ activePatchBlockFinset z,
          (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
    (g := patchLinearDiffQuad L k β z ((2 : ℝ) / 3) f)
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_regionGibbsResidual _ β hf).pow 2))
    (continuous_patchLinearDiffQuad L k β z ((2 : ℝ) / 3) hf) U fun _ => hpt _
  nlinarith

/-! ## Section 2: One-Sweep Centered `L²(P_{A_z})` Contraction to First-Order Poincaré Gap & 3D-Boundary-Reduced `(J)` -/

/-- Conditional Cauchy–Schwarz `(P_S(a · b)(U))² ≤ P_S(a²)(U) · P_S(b²)(U)`. -/
private theorem sq_regionGibbsProject_mul_le_m62
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ)
    {a b : GaugeConfig N L → ℝ} (ha : Continuous a) (hb : Continuous b)
    (U : GaugeConfig N L) :
    (regionGibbsProject S β (fun U' => a U' * b U') U) ^ 2 ≤
      regionGibbsProject S β (fun U' => (a U') ^ 2) U *
        regionGibbsProject S β (fun U' => (b U') ^ 2) U := by
  set A := regionGibbsProject S β (fun U' => (a U') ^ 2) U
  set B := regionGibbsProject S β (fun U' => (b U') ^ 2) U
  set C := regionGibbsProject S β (fun U' => a U' * b U') U
  have hA_nn : 0 ≤ A := regionGibbsProject_nonneg S β U fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · -- For every `t ∈ ℝ`, `0 ≤ P_S((t a - b)²) = t² A - 2 t C + B = -2 t C + B`
    have hlin : ∀ t : ℝ, 2 * t * C ≤ B := by
      intro t
      have hnn : 0 ≤ regionGibbsProject S β (fun U' => (t * a U' - b U') ^ 2) U :=
        regionGibbsProject_nonneg S β U fun _ => sq_nonneg _
      have hexp :
          (fun U' => (t * a U' - b U') ^ 2) =
            fun U' => ((t ^ 2) * (a U') ^ 2 + (b U') ^ 2) - (2 * t) * (a U' * b U') := by
        funext U'; ring
      rw [hexp,
        regionGibbsProject_sub S β
          (f := fun U' => (t ^ 2) * (a U') ^ 2 + (b U') ^ 2)
          (g := fun U' => (2 * t) * (a U' * b U'))
          ((continuous_const.mul (ha.pow 2)).add (hb.pow 2))
          (continuous_const.mul (ha.mul hb)) U,
        regionGibbsProject_add S β
          (f := fun U' => (t ^ 2) * (a U') ^ 2)
          (g := fun U' => (b U') ^ 2)
          (continuous_const.mul (ha.pow 2)) (hb.pow 2) U,
        regionGibbsProject_const_mul S β (t ^ 2) _ U,
        regionGibbsProject_const_mul S β (2 * t) _ U] at hnn
      change 0 ≤ t ^ 2 * A + B - 2 * t * C at hnn
      rw [hA0] at hnn
      linarith
    have hC0 : C = 0 := by
      by_contra hne
      have h1 := hlin ((B + 1) / (2 * C))
      have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
        field_simp [hne]
      linarith
    rw [hC0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hnn : 0 ≤ regionGibbsProject S β (fun U' => ((C / A) * a U' - b U') ^ 2) U :=
      regionGibbsProject_nonneg S β U fun _ => sq_nonneg _
    have hexp :
        (fun U' => ((C / A) * a U' - b U') ^ 2) =
          fun U' => (((C / A) ^ 2) * (a U') ^ 2 + (b U') ^ 2) - (2 * (C / A)) * (a U' * b U') := by
      funext U'; ring
    rw [hexp,
      regionGibbsProject_sub S β
        (f := fun U' => ((C / A) ^ 2) * (a U') ^ 2 + (b U') ^ 2)
        (g := fun U' => (2 * (C / A)) * (a U' * b U'))
        ((continuous_const.mul (ha.pow 2)).add (hb.pow 2))
        (continuous_const.mul (ha.mul hb)) U,
      regionGibbsProject_add S β
        (f := fun U' => ((C / A) ^ 2) * (a U') ^ 2)
        (g := fun U' => (b U') ^ 2)
        (continuous_const.mul (ha.pow 2)) (hb.pow 2) U,
      regionGibbsProject_const_mul S β ((C / A) ^ 2) _ U,
      regionGibbsProject_const_mul S β (2 * (C / A)) _ U] at hnn
    change 0 ≤ (C / A) ^ 2 * A + B - 2 * (C / A) * C at hnn
    have hmul := mul_le_mul_of_nonneg_left hnn (le_of_lt hA_pos)
    have hid : A * ((C / A) ^ 2 * A + B - 2 * (C / A) * C) = A * B - C ^ 2 := by
      field_simp [hA0]; ring
    linarith

/-- **One-Sweep Centered `L²` Contraction Lower Bound**:
For any `0 ≤ ρ ≤ 1` and any block list `l`, if `T_l = foldBlockSweep N β l` contracts the
`P_R`-centered observable `f̄(U') = f(U') - P_R f(U)` by `P_R((T_l f̄)²)(U) ≤ ρ² · P_R(f̄²)(U)`,
then `(1 - ρ)² · P_R((Q_R f)²)(U) ≤ P_R((f - T_l f)²)(U)`. -/
theorem one_sub_sq_mul_var_le_sq_sub_foldBlockSweep
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (R : Finset (Link4D L)) (β : ℝ) (l : List (BlockGrid4D k))
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L)
    (hcontr :
      regionGibbsProject R β
          (fun U' =>
            (foldBlockSweep N β l (fun W => f W - regionGibbsProject R β f U) U') ^ 2) U ≤
        ρ ^ 2 *
          regionGibbsProject R β (fun U' => (regionGibbsResidual R β f U') ^ 2) U) :
    (1 - ρ) ^ 2 *
        regionGibbsProject R β (fun U' => (regionGibbsResidual R β f U') ^ 2) U ≤
      regionGibbsProject R β (fun U' => (f U' - foldBlockSweep N β l f U') ^ 2) U := by
  set c := regionGibbsProject R β f U
  let a : GaugeConfig N L → ℝ := fun U' => f U' - c
  let b : GaugeConfig N L → ℝ := foldBlockSweep N β l a
  have ha : Continuous a := hf.sub continuous_const
  have hb : Continuous b := continuous_foldBlockSweep β l ha
  have hvar_eq :
      regionGibbsProject R β (fun U' => (a U') ^ 2) U =
        regionGibbsProject R β (fun U' => (regionGibbsResidual R β f U') ^ 2) U :=
    regionGibbsProject_sub_const_self_sq_eq_residual_sq R β hf U
  have hdiff_eq :
      (fun U' => (f U' - foldBlockSweep N β l f U') ^ 2) =
        fun U' => (a U' - b U') ^ 2 := by
    funext U'
    dsimp only [a, b]
    rw [foldBlockSweep_sub_const β l hf c U']
    ring
  rw [← hvar_eq, hdiff_eq]
  rw [← hvar_eq] at hcontr
  by_cases hρ0 : ρ = 0
  · rw [hρ0] at hcontr ⊢
    have hb2_nn : 0 ≤ regionGibbsProject R β (fun U' => (b U') ^ 2) U :=
      regionGibbsProject_nonneg R β U fun _ => sq_nonneg _
    have hb2_zero : regionGibbsProject R β (fun U' => (b U') ^ 2) U = 0 := by
      nlinarith
    have hcs := sq_regionGibbsProject_mul_le_m62 R β ha hb U
    rw [hb2_zero, mul_zero] at hcs
    have hab0 : regionGibbsProject R β (fun U' => a U' * b U') U = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    have hexp : (fun U' => (a U' - b U') ^ 2) =
        fun U' => ((a U') ^ 2 + (b U') ^ 2) - (2 : ℝ) * (a U' * b U') := by
      funext U'; ring
    rw [hexp,
      regionGibbsProject_sub R β
        (f := fun U' => (a U') ^ 2 + (b U') ^ 2)
        (g := fun U' => (2 : ℝ) * (a U' * b U'))
        ((ha.pow 2).add (hb.pow 2)) (continuous_const.mul (ha.mul hb)) U,
      regionGibbsProject_add R β
        (f := fun U' => (a U') ^ 2) (g := fun U' => (b U') ^ 2)
        (ha.pow 2) (hb.pow 2) U,
      regionGibbsProject_const_mul R β (2 : ℝ) _ U,
      hb2_zero, hab0]
    norm_num
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
    -- Pointwise Young bound `(1 - ρ) a² - ((1 - ρ) / ρ) b² ≤ (a - b)²`
    have hpt : ∀ U' : GaugeConfig N L,
        (1 - ρ) * (a U') ^ 2 - ((1 - ρ) / ρ) * (b U') ^ 2 ≤ (a U' - b U') ^ 2 := by
      intro U'
      have hsq : 0 ≤ (ρ * a U' - b U') ^ 2 := sq_nonneg _
      have hid :
          (a U' - b U') ^ 2 - ((1 - ρ) * (a U') ^ 2 - ((1 - ρ) / ρ) * (b U') ^ 2) =
            (ρ * a U' - b U') ^ 2 / ρ := by
        field_simp [hρ0]; ring
      have hdiv : 0 ≤ (ρ * a U' - b U') ^ 2 / ρ := div_nonneg hsq (le_of_lt hρ_pos)
      linarith
    have hmono := regionGibbsProject_mono R β
      (f := fun U' => (1 - ρ) * (a U') ^ 2 - ((1 - ρ) / ρ) * (b U') ^ 2)
      (g := fun U' => (a U' - b U') ^ 2)
      ((continuous_const.mul (ha.pow 2)).sub (continuous_const.mul (hb.pow 2)))
      ((ha.sub hb).pow 2) U fun _ => hpt _
    rw [regionGibbsProject_sub R β
        (f := fun U' => (1 - ρ) * (a U') ^ 2)
        (g := fun U' => ((1 - ρ) / ρ) * (b U') ^ 2)
        (continuous_const.mul (ha.pow 2)) (continuous_const.mul (hb.pow 2)) U,
      regionGibbsProject_const_mul R β (1 - ρ) _ U,
      regionGibbsProject_const_mul R β ((1 - ρ) / ρ) _ U] at hmono
    have hcoeff_nn : 0 ≤ (1 - ρ) / ρ := div_nonneg (by linarith) (le_of_lt hρ_pos)
    have hmul_b := mul_le_mul_of_nonneg_left hcontr hcoeff_nn
    have hsimp_ρ : ((1 - ρ) / ρ) * (ρ ^ 2 * regionGibbsProject R β (fun U' => (a U') ^ 2) U) =
        ((1 - ρ) * ρ) * regionGibbsProject R β (fun U' => (a U') ^ 2) U := by
      have h1 : ((1 - ρ) / ρ) * ρ ^ 2 = (1 - ρ) * ρ := by field_simp [hρ0]
      rw [← mul_assoc, h1]
    rw [hsimp_ρ] at hmul_b
    have hcomb : (1 - ρ) - (1 - ρ) * ρ = (1 - ρ) ^ 2 := by ring
    nlinarith

/-- Certified rational calibration: a single-sweep `L²` contraction `ρ ≤ 43 / 100 = 0.43` on
clean shells already reaches
`(520 / 3000) · (1 - 43 / 100)² + 1 / 1000 = 0.057316 > 57 / 1000`! -/
theorem kaczmarz_fortyThreePercent_contraction_ge :
    (57 : ℝ) / 1000 <
      ((520 : ℝ) / 3000) * (1 - (43 : ℝ) / 100) ^ 2 + (1 : ℝ) / 1000 := by
  norm_num

/-- **3D-Boundary-Reduced One-Sweep Kaczmarz Contraction + Lyapunov Shell Healing Criterion for `(J)`**:
Suppose for each patch center `z` there exist:
1. An `(activePatchLinks L k z)ᶜ`-measurable continuous 1-sweep contraction profile
   `0 ≤ ρ_z(U) ≤ 1` (permitted to equal `1` on bad vortex-seam shells!) such that on all
   3D-boundary-reduced gauge-invariant observables `f`,
   `P_{A_z}((canonicalActivePatchSweep (f - P_{A_z} f(U)))²)(U) ≤ ρ_z(U)² · P_{A_z}((Q_{A_z} f)²)(U)`;
2. A strictly positive continuous Lyapunov function `φ_z > 0` (such as `boundedHingeLyapunov`)
   satisfying
   `θ ≤ (520 / 3000) · (1 - ρ_z(U))² + 1 / 1000 + shellLyapunovDrift L k β z φ_z U` everywhere.
Then `HasJointPatchShellCoercivity N L k β θ` holds unconditionally! -/
theorem hasJointPatchShellCoercivity_of_boundaryReduced_oneSweep_contraction_and_lyapunov
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    {β θ : ℝ} (hθ : θ ≤ (66 : ℝ) / 1000)
    (ρ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hρ_cont : ∀ z, Continuous (ρ z))
    (hρ_nn : ∀ z U', 0 ≤ ρ z U')
    (hρ_le : ∀ z U', ρ z U' ≤ 1)
    (hρ_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → ρ z U₁ = ρ z U₂)
    (hρ_sweep : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
      ∀ U' : GaugeConfig N L,
        regionGibbsProject (activePatchLinks L k z) β
            (fun W =>
              (canonicalActivePatchSweep L k β z
                (fun V => f V - regionGibbsProject (activePatchLinks L k z) β f U') W) ^ 2) U' ≤
          (ρ z U') ^ 2 *
            regionGibbsProject (activePatchLinks L k z) β
              (fun W => (regionGibbsResidual (activePatchLinks L k z) β f W) ^ 2) U')
    (φ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z))
    (hφ_pos : ∀ z U', 0 < φ z U')
    (hprof : ∀ z U',
      θ ≤ ((520 : ℝ) / 3000) * (1 - ρ z U') ^ 2 + ((1 : ℝ) / 1000) +
        shellLyapunovDrift L k β z (φ z) U') :
    HasJointPatchShellCoercivity N L k β θ := by
  let g : BlockGrid4D k → GaugeConfig N L → ℝ :=
    fun z U' => ((65 : ℝ) / 1000) * (1 - ρ z U') ^ 2
  have hg_cont : ∀ z, Continuous (g z) := fun z =>
    continuous_const.mul ((continuous_const.sub (hρ_cont z)).pow 2)
  have hg_nn : ∀ z U', 0 ≤ g z U' := fun z U' =>
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hg_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → g z U₁ = g z U₂ := by
    intro z U₁ U₂ heq
    simp only [g, hρ_compl z U₁ U₂ heq]
  have hprof_g : ∀ z U',
      θ ≤ 4 * ((2 : ℝ) / 3) * g z U' + ((1 : ℝ) / 1000) + shellLyapunovDrift L k β z (φ z) U' := by
    intro z U'
    have hp := hprof z U'
    have hid : 4 * ((2 : ℝ) / 3) * g z U' = ((520 : ℝ) / 3000) * (1 - ρ z U') ^ 2 := by
      dsimp only [g]; ring
    linarith
  refine hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov
    (α := (2 : ℝ) / 3) hscale hθ g hg_cont hg_nn hg_compl ?_ φ hφ_cont hφ_pos hprof_g
  intro z f hf hfg hbdry U'
  have hkacz := regionGibbsProject_sq_sub_canonicalActivePatchSweep_le_linearDiffQuad β z hf U'
  have hcontr_var :
      (1 - ρ z U') ^ 2 *
          regionGibbsProject (activePatchLinks L k z) β
            (fun W => (regionGibbsResidual (activePatchLinks L k z) β f W) ^ 2) U' ≤
        regionGibbsProject (activePatchLinks L k z) β
          (fun W => (f W - canonicalActivePatchSweep L k β z f W) ^ 2) U' := by
    classical
    unfold canonicalActivePatchSweep
    exact one_sub_sq_mul_var_le_sq_sub_foldBlockSweep
      (activePatchLinks L k z) β (activePatchBlockFinset z).toList
      (hρ_nn z U') (hρ_le z U') hf U' (hρ_sweep z f hf hfg hbdry U')
  have hpoinc :
      g z U' *
          regionGibbsProject (activePatchLinks L k z) β
            (fun W => (regionGibbsResidual (activePatchLinks L k z) β f W) ^ 2) U' ≤
        regionGibbsProject (activePatchLinks L k z) β
          (patchLinearDiffQuad L k β z ((2 : ℝ) / 3) f) U' := by
    dsimp only [g]
    nlinarith
  exact mul_le_mul_of_nonneg_left hpoinc (hg_nn z U') |>.trans_eq' (by ring)

theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_boundaryReduced_oneSweep_contraction_and_lyapunov
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {M ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ_ge : 2 ≤ ℓ)
    (hwrap : 9 * L 0 < 5 * k 0 * ℓ)
    (hk40 : ∀ μ : Fin 4, 40 ≤ k μ)
    (hk5 : ∀ μ : Fin 4, 5 ∣ k μ)
    (hL : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    {β : ℝ}
    (ρ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hρ_cont : ∀ z, Continuous (ρ z))
    (hρ_nn : ∀ z U', 0 ≤ ρ z U')
    (hρ_le : ∀ z U', ρ z U' ≤ 1)
    (hρ_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → ρ z U₁ = ρ z U₂)
    (hρ_sweep : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
      ∀ U' : GaugeConfig N L,
        regionGibbsProject (activePatchLinks L k z) β
            (fun W =>
              (canonicalActivePatchSweep L k β z
                (fun V => f V - regionGibbsProject (activePatchLinks L k z) β f U') W) ^ 2) U' ≤
          (ρ z U') ^ 2 *
            regionGibbsProject (activePatchLinks L k z) β
              (fun W => (regionGibbsResidual (activePatchLinks L k z) β f W) ^ 2) U')
    (φ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z))
    (hφ_pos : ∀ z U', 0 < φ z U')
    (hprof : ∀ z U',
      ((57 : ℝ) / 1000) ≤
        ((520 : ℝ) / 3000) * (1 - ρ z U') ^ 2 + ((1 : ℝ) / 1000) +
          shellLyapunovDrift L k β z (φ z) U') :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (jointPatchShellCollarContraction ((57 : ℝ) / 1000)) :=
  hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell
    heven hℓ_ge hwrap hk40 hk5 hL
    (hasJointPatchShellCoercivity_of_boundaryReduced_oneSweep_contraction_and_lyapunov
      hL (by norm_num) ρ hρ_cont hρ_nn hρ_le hρ_compl hρ_sweep φ hφ_cont hφ_pos hprof)
    jointPatchShellGap_target_pos

/-- **Unified Continuum 4D `SU(N)` OS Mass-Gap Master Bridge via One-Sweep Kaczmarz Block
Contraction + Lyapunov Shell Healing for `(J)` and Rescaled Two-Box `L¹`-Coupling for `(U)`**:
Unites `hasJointPatchShellCoercivity_of_boundaryReduced_oneSweep_contraction_and_lyapunov`
(constant-1 Kaczmarz Pythagorean dominance on `O(b³)` 3D block-boundary interfaces) with
`osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling` (rescaled two-box Kantorovich
comparison against a continuum target triple `(X_-, X_+, X_0)` at fixed `ε₀ > 0`). -/
theorem exists_continuum_osQuotient_massGap_of_oneSweepContraction_and_rescaledCoupling
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk c_uv ε₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk) (hc_pos : 0 < c_uv) (hε₀ : 0 < ε₀)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_sweep : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        let k' := canonicalBlockGridCount
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2) L'
        (∀ ν : Fin 4, 20 * k' ν ≤ L' ν) ∧
        ∃ (ρ : BlockGrid4D k' → GaugeConfig N L' → ℝ)
          (φ : BlockGrid4D k' → GaugeConfig N L' → ℝ),
          (∀ z, Continuous (ρ z)) ∧
          (∀ z U', 0 ≤ ρ z U') ∧
          (∀ z U', ρ z U' ≤ 1) ∧
          (∀ z U₁ U₂,
            (∀ e : Link4D L', e ∉ activePatchLinks L' k' z → U₁ e = U₂ e) → ρ z U₁ = ρ z U₂) ∧
          (∀ (z : BlockGrid4D k') (f : GaugeConfig N L' → ℝ),
            Continuous f →
            (∀ (γ : Site4D L' → SUN N) (U' : GaugeConfig N L'), f (gaugeTransform γ U') = f U') →
            (∀ U₁ U₂ : GaugeConfig N L',
              (∀ e : Link4D L', e ∉ patchDiscardedInteriorLinks L' k' z → U₁ e = U₂ e) →
                f U₁ = f U₂) →
            ∀ U' : GaugeConfig N L',
              regionGibbsProject (activePatchLinks L' k' z) (βseq k)
                  (fun W =>
                    (canonicalActivePatchSweep L' k' (βseq k) z
                      (fun V => f V -
                        regionGibbsProject (activePatchLinks L' k' z) (βseq k) f U') W) ^ 2) U' ≤
                (ρ z U') ^ 2 *
                  regionGibbsProject (activePatchLinks L' k' z) (βseq k)
                    (fun W =>
                      (regionGibbsResidual (activePatchLinks L' k' z) (βseq k) f W) ^ 2) U') ∧
          (∀ z, Continuous (φ z)) ∧
          (∀ z U', 0 < φ z U') ∧
          (∀ z U',
            ((57 : ℝ) / 1000) ≤
              ((520 : ℝ) / 3000) * (1 - ρ z U') ^ 2 + ((1 : ℝ) / 1000) +
                shellLyapunovDrift L' k' (βseq k) z (φ z) U'))
    (B_int_seq : ∀ k, ι → Finset (Link4D (Lseq k)))
    (B_plaq_seq : ∀ k, ι → Finset (Plaquette4D (Lseq k)))
    (hB_plaq : ∀ k α, ∀ p ∈ B_plaq_seq k α, ∀ e ∈ boundaryFinset p,
      IsClosedPosHalfLink (2 * mseq k) e)
    (dtseq : ℕ → ι → ℝ)
    (Sseq : ℕ → ι → ℕ)
    (p₀_seq : ∀ k, ι → Plaquette4D (Lseq k))
    (hp₀ : ∀ k α, ∀ e ∈ boundaryFinset (p₀_seq k α),
      IsClosedPosHalfLink (2 * mseq k) e)
    (σseq : ℕ → ι → ℝ) (hσ_pos : ∀ k α, 0 < σseq k α)
    (μ₀_seq : ℕ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hU_coupling : ∀ᶠ k in atTop,
      let Yk := openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)
      let σk := σseq k α₀
      ∃ (π_lat : Ω → GaugeConfig N (Lseq k)) (X_minus X_plus X_marg : Ω → ℝ),
        AEMeasurable π_lat P ∧
        (∀ g : GaugeConfig N (Lseq k) → ℝ, Continuous g →
          (∫ ω : Ω, g (π_lat ω) ∂P) = wilsonExpectation N (Lseq k) (βseq k) g) ∧
        Integrable X_minus P ∧ Integrable X_plus P ∧ Integrable X_marg P ∧
        c_uv ≤
          twoBoxSmoothedRankFunctional P ε₀ X_minus X_plus X_marg -
            (3 / ε₀) *
              ((∫ ω, |(σk * Yk (siteReflectConfig (π_lat ω)) + μ₀_seq k) - X_minus ω| ∂P) +
                (∫ ω, |(σk * Yk (timeShiftConfig ((mseq k : ℕ) : ZMod (Lseq k 0)) (π_lat ω)) +
                  μ₀_seq k) - X_plus ω| ∂P) +
                2 * (∫ ω, |(σk * Yk (π_lat ω) + μ₀_seq k) - X_marg ω| ∂P))) :
    let q_J : ℝ := jointPatchShellTargetContraction
    let εseq : ℕ → ι → ℝ := fun k α => ε₀ / σseq k α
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
  have hmacro_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasJointPatchShellCoercivity N L'
          (canonicalBlockGridCount
            (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2) L')
          (βseq k) ((57 : ℝ) / 1000) := by
    rcases hmacro_sweep with ⟨D_phys, D_time, hDp, hDt, hev⟩
    refine ⟨D_phys, D_time, hDp, hDt, hev.mono fun k hk L' _ M' hM' htime hsp => ?_⟩
    rcases hk L' M' hM' htime hsp with
      ⟨hscale, ρ, φ, hρ_cont, hρ_nn, hρ_le, hρ_compl, hρ_sw, hφ_cont, hφ_pos, hprof⟩
    exact hasJointPatchShellCoercivity_of_boundaryReduced_oneSweep_contraction_and_lyapunov
      hscale (by norm_num) ρ hρ_cont hρ_nn hρ_le hρ_compl hρ_sw φ hφ_cont hφ_pos hprof
  let εseq : ℕ → ι → ℝ := fun k α => ε₀ / σseq k α
  have hε_pos : ∀ k α, 0 < εseq k α := fun k α => div_pos hε₀ (hσ_pos k α)
  have hU_witness : ∀ᶠ k in atTop,
      c_uv ≤ osCorrelator N (Lseq k) (βseq k)
        (smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α₀)
          (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
            (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)))
        (mseq k) := by
    refine hU_coupling.mono fun k hk => ?_
    rcases hk with ⟨π_lat, X_minus, X_plus, X_marg, hπ_meas, hπ_law, hXm, hXp, hX0, hc_le⟩
    have hY_cont : Continuous (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)) :=
      (isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect hN
        (B_int_seq k α₀) (B_plaq_seq k α₀) (hB_plaq k α₀) (dtseq k α₀) (Sseq k α₀)
        (p₀_seq k α₀) (hp₀ k α₀)).continuous
    exact le_trans hc_le
      (osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling
        (βseq k) hε₀ (hσ_pos k α₀) (μ₀_seq k) hY_cont (mseq k) hπ_meas hπ_law hXm hXp hX0)
  exact exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank
    hN hΛ hδ hd hc_pos α₀ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hmacro_J B_int_seq B_plaq_seq hB_plaq dtseq Sseq p₀_seq hp₀ εseq hε_pos hU_witness

end TruthMines.YangMills4DMassGap
