module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Sequences
public import TruthMines.YangMills4DMassGap.ContinuumMassGapBridge
public import TruthMines.YangMills4DMassGap.SingleLinkDobrushin

/-!
# Volume-Uniform 4D `SU(N)` Strong-Coupling Exponential Clustering and Subsequential Infinite-Volume `ℤ⁴` Spatial-Plaquette Correlator Decay

Eliminates the spatial cross-section dependence `L_1 L_2 L_3` of the global folded-slice Doeblin
rate `cylinderMassGap L β` in the strong-coupling Dobrushin regime `0 < β < 1 / 72` by iterating
sequential single-link `SU(N)` heat-bath sweeps (`gibbsComplementSweep`) across the complement of a
target time slice `τ`, establishing:

1. **Sequential Gibbs Complement Sweep & Weighted Dobrushin Contraction**
   (`sliceSpatialLinks`, `gibbsListSweep`, `gibbsComplementSweep`):
   Sweeping `linkGibbsUpdate` across `A = (Link4D L) \ B` preserves Gibbs expectations and
   covariances against `B`-supported observables while contracting the temporally weighted
   oscillation `E_A(F) = ∑_{e ∈ A} e^{-γ d(e_0, τ_0)} δ_e(F)` by `ρ = 72 β e^γ` and bounding the
   Lyapunov functional `(1 - ρ) E_B(F) + ρ E_A(F)`.
2. **Volume-Uniform All-Observable Exponential Clustering on Arbitrary 4D Periodic Tori**
   (`abs_sliceConnectedCorrelator_le_volumeUniformDecay`):
   For **every** `N ≥ 1`, **every** 4D periodic torus `L` (`[∀ μ, NeZero (L μ)]`), **every**
   `β ≥ 0, γ ≥ 0` with `72 β e^γ < 1`, **every** continuous zero-slice spatial observable `O` (with
   no differentiability assumed), and **every** `1 ≤ τ < L_0`,
   `|C_O(τ)| ≤ (72 β e^γ / (1 - 72 β e^γ)) * (∑_{e ∈ B_0} δ_e(O))² * exp(-γ min(τ, L_0 - τ))` —
   completely independent of `L_0, L_1, L_2, L_3` and gauge rank `N`.
3. **Volume-Independent `SU(N)` Spatial-Plaquette Variance Lower Bound & Single-Plane / Cubic-Scalar Oscillation Bounds**
   (`haarTraceVariance`, `haarTraceVariance_pos`,
   `zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform`,
   `sum_linkOsc_zeroSliceSpatialPlaquette_le_eight`,
   `sum_linkOsc_zeroSliceCubicScalarPlaquette_le_eight`,
   `zeroSliceCubicScalarPlaquette_volumeUniform_expDecay`):
   Via single-link conditional total variance and right-invariance of `sunHaar N`, proves
   `0 < e^{-12β} * haarTraceVariance N ≤ C_{P_{12}}(0) ≤ 1` for all `N ≥ 2`, `∀ μ, 2 ≤ L μ`,
   and `β ≥ 0` uniformly in volume, alongside `∑_{e ∈ B_0} δ_e(O) ≤ 8` and volume-uniform
   exponential clustering for both `zeroSliceSpatialPlaquette` and the `S₃`-symmetric cubic scalar
   plaquette `zeroSliceCubicScalarPlaquette`.
4. **Subsequential Infinite-Volume `ℤ⁴` Connected Spatial-Plaquette Correlator, All-Order Hankel Positivity & Exponential Decay**
   (`dobrushinMassGap`, `dobrushinMassGap_pos`,
   `zeroSliceSpatialPlaquette_volumeUniform_expDecay`,
   `infiniteVolume_zeroSlicePlaquette_massGap_of_tendsto`,
   `exists_infiniteVolume_zeroSlicePlaquette_massGap`):
   Along the exhausting 4D hypercubic sequence `L_k = (2(k+1), 2(k+1), 2(k+1), 2(k+1)) → ∞⁴`,
   Tychonoff compactness constructs a subsequential infinite-volume connected spatial-plaquette
   two-point correlator `G : ℕ → ℝ` on `ℤ⁴` for every `N ≥ 2` and `0 < β < 1 / 72` (upgraded to a
   unique subsequence-free limit in `UniqueInfiniteVolumeLimit`) satisfying
   `0 < e^{-12β} v_Haar(N) ≤ G(0) ≤ 1`, **full all-order Osterwalder–Schrader Hankel reflection
   positivity** `IsHankelPositiveCorrelator G` (across all integer lags) and
   `IsHankelPositiveCorrelator (fun t => G (2 * t))`, monotone even-time descent, three-point
   log-convexity, and exponential decay
   `|G(τ)| ≤ (64 √(72β) / (1 - √(72β))) * exp(-m_Dob(β) τ)` (`τ ≥ 1`) at explicit `N`-independent
   rate `m_Dob(β) = -(1/2) ln(72β) > 0`.
5. **All-Coupling (`β > 0`) 4D-Volume-Uniform Positive-Time Ratio Lower Bounds and Unconditional
   Discharge of the Continuum UV Contact-Term Horizon (`huv_log`)**
   (`zeroSliceSpatialPlaquette_correlator_ratio_ge_volumeUniform`,
   `zeroSliceCubicScalarPlaquette_correlator_ratio_ge_volumeUniform`,
   `tendsto_cubicPlaquette_uvContactHorizon_zero`,
   `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling_uvDischarged`,
   `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling_uvDischarged`):
   Combining the localized mid-plane OS reflection-series unit-step bounds of
   `LinkReflectionPositivity` with `haarTraceVariance N > 0` yields explicit closed-form
   all-coupling (`β > 0`), 4D-volume-uniform lower bounds on `C(τ) / C(0)` (`τ ≤ M`), and
   unconditionally discharges the UV contact-term horizon hypothesis `huv_log` across every
   4D `SU(N)` (`N ≥ 2`) scaling sequence satisfying `(m_k² β_k) / M_k → 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Sequential Gibbs Complement Sweep and Weighted Dobrushin Contraction -/

/-- Spatial links (`e.2 ≠ 0`) lying in the Euclidean time slice `e.1 0 = τ₀`. -/
def sliceSpatialLinks (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (τ₀ : ZMod (L 0)) :
    Finset (Link4D L) :=
  Finset.univ.filter fun e : Link4D L => e.2 ≠ 0 ∧ e.1 0 = τ₀

/-- Sequential single-link `SU(N)` heat-bath sweep along a list of links `l`. -/
noncomputable def gibbsListSweep {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (l : List (Link4D L)) (β : ℝ) (F : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  match l with
  | [] => F
  | e :: es => gibbsListSweep es β (linkGibbsUpdate e β F)

/-- One full sequential heat-bath sweep across all links outside `B`. -/
noncomputable def gibbsComplementSweep {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B : Finset (Link4D L)) (β : ℝ) (F : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  gibbsListSweep ((Finset.univ.filter fun e : Link4D L => e ∉ B).toList) β F

private theorem continuous_gibbsListSweep {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (l : List (Link4D L)) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Continuous (gibbsListSweep l β F) := by
  induction l generalizing F with
  | nil => exact hF
  | cons e es ih => exact ih (continuous_linkGibbsUpdate e β hF)

private theorem wilsonExpectation_gibbsListSweep {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (l : List (Link4D L)) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonExpectation N L β (gibbsListSweep l β F) = wilsonExpectation N L β F := by
  induction l generalizing F with
  | nil => rfl
  | cons e es ih =>
    rw [gibbsListSweep, ih (continuous_linkGibbsUpdate e β hF),
      wilsonExpectation_linkGibbsUpdate e β hF]

private theorem wilsonExpectation_gibbsListSweep_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (l : List (Link4D L)) (β : ℝ) {F G : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hG_indep : ∀ e ∈ l, ∀ (U : GaugeConfig N L) (V : SUN N), G (Function.update U e V) = G U) :
    wilsonExpectation N L β (fun U => gibbsListSweep l β F U * G U) =
      wilsonExpectation N L β (fun U => F U * G U) := by
  induction l generalizing F with
  | nil => rfl
  | cons e es ih =>
    rw [gibbsListSweep,
      ih (continuous_linkGibbsUpdate e β hF)
        (fun e' he' => hG_indep e' (List.mem_cons_of_mem e he')),
      wilsonExpectation_linkGibbsUpdate_mul e β hF hG (hG_indep e List.mem_cons_self)]

private noncomputable def linkWeight {L : Fin 4 → ℕ}
    (τ₀ : ZMod (L 0)) (γ : ℝ) (e : Link4D L) : ℝ :=
  Real.exp (-γ * (circleDist (e.1 0) τ₀ : ℝ))

private noncomputable def weightedOscSum {N : ℕ} {L : Fin 4 → ℕ}
    (τ₀ : ZMod (L 0)) (γ : ℝ) (S : Finset (Link4D L)) (F : GaugeConfig N L → ℝ) : ℝ :=
  ∑ e ∈ S, linkWeight τ₀ γ e * linkOsc e F

private theorem weightedOscSum_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ₀ : ZMod (L 0)) (γ : ℝ) (S : Finset (Link4D L))
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    0 ≤ weightedOscSum τ₀ γ S F :=
  Finset.sum_nonneg fun e _ =>
    mul_nonneg (le_of_lt (Real.exp_pos _)) (linkOsc_nonneg e hF)

private noncomputable def gibbsListStepSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (l : List (Link4D L)) (τ₀ : ZMod (L 0)) (β γ : ℝ) (F : GaugeConfig N L → ℝ) : ℝ :=
  match l with
  | [] => 0
  | e :: es =>
      linkWeight τ₀ γ e * linkOsc e F +
        gibbsListStepSum es τ₀ β γ (linkGibbsUpdate e β F)

private theorem weightedOscSum_linkGibbsUpdate_of_notMem {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ₀ : ZMod (L 0)) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {e₀ : Link4D L} {S : Finset (Link4D L)} (he₀S : e₀ ∉ S)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    weightedOscSum τ₀ γ S (linkGibbsUpdate e₀ β F) ≤
      weightedOscSum τ₀ γ S F +
        (72 * β * Real.exp γ) * (linkWeight τ₀ γ e₀ * linkOsc e₀ F) := by
  have hw₀_pos : 0 < linkWeight τ₀ γ e₀ := Real.exp_pos _
  have hw₀_ne : linkWeight τ₀ γ e₀ ≠ 0 := ne_of_gt hw₀_pos
  have hsub : S ⊆ (Finset.univ : Finset (Link4D L)).erase e₀ := fun e he =>
    Finset.mem_erase.mpr ⟨fun h => he₀S (h ▸ he), Finset.mem_univ e⟩
  calc
    weightedOscSum τ₀ γ S (linkGibbsUpdate e₀ β F)
        ≤ ∑ e ∈ S,
            (linkWeight τ₀ γ e * linkOsc e F +
              ((linkWeight τ₀ γ e / linkWeight τ₀ γ e₀) *
                (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ)))) *
                (linkWeight τ₀ γ e₀ * linkOsc e₀ F)) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hne : e ≠ e₀ := fun h => he₀S (h ▸ he)
          have hosc := linkOsc_linkGibbsUpdate_ne_le hN e₀ hne hβ hF
          have hw_nn : 0 ≤ linkWeight τ₀ γ e := le_of_lt (Real.exp_pos _)
          have hrew :
              linkWeight τ₀ γ e *
                (linkOsc e F +
                  (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ))) *
                    linkOsc e₀ F) =
              linkWeight τ₀ γ e * linkOsc e F +
                ((linkWeight τ₀ γ e / linkWeight τ₀ γ e₀) *
                  (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ)))) *
                  (linkWeight τ₀ γ e₀ * linkOsc e₀ F) := by
            field_simp [hw₀_ne]
          rw [← hrew]
          exact mul_le_mul_of_nonneg_left hosc hw_nn
    _ = weightedOscSum τ₀ γ S F +
          (∑ e ∈ S,
            (linkWeight τ₀ γ e / linkWeight τ₀ γ e₀) *
              (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ)))) *
            (linkWeight τ₀ γ e₀ * linkOsc e₀ F) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          rfl
    _ ≤ weightedOscSum τ₀ γ S F +
          (72 * β * Real.exp γ) * (linkWeight τ₀ γ e₀ * linkOsc e₀ F) := by
          have hrow_sub :
              ∑ e ∈ S,
                (linkWeight τ₀ γ e / linkWeight τ₀ γ e₀) *
                  (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ))) ≤
              ∑ e ∈ (Finset.univ : Finset (Link4D L)).erase e₀,
                (linkWeight τ₀ γ e / linkWeight τ₀ γ e₀) *
                  (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => ?_
            refine mul_nonneg (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hw₀_pos)) ?_
            have harg_le : -4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ) ≤ 0 := by
              have hcard_nn : (0 : ℝ) ≤ ((sharedIncidentPlaquettes e₀ e).card : ℝ) :=
                Nat.cast_nonneg _
              nlinarith
            linarith [Real.exp_le_one_iff.mpr harg_le]
          have hrow := le_trans hrow_sub (weighted_dobrushin_row_sum_le e₀ τ₀ hβ hγ)
          have hfac_nn : 0 ≤ linkWeight τ₀ γ e₀ * linkOsc e₀ F :=
            mul_nonneg (le_of_lt hw₀_pos) (linkOsc_nonneg e₀ hF)
          exact add_le_add_right (mul_le_mul_of_nonneg_right hrow hfac_nn) _

private theorem gibbsListSweep_weighted_balance {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ₀ : ZMod (L 0)) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (A B : Finset (Link4D L))
    (l : List (Link4D L)) (hl_nodup : l.Nodup)
    (hl_in_A : ∀ e ∈ l, e ∈ A) (hl_disj_B : ∀ e ∈ l, e ∉ B) :
    ∀ (Q : Finset (Link4D L)), (∀ e ∈ l, e ∉ Q) →
      ∀ {F : GaugeConfig N L → ℝ}, Continuous F →
        weightedOscSum τ₀ γ A (gibbsListSweep l β F) +
            (1 - 72 * β * Real.exp γ) * gibbsListStepSum l τ₀ β γ F ≤
          weightedOscSum τ₀ γ A F ∧
        weightedOscSum τ₀ γ (Q ∪ l.toFinset) (gibbsListSweep l β F) ≤
          weightedOscSum τ₀ γ Q F +
            (72 * β * Real.exp γ) * gibbsListStepSum l τ₀ β γ F ∧
        weightedOscSum τ₀ γ B (gibbsListSweep l β F) ≤
          weightedOscSum τ₀ γ B F +
            (72 * β * Real.exp γ) * gibbsListStepSum l τ₀ β γ F := by
  induction l with
  | nil =>
    intro Q _ F _
    simp [gibbsListSweep, gibbsListStepSum]
  | cons e₀ es ih =>
    intro Q hQ F hF
    rcases List.nodup_cons.mp hl_nodup with ⟨he₀_not_es, hes_nodup⟩
    have he₀A : e₀ ∈ A := hl_in_A e₀ List.mem_cons_self
    have he₀B : e₀ ∉ B := hl_disj_B e₀ List.mem_cons_self
    have he₀Q : e₀ ∉ Q := hQ e₀ List.mem_cons_self
    let F' : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β F
    have hF' : Continuous F' := continuous_linkGibbsUpdate e₀ β hF
    have hself : linkOsc e₀ F' = 0 := linkOsc_linkGibbsUpdate_self e₀ β hF
    have hQ' : ∀ e ∈ es, e ∉ insert e₀ Q := by
      intro e he hmem
      rcases Finset.mem_insert.mp hmem with rfl | heQ
      · exact he₀_not_es he
      · exact hQ e (List.mem_cons_of_mem e₀ he) heQ
    rcases ih hes_nodup
      (fun e he => hl_in_A e (List.mem_cons_of_mem e₀ he))
      (fun e he => hl_disj_B e (List.mem_cons_of_mem e₀ he))
      (insert e₀ Q) hQ' hF' with ⟨ihA, ihQ, ihB⟩
    set ρ : ℝ := 72 * β * Real.exp γ
    set d₀ : ℝ := linkWeight τ₀ γ e₀ * linkOsc e₀ F
    have hstepA : weightedOscSum τ₀ γ A F' + (1 - ρ) * d₀ ≤ weightedOscSum τ₀ γ A F := by
      have hsplitF : weightedOscSum τ₀ γ A F =
          d₀ + weightedOscSum τ₀ γ (A.erase e₀) F := by
        unfold weightedOscSum
        conv_lhs => rw [← Finset.insert_erase he₀A]
        rw [Finset.sum_insert (Finset.notMem_erase e₀ A)]
      have hsplitF' : weightedOscSum τ₀ γ A F' =
          weightedOscSum τ₀ γ (A.erase e₀) F' := by
        unfold weightedOscSum
        conv_lhs => rw [← Finset.insert_erase he₀A]
        rw [Finset.sum_insert (Finset.notMem_erase e₀ A), hself, mul_zero, zero_add]
      have her := weightedOscSum_linkGibbsUpdate_of_notMem hN τ₀ hβ hγ
        (Finset.notMem_erase e₀ A) hF
      change weightedOscSum τ₀ γ (A.erase e₀) F' ≤
        weightedOscSum τ₀ γ (A.erase e₀) F + ρ * d₀ at her
      linarith
    have hstepQ : weightedOscSum τ₀ γ (insert e₀ Q) F' ≤ weightedOscSum τ₀ γ Q F + ρ * d₀ := by
      have hins : weightedOscSum τ₀ γ (insert e₀ Q) F' = weightedOscSum τ₀ γ Q F' := by
        unfold weightedOscSum
        rw [Finset.sum_insert he₀Q, hself, mul_zero, zero_add]
      rw [hins]
      exact weightedOscSum_linkGibbsUpdate_of_notMem hN τ₀ hβ hγ he₀Q hF
    have hstepB : weightedOscSum τ₀ γ B F' ≤ weightedOscSum τ₀ γ B F + ρ * d₀ :=
      weightedOscSum_linkGibbsUpdate_of_notMem hN τ₀ hβ hγ he₀B hF
    have hunion : insert e₀ Q ∪ es.toFinset = Q ∪ (e₀ :: es).toFinset := by
      ext x
      simp
    rw [hunion] at ihQ
    simp only [gibbsListSweep, gibbsListStepSum]
    refine ⟨by linarith, by linarith, by linarith⟩

private theorem gibbsComplementSweep_step_bounds {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ₀ : ZMod (L 0)) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hρ_le : 72 * β * Real.exp γ ≤ 1)
    (B : Finset (Link4D L))
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    let A := (Finset.univ : Finset (Link4D L)).filter (fun e => e ∉ B)
    let ρ := 72 * β * Real.exp γ
    weightedOscSum τ₀ γ A (gibbsComplementSweep B β F) ≤ ρ * weightedOscSum τ₀ γ A F ∧
    (1 - ρ) * weightedOscSum τ₀ γ B (gibbsComplementSweep B β F) +
        ρ * weightedOscSum τ₀ γ A (gibbsComplementSweep B β F) ≤
      (1 - ρ) * weightedOscSum τ₀ γ B F + ρ * weightedOscSum τ₀ γ A F := by
  intro A ρ
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]
    exact mul_nonneg (mul_nonneg (by norm_num) hβ) (le_of_lt (Real.exp_pos _))
  have hl_nodup : A.toList.Nodup := Finset.nodup_toList A
  have hl_in_A : ∀ e ∈ A.toList, e ∈ A := fun e he => Finset.mem_toList.mp he
  have hl_disj_B : ∀ e ∈ A.toList, e ∉ B := fun e he =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2
  rcases gibbsListSweep_weighted_balance hN τ₀ hβ hγ A B A.toList hl_nodup
    hl_in_A hl_disj_B ∅ (fun _ _ => Finset.notMem_empty _) hF with ⟨hA, hQ, hB⟩
  have htoFin : (∅ : Finset (Link4D L)) ∪ A.toList.toFinset = A := by
    simp
  have hempty : weightedOscSum τ₀ γ (∅ : Finset (Link4D L)) F = 0 := by
    simp [weightedOscSum]
  rw [htoFin, hempty, zero_add] at hQ
  change weightedOscSum τ₀ γ A (gibbsComplementSweep B β F) +
      (1 - ρ) * gibbsListStepSum A.toList τ₀ β γ F ≤
    weightedOscSum τ₀ γ A F at hA
  change weightedOscSum τ₀ γ A (gibbsComplementSweep B β F) ≤
    ρ * gibbsListStepSum A.toList τ₀ β γ F at hQ
  change weightedOscSum τ₀ γ B (gibbsComplementSweep B β F) ≤
    weightedOscSum τ₀ γ B F + ρ * gibbsListStepSum A.toList τ₀ β γ F at hB
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-! ## Section 2: Volume-Uniform All-Observable Exponential Clustering on 4D Periodic Tori -/

private theorem timeShiftConfig_update_timeShiftLinkEquiv {N : ℕ} {L : Fin 4 → ℕ}
    (τ₀ : ZMod (L 0)) (e : Link4D L) (U : GaugeConfig N L) (V : SUN N) :
    timeShiftConfig τ₀ (Function.update U (timeShiftLinkEquiv L τ₀ e) V) =
      Function.update (timeShiftConfig τ₀ U) e V := by
  funext ⟨y, ν⟩
  rw [timeShiftConfig_apply]
  by_cases h : (y, ν) = e
  · subst h
    change Function.update U (timeShiftLinkEquiv L τ₀ (y, ν)) V
        (timeShiftLinkEquiv L τ₀ (y, ν)) =
      Function.update (timeShiftConfig τ₀ U) (y, ν) V (y, ν)
    rw [Function.update_self, Function.update_self]
  · have hne : timeShiftLinkEquiv L τ₀ (y, ν) ≠ timeShiftLinkEquiv L τ₀ e :=
      (timeShiftLinkEquiv L τ₀).injective.ne h
    change Function.update U (timeShiftLinkEquiv L τ₀ e) V
        (timeShiftLinkEquiv L τ₀ (y, ν)) =
      Function.update (timeShiftConfig τ₀ U) e V (y, ν)
    rw [Function.update_of_ne hne, Function.update_of_ne h]
    exact (timeShiftConfig_apply τ₀ U y ν).symm

private theorem linkOsc_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ₀ : ZMod (L 0)) (e : Link4D L) {O : GaugeConfig N L → ℝ} (hO_cont : Continuous O) :
    linkOsc (timeShiftLinkEquiv L τ₀ e) (fun U => O (timeShiftConfig τ₀ U)) =
      linkOsc e O := by
  let G : GaugeConfig N L → ℝ := fun U => O (timeShiftConfig τ₀ U)
  have hG : Continuous G := hO_cont.comp (continuous_timeShiftConfig τ₀)
  apply le_antisymm
  · rw [linkOsc_le_iff _ hG (linkOsc_nonneg e hO_cont)]
    intro U V₁ V₂
    dsimp only [G]
    rw [timeShiftConfig_update_timeShiftLinkEquiv, timeShiftConfig_update_timeShiftLinkEquiv]
    exact abs_sub_update_le_linkOsc e hO_cont (timeShiftConfig τ₀ U) V₁ V₂
  · rw [linkOsc_le_iff e hO_cont (linkOsc_nonneg _ hG)]
    intro U V₁ V₂
    let U' : GaugeConfig N L := timeShiftConfig (-τ₀) U
    have hU' : timeShiftConfig τ₀ U' = U := by
      dsimp only [U']
      rw [timeShiftConfig_add, neg_add_cancel, timeShiftConfig_zero]
    have h1 : O (Function.update U e V₁) =
        G (Function.update U' (timeShiftLinkEquiv L τ₀ e) V₁) := by
      dsimp only [G]
      rw [timeShiftConfig_update_timeShiftLinkEquiv, hU']
    have h2 : O (Function.update U e V₂) =
        G (Function.update U' (timeShiftLinkEquiv L τ₀ e) V₂) := by
      dsimp only [G]
      rw [timeShiftConfig_update_timeShiftLinkEquiv, hU']
    rw [h1, h2]
    exact abs_sub_update_le_linkOsc (timeShiftLinkEquiv L τ₀ e) hG U' V₁ V₂

private theorem sum_sliceSpatialLinks_linkOsc_timeShiftConfig {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ₀ : ZMod (L 0)) {O : GaugeConfig N L → ℝ} (hO_cont : Continuous O) :
    ∑ b ∈ sliceSpatialLinks L τ₀, linkOsc b (fun U => O (timeShiftConfig τ₀ U)) =
      ∑ e ∈ sliceSpatialLinks L 0, linkOsc e O := by
  symm
  refine Finset.sum_nbij (fun e => timeShiftLinkEquiv L τ₀ e) ?_ ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨_, hμ, hx0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ, ?_⟩
    change timeShiftSite τ₀ e.1 0 = τ₀
    simp [timeShiftSite, hx0]
  · exact (timeShiftLinkEquiv L τ₀).injective.injOn
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨_, hμ, hb0⟩
    refine ⟨(timeShiftLinkEquiv L τ₀).symm b, ?_, (timeShiftLinkEquiv L τ₀).apply_symm_apply b⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ, ?_⟩
    change timeShiftSite (-τ₀) b.1 0 = 0
    simp [timeShiftSite, hb0]
  · intro e _
    exact (linkOsc_timeShiftConfig τ₀ e hO_cont).symm

private theorem shifted_indep_of_notMem_sliceSpatialLinks {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (τ₀ : ZMod (L 0)) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {e : Link4D L} (he : e ∉ sliceSpatialLinks L τ₀)
    (U : GaugeConfig N L) (V : SUN N) :
    O (timeShiftConfig τ₀ (Function.update U e V)) = O (timeShiftConfig τ₀ U) := by
  refine hO _ _ fun e₀ hμ hx0 => ?_
  rcases e₀ with ⟨x, μ⟩
  dsimp only at hμ hx0
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  have hne : (timeShiftSite τ₀ x, μ) ≠ e := by
    intro h
    apply he
    rw [← h]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ, ?_⟩
    simp [timeShiftSite, hx0]
  exact Function.update_of_ne hne V U

/-- **Volume-Uniform All-Observable Exponential Clustering on Arbitrary 4D Periodic `SU(N)` Tori**:
For **every** gauge rank `N ≥ 1`, **every** 4D periodic torus `L : Fin 4 → ℕ`
(`[∀ μ, NeZero (L μ)]`), **every** inverse coupling `β ≥ 0` and decay rate `γ ≥ 0` with
`72 * β * Real.exp γ < 1`, **every** continuous zero-slice spatial observable `O`, and **every**
Euclidean time separation `1 ≤ τ < L 0`,
`|sliceConnectedCorrelator N L β O τ| ≤
  ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
    (∑ e ∈ sliceSpatialLinks L 0, linkOsc e O) ^ 2 *
    Real.exp (-γ * min(τ, L_0 - τ))`. -/
theorem abs_sliceConnectedCorrelator_le_volumeUniformDecay {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 72 * β * Real.exp γ < 1)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_lt : τ < L 0) :
    |sliceConnectedCorrelator N L β O τ| ≤
      ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
        (∑ e ∈ sliceSpatialLinks L 0, linkOsc e O) ^ 2 *
        Real.exp (-γ * ((min τ (L 0 - τ) : ℕ) : ℝ)) := by
  set τ₀ : ZMod (L 0) := (τ : ZMod (L 0))
  have hτ₀_ne : τ₀ ≠ 0 := by
    intro h
    have hv : τ₀.val = 0 := by rw [h, ZMod.val_zero]
    rw [ZMod.val_natCast_of_lt hτ_lt] at hv
    omega
  set B : Finset (Link4D L) := sliceSpatialLinks L τ₀
  set A : Finset (Link4D L) := (Finset.univ : Finset (Link4D L)).filter (fun e => e ∉ B)
  set B₀ : Finset (Link4D L) := sliceSpatialLinks L 0
  set ρ : ℝ := 72 * β * Real.exp γ
  have hρ_nn : 0 ≤ ρ := mul_nonneg (mul_nonneg (by norm_num) hβ) (le_of_lt (Real.exp_pos _))
  have hρ_le : ρ ≤ 1 := le_of_lt hρ
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  let G : GaugeConfig N L → ℝ := fun U => O (timeShiftConfig τ₀ U)
  have hG_cont : Continuous G := hO_cont.comp (continuous_timeShiftConfig τ₀)
  have hG_indep : ∀ e : Link4D L, e ∉ B →
      ∀ (U : GaugeConfig N L) (V : SUN N), G (Function.update U e V) = G U :=
    fun e he U V => shifted_indep_of_notMem_sliceSpatialLinks τ₀ hO he U V
  have hG_supp : ∀ e : Link4D L, e ∉ B → linkOsc e G = 0 := fun e he =>
    linkOsc_eq_zero_of_indep e hG_cont fun U V₁ V₂ => by
      rw [hG_indep e he U V₁, hG_indep e he U V₂]
  have hO_supp : ∀ e : Link4D L, e ∉ B₀ → linkOsc e O = 0 := fun e he =>
    linkOsc_eq_zero_of_indep e hO_cont fun U V₁ V₂ => by
      have h1 := shifted_indep_of_notMem_sliceSpatialLinks 0 hO he U V₁
      have h2 := shifted_indep_of_notMem_sliceSpatialLinks 0 hO he U V₂
      simpa only [timeShiftConfig_zero] using h1.trans h2.symm
  have hB₀_sub_A : B₀ ⊆ A := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, _, hx0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun heB => ?_⟩
    have hxτ : e.1 0 = τ₀ := (Finset.mem_filter.mp heB).2.2
    exact hτ₀_ne (hx0.symm.trans hxτ).symm
  have hEB_O : weightedOscSum τ₀ γ B O = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_not_B₀ : b ∉ B₀ := fun hb0 =>
      (Finset.mem_filter.mp (hB₀_sub_A hb0)).2 hb
    rw [hO_supp b hb_not_B₀, mul_zero]
  have hEA_O : weightedOscSum τ₀ γ A O =
      Real.exp (-γ * ((min τ (L 0 - τ) : ℕ) : ℝ)) * (∑ e ∈ B₀, linkOsc e O) := by
    unfold weightedOscSum
    rw [← Finset.sum_subset hB₀_sub_A]
    · have hpt : ∀ e ∈ B₀,
          linkWeight τ₀ γ e * linkOsc e O =
            Real.exp (-γ * ((min τ (L 0 - τ) : ℕ) : ℝ)) * linkOsc e O := by
        intro e he
        have hx0 : e.1 0 = 0 := (Finset.mem_filter.mp he).2.2
        unfold linkWeight
        rw [hx0, circleDist_zero_natCast hτ_lt]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    · intro e _ he_not_B₀
      rw [hO_supp e he_not_B₀, mul_zero]
  have hGB_sum : ∑ b ∈ B, linkOsc b G = ∑ e ∈ B₀, linkOsc e O :=
    sum_sliceSpatialLinks_linkOsc_timeShiftConfig τ₀ hO_cont
  -- Iterate `gibbsComplementSweep B β` `K` times from `O`
  let Fseq : ℕ → GaugeConfig N L → ℝ := fun K => (gibbsComplementSweep B β)^[K] O
  set μG : ℝ := wilsonExpectation N L β G
  have hiter : ∀ K : ℕ,
      Continuous (Fseq K) ∧
      wilsonExpectation N L β (Fseq K) = wilsonExpectation N L β O ∧
      wilsonExpectation N L β (fun U => Fseq K U * (G U - μG)) =
        wilsonExpectation N L β (fun U => O U * (G U - μG)) ∧
      weightedOscSum τ₀ γ A (Fseq K) ≤ ρ ^ K * weightedOscSum τ₀ γ A O ∧
      (1 - ρ) * weightedOscSum τ₀ γ B (Fseq K) +
          ρ * weightedOscSum τ₀ γ A (Fseq K) ≤
        ρ * weightedOscSum τ₀ γ A O := by
    intro K
    induction K with
    | zero =>
      dsimp only [Fseq, Function.iterate_zero, id_eq]
      rw [pow_zero, one_mul, hEB_O, mul_zero, zero_add]
      exact ⟨hO_cont, rfl, rfl, le_rfl, le_rfl⟩
    | succ K ih =>
      rcases ih with ⟨hcK, hmeanK, hcovK, hEAK, hlyapK⟩
      have hnext : Fseq (K + 1) = gibbsComplementSweep B β (Fseq K) :=
        Function.iterate_succ_apply' (gibbsComplementSweep B β) K O
      rw [hnext]
      have hc_next : Continuous (gibbsComplementSweep B β (Fseq K)) :=
        continuous_gibbsListSweep A.toList β hcK
      have hmean_next : wilsonExpectation N L β (gibbsComplementSweep B β (Fseq K)) =
          wilsonExpectation N L β O :=
        (wilsonExpectation_gibbsListSweep A.toList β hcK).trans hmeanK
      have hcov_next :
          wilsonExpectation N L β
              (fun U => gibbsComplementSweep B β (Fseq K) U * (G U - μG)) =
            wilsonExpectation N L β (fun U => O U * (G U - μG)) := by
        refine (wilsonExpectation_gibbsListSweep_mul A.toList β hcK
          (hG_cont.sub continuous_const) ?_).trans hcovK
        intro e he U V
        have he_not_B : e ∉ B := (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2
        exact congrArg (· - μG) (hG_indep e he_not_B U V)
      rcases gibbsComplementSweep_step_bounds hN τ₀ hβ hγ hρ_le B hcK with ⟨hstepA, hstepL⟩
      have hEA_next : weightedOscSum τ₀ γ A (gibbsComplementSweep B β (Fseq K)) ≤
          ρ ^ (K + 1) * weightedOscSum τ₀ γ A O := by
        calc
          weightedOscSum τ₀ γ A (gibbsComplementSweep B β (Fseq K))
              ≤ ρ * weightedOscSum τ₀ γ A (Fseq K) := hstepA
          _ ≤ ρ * (ρ ^ K * weightedOscSum τ₀ γ A O) :=
              mul_le_mul_of_nonneg_left hEAK hρ_nn
          _ = ρ ^ (K + 1) * weightedOscSum τ₀ γ A O := by rw [pow_succ']; ring
      exact ⟨hc_next, hmean_next, hcov_next, hEA_next, le_trans hstepL hlyapK⟩
  -- For every `K : ℕ`, bound `|sliceConnectedCorrelator N L β O τ|` via `Fseq K`
  have hbd_K : ∀ K : ℕ,
      |sliceConnectedCorrelator N L β O τ| ≤
        (∑ e ∈ B₀, linkOsc e O) *
          ((ρ / (1 - ρ)) * weightedOscSum τ₀ γ A O +
            (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A O) * ρ ^ K) := by
    intro K
    rcases hiter K with ⟨hcK, hmeanK, hcovK, hEAK, hlyapK⟩
    set μO : ℝ := wilsonExpectation N L β O
    have hμG_eq : μG = μO := wilsonExpectation_timeShiftConfig β τ₀ O
    have hcorr_eq :
        sliceConnectedCorrelator N L β O τ =
          wilsonExpectation N L β
            (fun U => (Fseq K U - wilsonExpectation N L β (Fseq K)) *
              (G U - wilsonExpectation N L β G)) := by
      unfold sliceConnectedCorrelator
      change wilsonExpectation N L β (fun U => (O U - μO) * (G U - μO)) =
        wilsonExpectation N L β (fun U => (Fseq K U - wilsonExpectation N L β (Fseq K)) * (G U - μG))
      rw [hmeanK, hμG_eq]
      rw [hμG_eq] at hcovK
      have hpt1 : (fun U => (O U - μO) * (G U - μO)) =
          fun U => O U * (G U - μO) + (-μO) * (G U - μO) := by funext U; ring
      have hpt2 : (fun U => (Fseq K U - μO) * (G U - μO)) =
          fun U => Fseq K U * (G U - μO) + (-μO) * (G U - μO) := by funext U; ring
      rw [hpt1, hpt2,
        wilsonExpectation_add β
          (f := fun U => O U * (G U - μO))
          (g := fun U => -μO * (G U - μO))
          (hO_cont.mul (hG_cont.sub continuous_const))
          (continuous_const.mul (hG_cont.sub continuous_const)),
        wilsonExpectation_add β
          (f := fun U => Fseq K U * (G U - μO))
          (g := fun U => -μO * (G U - μO))
          (hcK.mul (hG_cont.sub continuous_const))
          (continuous_const.mul (hG_cont.sub continuous_const)),
        hcovK]
    have hcov_bd := abs_wilsonCovariance_le_mul_sum_linkOsc β hcK hG_cont B hG_supp
    rw [hGB_sum, ← hcorr_eq] at hcov_bd
    have hsplit_univ :
        ∑ e : Link4D L, linkOsc e (Fseq K) =
          (∑ b ∈ B, linkOsc b (Fseq K)) + (∑ e ∈ A, linkOsc e (Fseq K)) := by
      have h := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Link4D L)))
        (p := fun e => e ∈ B) (f := fun e => linkOsc e (Fseq K))
      have hfiltB : (Finset.univ : Finset (Link4D L)).filter (fun e => e ∈ B) = B := by
        ext e; simp
      rw [hfiltB] at h
      exact h.symm
    have hB_eq_w : ∑ b ∈ B, linkOsc b (Fseq K) = weightedOscSum τ₀ γ B (Fseq K) := by
      unfold weightedOscSum linkWeight
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb0 : b.1 0 = τ₀ := (Finset.mem_filter.mp hb).2.2
      rw [hb0, circleDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    have hB_le : ∑ b ∈ B, linkOsc b (Fseq K) ≤
        (ρ / (1 - ρ)) * weightedOscSum τ₀ γ A O := by
      rw [hB_eq_w]
      have hEAK_nn : 0 ≤ ρ * weightedOscSum τ₀ γ A (Fseq K) :=
        mul_nonneg hρ_nn (weightedOscSum_nonneg τ₀ γ A hcK)
      have h1 : (1 - ρ) * weightedOscSum τ₀ γ B (Fseq K) ≤ ρ * weightedOscSum τ₀ γ A O := by
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h1mρ_pos, mul_comm]
      exact h1
    have hA_le : ∑ e ∈ A, linkOsc e (Fseq K) ≤
        (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A O) * ρ ^ K := by
      calc
        ∑ e ∈ A, linkOsc e (Fseq K)
            ≤ ∑ e ∈ A, Real.exp (γ * (L 0 : ℝ)) *
                (linkWeight τ₀ γ e * linkOsc e (Fseq K)) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hdist_le : (circleDist (e.1 0) τ₀ : ℝ) ≤ (L 0 : ℝ) := by
                have hnat : circleDist (e.1 0) τ₀ ≤ L 0 :=
                  le_trans (Nat.min_le_left _ _) (le_of_lt (ZMod.val_lt _))
                exact_mod_cast hnat
              have hexp_ge : (1 : ℝ) ≤ Real.exp (γ * (L 0 : ℝ)) * linkWeight τ₀ γ e := by
                unfold linkWeight
                rw [← Real.exp_add]
                exact Real.one_le_exp (by nlinarith)
              have hosc_nn : 0 ≤ linkOsc e (Fseq K) := linkOsc_nonneg e hcK
              calc
                linkOsc e (Fseq K) = 1 * linkOsc e (Fseq K) := (one_mul _).symm
                _ ≤ (Real.exp (γ * (L 0 : ℝ)) * linkWeight τ₀ γ e) * linkOsc e (Fseq K) :=
                    mul_le_mul_of_nonneg_right hexp_ge hosc_nn
                _ = Real.exp (γ * (L 0 : ℝ)) * (linkWeight τ₀ γ e * linkOsc e (Fseq K)) :=
                    mul_assoc _ _ _
        _ = Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A (Fseq K) := by
              rw [← Finset.mul_sum]; rfl
        _ ≤ Real.exp (γ * (L 0 : ℝ)) * (ρ ^ K * weightedOscSum τ₀ γ A O) :=
              mul_le_mul_of_nonneg_left hEAK (le_of_lt (Real.exp_pos _))
        _ = (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A O) * ρ ^ K := by ring
    have hB₀_nn : 0 ≤ ∑ e ∈ B₀, linkOsc e O :=
      Finset.sum_nonneg fun e _ => linkOsc_nonneg e hO_cont
    calc
      |sliceConnectedCorrelator N L β O τ|
          ≤ (∑ e ∈ B₀, linkOsc e O) * (∑ e : Link4D L, linkOsc e (Fseq K)) := hcov_bd
      _ = (∑ e ∈ B₀, linkOsc e O) *
            ((∑ b ∈ B, linkOsc b (Fseq K)) + (∑ e ∈ A, linkOsc e (Fseq K))) := by
          rw [hsplit_univ]
      _ ≤ (∑ e ∈ B₀, linkOsc e O) *
            ((ρ / (1 - ρ)) * weightedOscSum τ₀ γ A O +
              (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A O) * ρ ^ K) :=
          mul_le_mul_of_nonneg_left (add_le_add hB_le hA_le) hB₀_nn
  -- Let `K → ∞` using `ρ ^ K → 0`
  have hpow_zero : Tendsto (fun K : ℕ => ρ ^ K) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ
  have hrhs_lim :
      Tendsto
        (fun K : ℕ =>
          (∑ e ∈ B₀, linkOsc e O) *
            ((ρ / (1 - ρ)) * weightedOscSum τ₀ γ A O +
              (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A O) * ρ ^ K))
        atTop
        (nhds ((∑ e ∈ B₀, linkOsc e O) *
          ((ρ / (1 - ρ)) * weightedOscSum τ₀ γ A O +
            (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A O) * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow_zero))
  have hlim_le := ge_of_tendsto hrhs_lim (Filter.Eventually.of_forall hbd_K)
  rw [mul_zero, add_zero, hEA_O] at hlim_le
  calc
    |sliceConnectedCorrelator N L β O τ|
        ≤ (∑ e ∈ B₀, linkOsc e O) *
            (ρ / (1 - ρ) *
              (Real.exp (-γ * ((min τ (L 0 - τ) : ℕ) : ℝ)) * ∑ e ∈ B₀, linkOsc e O)) := hlim_le
    _ = (ρ / (1 - ρ)) * (∑ e ∈ B₀, linkOsc e O) ^ 2 *
          Real.exp (-γ * ((min τ (L 0 - τ) : ℕ) : ℝ)) := by ring

/-! ## Section 3: Volume-Independent `SU(N)` Spatial-Plaquette Variance Lower Bound and Oscillation Bound -/

/-- Intrinsic `SU(N)` Haar variance of the normalized fundamental trace `M ↦ Re Tr(M) / N`. -/
noncomputable def haarTraceVariance (N : ℕ) : ℝ :=
  ∫ M : SUN N,
    (M.1.trace.re / (N : ℝ) -
      ∫ M' : SUN N, M'.1.trace.re / (N : ℝ) ∂(sunHaar N)) ^ 2
    ∂(sunHaar N)

theorem haarTraceVariance_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < haarTraceVariance N := by
  let f : SUN N → ℝ := fun M => M.1.trace.re / (N : ℝ)
  have hf_cont : Continuous f :=
    (Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)).div_const _
  let L₀ : Fin 4 → ℕ := fun _ => 2
  have : ∀ μ, NeZero (L₀ μ) := fun _ => ⟨by decide⟩
  let x₀ : Site4D L₀ := fun _ => 0
  rcases zeroSliceSpatialPlaquette_nonconstant (N := N) (L := L₀) hN (fun _ => le_rfl) x₀ with
    ⟨U₁, U₂, hne⟩
  let M₁ : SUN N := plaquetteHolonomy U₁ (zeroSlicePlaquette12 x₀)
  let M₂ : SUN N := plaquetteHolonomy U₂ (zeroSlicePlaquette12 x₀)
  have hf_ne : f M₁ ≠ f M₂ := hne
  set m₀ : ℝ := ∫ M' : SUN N, f M' ∂(sunHaar N)
  have hex : ∃ M₀ : SUN N, (f M₀ - m₀) ^ 2 ≠ 0 := by
    by_cases h1 : f M₁ = m₀
    · refine ⟨M₂, pow_ne_zero 2 (sub_ne_zero.mpr fun h2 => hf_ne (h1.trans h2.symm))⟩
    · exact ⟨M₁, pow_ne_zero 2 (sub_ne_zero.mpr h1)⟩
  rcases hex with ⟨M₀, hM₀⟩
  unfold haarTraceVariance
  exact ((hf_cont.sub continuous_const).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) hM₀

private theorem haarTraceVariance_le_mul_right_sq {N : ℕ} (W : SUN N) (c : ℝ) :
    haarTraceVariance N ≤
      ∫ V : SUN N, ((V * W).1.trace.re / (N : ℝ) - c) ^ 2 ∂(sunHaar N) := by
  let f : SUN N → ℝ := fun M => M.1.trace.re / (N : ℝ)
  have hf_cont : Continuous f :=
    (Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)).div_const _
  have hshift :=
    integral_mul_right_eq_self (μ := sunHaar N) (fun M : SUN N => (f M - c) ^ 2) W
  dsimp only [f] at hshift
  rw [hshift]
  set m₀ : ℝ := ∫ M' : SUN N, f M' ∂(sunHaar N)
  have hf_int : Integrable f (sunHaar N) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean_zero : ∫ M : SUN N, (f M - m₀) ∂(sunHaar N) = 0 := by
    rw [integral_sub hf_int (integrable_const m₀), integral_const]
    simp [Measure.real, m₀, f]
  have hdecomp :
      (fun M : SUN N => (f M - c) ^ 2) =
        fun M => ((f M - m₀) ^ 2 + (m₀ - c) ^ 2) + (2 * (m₀ - c)) * (f M - m₀) := by
    funext M; ring
  have hint1 : Integrable (fun M : SUN N => (f M - m₀) ^ 2 + (m₀ - c) ^ 2) (sunHaar N) :=
    (((hf_cont.sub continuous_const).pow 2).add continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun M : SUN N => (2 * (m₀ - c)) * (f M - m₀)) (sunHaar N) :=
    (continuous_const.mul (hf_cont.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sq : Integrable (fun M : SUN N => (f M - m₀) ^ 2) (sunHaar N) :=
    ((hf_cont.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change haarTraceVariance N ≤ ∫ M : SUN N, (f M - c) ^ 2 ∂(sunHaar N)
  rw [hdecomp,
    integral_add (f := fun M : SUN N => (f M - m₀) ^ 2 + (m₀ - c) ^ 2)
      (g := fun M : SUN N => (2 * (m₀ - c)) * (f M - m₀)) hint1 hint2,
    integral_const_mul, hmean_zero, mul_zero, add_zero,
    integral_add (f := fun M : SUN N => (f M - m₀) ^ 2)
      (g := fun _ : SUN N => (m₀ - c) ^ 2) hint_sq (integrable_const _),
    integral_const]
  have hconst_nn : 0 ≤ (sunHaar N).real Set.univ • (m₀ - c) ^ 2 := by
    simp [Measure.real, sq_nonneg]
  change haarTraceVariance N ≤ haarTraceVariance N + (sunHaar N).real Set.univ • (m₀ - c) ^ 2
  linarith

private theorem wilsonExpectation_mono {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ U, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  unfold wilsonExpectation
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
  exact integral_mono
    ((hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))

private theorem abs_zeroSliceSpatialPlaquette_le_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} (x : Site4D L) (U : GaugeConfig N L) :
    |zeroSliceSpatialPlaquette x U| ≤ 1 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold zeroSliceSpatialPlaquette
  rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
  exact abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp
      (plaquetteHolonomy U (zeroSlicePlaquette12 x)).2).1)

/-- **Volume-Uniform Two-Sided Zero-Time Variance Bracket for `zeroSliceSpatialPlaquette`**:
For **every** gauge rank `N ≥ 2`, **every** 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), **every**
`β ≥ 0`, and **every** site `x : Site4D L`,
`Real.exp (-12 * β) * haarTraceVariance N ≤
  sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 ≤ 1`,
completely independent of `L_0, L_1, L_2, L_3`. -/
theorem zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) (x : Site4D L) :
    Real.exp (-12 * β) * haarTraceVariance N ≤
        sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 ∧
      sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 ≤ 1 := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let P : GaugeConfig N L → ℝ := zeroSliceSpatialPlaquette x
  have hP_cont : Continuous P := continuous_zeroSliceSpatialPlaquette x
  set μP : ℝ := wilsonExpectation N L β P
  have hcorr0 :
      sliceConnectedCorrelator N L β P 0 =
        wilsonExpectation N L β (fun U => (P U - μP) ^ 2) := by
    unfold sliceConnectedCorrelator
    have hcast : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
    simp_rw [hcast, timeShiftConfig_zero, sq]
    rfl
  refine ⟨?_, ?_⟩
  · -- Lower bound via conditional total variance on link `e₀ = plaquetteBoundaryLinks p₀ 0`
    let p₀ : Plaquette4D L := zeroSlicePlaquette12 x
    let e₀ : Link4D L := plaquetteBoundaryLinks p₀ 0
    let Q : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β P
    have hQ_cont : Continuous Q := continuous_linkGibbsUpdate e₀ β hP_cont
    let H : GaugeConfig N L → ℝ := fun U => (P U - Q U) ^ 2
    have hH_cont : Continuous H := (hP_cont.sub hQ_cont).pow 2
    have hcross_eq :
        wilsonExpectation N L β (fun U => Q U * (Q U - μP)) =
          wilsonExpectation N L β (fun U => P U * (Q U - μP)) :=
      wilsonExpectation_linkGibbsUpdate_mul e₀ β hP_cont (hQ_cont.sub continuous_const)
        fun U V => congrArg (· - μP) (linkGibbsUpdate_update_self e₀ β P U V)
    have htot_var :
        wilsonExpectation N L β H ≤ sliceConnectedCorrelator N L β P 0 := by
      rw [hcorr0]
      have hdecomp :
          (fun U => (P U - μP) ^ 2) =
            fun U =>
              (H U + (Q U - μP) ^ 2) +
                (2 * (P U * (Q U - μP)) + (-2) * (Q U * (Q U - μP))) := by
        funext U; dsimp only [H]; ring
      rw [hdecomp,
        wilsonExpectation_add β
          (f := fun U => H U + (Q U - μP) ^ 2)
          (g := fun U => 2 * (P U * (Q U - μP)) + -2 * (Q U * (Q U - μP)))
          (hH_cont.add ((hQ_cont.sub continuous_const).pow 2))
          ((continuous_const.mul (hP_cont.mul (hQ_cont.sub continuous_const))).add
            (continuous_const.mul (hQ_cont.mul (hQ_cont.sub continuous_const)))),
        wilsonExpectation_add β
          (f := H) (g := fun U => (Q U - μP) ^ 2)
          hH_cont ((hQ_cont.sub continuous_const).pow 2),
        wilsonExpectation_add β
          (f := fun U => 2 * (P U * (Q U - μP)))
          (g := fun U => -2 * (Q U * (Q U - μP)))
          (continuous_const.mul (hP_cont.mul (hQ_cont.sub continuous_const)))
          (continuous_const.mul (hQ_cont.mul (hQ_cont.sub continuous_const))),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul, hcross_eq]
      have hQsq_nn : 0 ≤ wilsonExpectation N L β (fun U => (Q U - μP) ^ 2) := by
        have h0 : (0 : ℝ) = wilsonExpectation N L β (fun _ => (0 : ℝ)) := by
          rw [wilsonExpectation_const]
        rw [h0]
        exact wilsonExpectation_mono β continuous_const
          ((hQ_cont.sub continuous_const).pow 2) fun _ => sq_nonneg _
      linarith
    have htower : wilsonExpectation N L β H =
        wilsonExpectation N L β (linkGibbsUpdate e₀ β H) :=
      (wilsonExpectation_linkGibbsUpdate e₀ β hH_cont).symm
    have hpt_lb : ∀ U : GaugeConfig N L,
        Real.exp (-12 * β) * haarTraceVariance N ≤ linkGibbsUpdate e₀ β H U := by
      intro U
      have hker_bounds : ∀ V : SUN N,
          Real.exp (-12 * β) ≤ linkLocalKernel e₀ β U V ∧
            linkLocalKernel e₀ β U V ≤ 1 := by
        intro V
        have hsum_bounds :
            0 ≤ ∑ p ∈ incidentPlaquettes e₀,
                (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ)) ∧
              ∑ p ∈ incidentPlaquettes e₀,
                (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ)) ≤
                12 := by
          refine ⟨Finset.sum_nonneg fun p _ => ?_, ?_⟩
          · have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp
                (plaquetteHolonomy (Function.update U e₀ V) p).2).1)
            have hle : ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ) ≤ 1 :=
              (div_le_one hNr_pos).mpr (abs_le.mp habs).2
            linarith
          · calc
              ∑ p ∈ incidentPlaquettes e₀,
                  (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ))
                  ≤ ∑ _p ∈ incidentPlaquettes e₀, (2 : ℝ) := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
                      ((Matrix.mem_specialUnitaryGroup_iff.mp
                        (plaquetteHolonomy (Function.update U e₀ V) p).2).1)
                    have hge : (-1 : ℝ) ≤
                        ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ) := by
                      rw [le_div_iff₀ hNr_pos]
                      linarith [(abs_le.mp habs).1]
                    linarith
              _ = ((incidentPlaquettes e₀).card : ℝ) * 2 := by simp
              _ ≤ 6 * 2 := by
                  have h6 : ((incidentPlaquettes e₀).card : ℝ) ≤ 6 := by
                    exact_mod_cast card_incidentPlaquettes_le_six e₀
                  linarith
              _ = 12 := by norm_num
        unfold linkLocalKernel linkLocalAction
        refine ⟨Real.exp_le_exp.mpr (by nlinarith [hsum_bounds.2]),
          Real.exp_le_one_iff.mpr (by nlinarith [hsum_bounds.1])⟩
      have hden_pos : 0 < linkLocalDenom e₀ β U := linkLocalDenom_pos e₀ β U
      have hden_le1 : linkLocalDenom e₀ β U ≤ 1 := by
        unfold linkLocalDenom
        calc
          ∫ V : SUN N, linkLocalKernel e₀ β U V ∂(sunHaar N)
              ≤ ∫ _V : SUN N, (1 : ℝ) ∂(sunHaar N) :=
                integral_mono
                  ((continuous_linkLocalKernel_right e₀ β U).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (integrable_const 1) fun V => (hker_bounds V).2
          _ = 1 := by simp [Measure.real]
      have hcU : Continuous (fun V : SUN N => Function.update U e₀ V) := by
        refine continuous_pi fun e => ?_
        by_cases h : e = e₀
        · rw [h]
          have hfn : (fun V : SUN N => Function.update U e₀ V e₀) = id :=
            funext fun V => Function.update_self e₀ V U
          rw [hfn]; exact continuous_id
        · have hfn : (fun V : SUN N => Function.update U e₀ V e) = fun _ => U e :=
            funext fun V => Function.update_of_ne h V U
          rw [hfn]; exact continuous_const
      have hHU_eq : ∀ V : SUN N, H (Function.update U e₀ V) = (P (Function.update U e₀ V) - Q U) ^ 2 := by
        intro V
        dsimp only [H, Q]
        rw [linkGibbsUpdate_update_self]
      have hinj := plaquetteBoundaryLinks_injective hL p₀
      have hne1 : plaquetteBoundaryLinks p₀ 1 ≠ e₀ := fun h =>
        absurd (hinj h) (show (1 : Fin 4) ≠ 0 by decide)
      have hne2 : plaquetteBoundaryLinks p₀ 2 ≠ e₀ := fun h =>
        absurd (hinj h) (show (2 : Fin 4) ≠ 0 by decide)
      have hne3 : plaquetteBoundaryLinks p₀ 3 ≠ e₀ := fun h =>
        absurd (hinj h) (show (3 : Fin 4) ≠ 0 by decide)
      let W : SUN N :=
        U (plaquetteBoundaryLinks p₀ 1) *
          (U (plaquetteBoundaryLinks p₀ 2))⁻¹ *
          (U (plaquetteBoundaryLinks p₀ 3))⁻¹
      have hPU_eq : ∀ V : SUN N, P (Function.update U e₀ V) = (V * W).1.trace.re / (N : ℝ) := by
        intro V
        dsimp only [P, zeroSliceSpatialPlaquette]
        change (plaquetteHolonomy (Function.update U e₀ V) p₀).1.trace.re / (N : ℝ) = _
        have hhol : plaquetteHolonomy (Function.update U e₀ V) p₀ = V * W := by
          change Function.update U e₀ V (plaquetteBoundaryLinks p₀ 0) *
              Function.update U e₀ V (plaquetteBoundaryLinks p₀ 1) *
              (Function.update U e₀ V (plaquetteBoundaryLinks p₀ 2))⁻¹ *
              (Function.update U e₀ V (plaquetteBoundaryLinks p₀ 3))⁻¹ = V * W
          change Function.update U e₀ V e₀ *
              Function.update U e₀ V (plaquetteBoundaryLinks p₀ 1) *
              (Function.update U e₀ V (plaquetteBoundaryLinks p₀ 2))⁻¹ *
              (Function.update U e₀ V (plaquetteBoundaryLinks p₀ 3))⁻¹ = V * W
          rw [Function.update_self, Function.update_of_ne hne1,
            Function.update_of_ne hne2, Function.update_of_ne hne3]
          dsimp only [W]
          group
        rw [hhol]
      have hnum_ge :
          Real.exp (-12 * β) * haarTraceVariance N ≤
            ∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N) := by
        calc
          Real.exp (-12 * β) * haarTraceVariance N
              ≤ Real.exp (-12 * β) *
                  ∫ V : SUN N, ((V * W).1.trace.re / (N : ℝ) - Q U) ^ 2 ∂(sunHaar N) :=
                mul_le_mul_of_nonneg_left (haarTraceVariance_le_mul_right_sq W (Q U))
                  (le_of_lt (Real.exp_pos _))
          _ = ∫ V : SUN N,
                Real.exp (-12 * β) * (P (Function.update U e₀ V) - Q U) ^ 2 ∂(sunHaar N) := by
                rw [← integral_const_mul]
                refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
                dsimp only
                rw [hPU_eq V]
          _ ≤ ∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N) := by
                refine integral_mono
                  ((continuous_const.mul (((hP_cont.comp hcU).sub continuous_const).pow 2)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (((hH_cont.comp hcU).mul (continuous_linkLocalKernel_right e₀ β U)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)) fun V => ?_
                rw [hHU_eq V, mul_comm (Real.exp (-12 * β))]
                exact mul_le_mul_of_nonneg_left (hker_bounds V).1 (sq_nonneg _)
      unfold linkGibbsUpdate
      have hnum_nn : 0 ≤ Real.exp (-12 * β) * haarTraceVariance N :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (haarTraceVariance_pos hN))
      calc
        Real.exp (-12 * β) * haarTraceVariance N
            = (Real.exp (-12 * β) * haarTraceVariance N) / 1 := (div_one _).symm
        _ ≤ (Real.exp (-12 * β) * haarTraceVariance N) / linkLocalDenom e₀ β U :=
            div_le_div_of_nonneg_left hnum_nn hden_pos hden_le1
        _ ≤ (∫ V : SUN N, H (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N)) /
              linkLocalDenom e₀ β U :=
            div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
    calc
      Real.exp (-12 * β) * haarTraceVariance N
          = wilsonExpectation N L β (fun _ => Real.exp (-12 * β) * haarTraceVariance N) :=
            (wilsonExpectation_const β _).symm
      _ ≤ wilsonExpectation N L β (linkGibbsUpdate e₀ β H) :=
          wilsonExpectation_mono β continuous_const
            (continuous_linkGibbsUpdate e₀ β hH_cont) hpt_lb
      _ = wilsonExpectation N L β H := htower.symm
      _ ≤ sliceConnectedCorrelator N L β P 0 := htot_var
  · -- Upper bound `C_{P_{12}}(0) ≤ 1`
    rw [hcorr0]
    have hvar_split :
        (fun U => (P U - μP) ^ 2) =
          fun U => ((P U) ^ 2 + (-2 * μP) * P U) + μP ^ 2 := by
      funext U; ring
    rw [hvar_split,
      wilsonExpectation_add β
        (f := fun U => (P U) ^ 2 + (-2 * μP) * P U)
        (g := fun _ => μP ^ 2)
        ((hP_cont.pow 2).add (continuous_const.mul hP_cont))
        continuous_const,
      wilsonExpectation_add β
        (f := fun U => (P U) ^ 2)
        (g := fun U => (-2 * μP) * P U)
        (hP_cont.pow 2) (continuous_const.mul hP_cont),
      wilsonExpectation_const_mul, wilsonExpectation_const]
    have hPsq_le1 : wilsonExpectation N L β (fun U => (P U) ^ 2) ≤ 1 := by
      calc
        wilsonExpectation N L β (fun U => (P U) ^ 2)
            ≤ wilsonExpectation N L β (fun _ => (1 : ℝ)) :=
              wilsonExpectation_mono β (hP_cont.pow 2) continuous_const fun U => by
                have habs := abs_zeroSliceSpatialPlaquette_le_one hN1 x U
                have hsq : |P U| ^ 2 ≤ 1 ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) habs 2
                simpa only [sq_abs, one_pow] using hsq
        _ = 1 := wilsonExpectation_const β 1
    have hμP_sq_nn : 0 ≤ μP ^ 2 := sq_nonneg μP
    nlinarith

/-- **Volume-Uniform `S₃`-Symmetric Spatial Plaquette Zero-Time Variance Lower Bound**:
Conditioning on all links outside the single spatial link `e₁ = (shiftSite (update x 0 0) 1, 2)`
(which lies on the boundary of `P_{12}` and is disjoint from both `P_{13}` and `P_{23}` whenever
`∀ μ, 2 ≤ L μ`) proves
`(1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
  sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 ≤ 1`
uniformly across all 4D periodic tori `L` (`∀ μ, 2 ≤ L μ`), `N ≥ 2`, and `β ≥ 0`. -/
theorem zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) (x : Site4D L) :
    (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
        sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 ∧
      sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 ≤ 1 := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let P : GaugeConfig N L → ℝ := zeroSliceCubicScalarPlaquette x
  have hP_cont : Continuous P := continuous_zeroSliceCubicScalarPlaquette x
  set μP : ℝ := wilsonExpectation N L β P
  have hcorr0 :
      sliceConnectedCorrelator N L β P 0 =
        wilsonExpectation N L β (fun U => (P U - μP) ^ 2) := by
    unfold sliceConnectedCorrelator
    have hcast : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
    simp_rw [hcast, timeShiftConfig_zero, sq]
    rfl
  have habs_P_le1 : ∀ U : GaugeConfig N L, |P U| ≤ 1 := by
    intro U
    dsimp only [P, zeroSliceCubicScalarPlaquette]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (N : ℝ)),
      div_le_one (by positivity : (0 : ℝ) < 3 * (N : ℝ))]
    calc
      |∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re|
          ≤ ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
              |(plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, (N : ℝ) :=
            Finset.sum_le_sum fun q _ =>
              abs_re_trace_le_dim_of_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).2).1)
      _ = (Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } : ℝ) * (N : ℝ) := by simp
      _ = 3 * (N : ℝ) := by
            have hcard : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
            rw [hcard]; norm_num
  refine ⟨?_, ?_⟩
  · let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
    let p₀ : Plaquette4D L := zeroSliceSpatialPlanePlaquette x q12
    let e₁ : Link4D L := plaquetteBoundaryLinks p₀ 1
    let Q : GaugeConfig N L → ℝ := linkGibbsUpdate e₁ β P
    have hQ_cont : Continuous Q := continuous_linkGibbsUpdate e₁ β hP_cont
    let H : GaugeConfig N L → ℝ := fun U => (P U - Q U) ^ 2
    have hH_cont : Continuous H := (hP_cont.sub hQ_cont).pow 2
    have hcross_eq :
        wilsonExpectation N L β (fun U => Q U * (Q U - μP)) =
          wilsonExpectation N L β (fun U => P U * (Q U - μP)) :=
      wilsonExpectation_linkGibbsUpdate_mul e₁ β hP_cont (hQ_cont.sub continuous_const)
        fun U V => congrArg (· - μP) (linkGibbsUpdate_update_self e₁ β P U V)
    have htot_var :
        wilsonExpectation N L β H ≤ sliceConnectedCorrelator N L β P 0 := by
      rw [hcorr0]
      have hdecomp :
          (fun U => (P U - μP) ^ 2) =
            fun U =>
              (H U + (Q U - μP) ^ 2) +
                (2 * (P U * (Q U - μP)) + (-2) * (Q U * (Q U - μP))) := by
        funext U; dsimp only [H]; ring
      rw [hdecomp,
        wilsonExpectation_add β
          (f := fun U => H U + (Q U - μP) ^ 2)
          (g := fun U => 2 * (P U * (Q U - μP)) + -2 * (Q U * (Q U - μP)))
          (hH_cont.add ((hQ_cont.sub continuous_const).pow 2))
          ((continuous_const.mul (hP_cont.mul (hQ_cont.sub continuous_const))).add
            (continuous_const.mul (hQ_cont.mul (hQ_cont.sub continuous_const)))),
        wilsonExpectation_add β
          (f := H) (g := fun U => (Q U - μP) ^ 2)
          hH_cont ((hQ_cont.sub continuous_const).pow 2),
        wilsonExpectation_add β
          (f := fun U => 2 * (P U * (Q U - μP)))
          (g := fun U => -2 * (Q U * (Q U - μP)))
          (continuous_const.mul (hP_cont.mul (hQ_cont.sub continuous_const)))
          (continuous_const.mul (hQ_cont.mul (hQ_cont.sub continuous_const))),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul, hcross_eq]
      have hQsq_nn : 0 ≤ wilsonExpectation N L β (fun U => (Q U - μP) ^ 2) := by
        have h0 : (0 : ℝ) = wilsonExpectation N L β (fun _ => (0 : ℝ)) := by
          rw [wilsonExpectation_const]
        rw [h0]
        exact wilsonExpectation_mono β continuous_const
          ((hQ_cont.sub continuous_const).pow 2) fun _ => sq_nonneg _
      linarith
    have htower : wilsonExpectation N L β H =
        wilsonExpectation N L β (linkGibbsUpdate e₁ β H) :=
      (wilsonExpectation_linkGibbsUpdate e₁ β hH_cont).symm
    have hnot_mem_other : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, q ≠ q12 →
        e₁ ∉ boundaryFinset (zeroSliceSpatialPlanePlaquette x q) := by
      rintro ⟨⟨a, b⟩, hab⟩ hne hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have he₁_def : e₁ = (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
      rw [he₁_def] at hj
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · exact hne rfl
      · -- `(a, b) = (0, 2)`: directions `1` and `3`, neither is `2`
        fin_cases j <;>
          { have hd := congrArg Prod.snd hj
            dsimp [plaquetteBoundaryLinks, zeroSliceSpatialPlanePlaquette] at hd
            exact absurd hd (by decide) }
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · -- `(a, b) = (1, 2)`: directions `2` and `3`; all 4 base sites have coord `1` equal to `x 1`
        have h1_ne : (shiftSite (Function.update x 0 0) 1) 1 ≠ (Function.update x 0 0) 1 := by
          intro hc
          refine shiftSite_ne_self hL (Function.update x 0 0) 1 ?_
          ext ρ
          by_cases hρ : ρ = 1
          · subst hρ; exact hc
          · simp [shiftSite, Function.update_of_ne hρ]
        fin_cases j <;>
          { have hs := congrArg (fun e : Link4D L => e.1 1) hj
            dsimp [plaquetteBoundaryLinks, zeroSliceSpatialPlanePlaquette] at hs
            simp only [shiftSite, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3)] at hs
            exact h1_ne hs.symm }
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    have hpt_lb : ∀ U : GaugeConfig N L,
        (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤ linkGibbsUpdate e₁ β H U := by
      intro U
      have hker_bounds : ∀ V : SUN N,
          Real.exp (-12 * β) ≤ linkLocalKernel e₁ β U V ∧
            linkLocalKernel e₁ β U V ≤ 1 := by
        intro V
        have hsum_bounds :
            0 ≤ ∑ p ∈ incidentPlaquettes e₁,
                (1 - ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ)) ∧
              ∑ p ∈ incidentPlaquettes e₁,
                (1 - ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ)) ≤
                12 := by
          refine ⟨Finset.sum_nonneg fun p _ => ?_, ?_⟩
          · have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp
                (plaquetteHolonomy (Function.update U e₁ V) p).2).1)
            have hle : ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ) ≤ 1 :=
              (div_le_one hNr_pos).mpr (abs_le.mp habs).2
            linarith
          · calc
              ∑ p ∈ incidentPlaquettes e₁,
                  (1 - ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ))
                  ≤ ∑ _p ∈ incidentPlaquettes e₁, (2 : ℝ) := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
                      ((Matrix.mem_specialUnitaryGroup_iff.mp
                        (plaquetteHolonomy (Function.update U e₁ V) p).2).1)
                    have hge : (-1 : ℝ) ≤
                        ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ) := by
                      rw [le_div_iff₀ hNr_pos]
                      linarith [(abs_le.mp habs).1]
                    linarith
              _ = ((incidentPlaquettes e₁).card : ℝ) * 2 := by simp
              _ ≤ 6 * 2 := by
                  have h6 : ((incidentPlaquettes e₁).card : ℝ) ≤ 6 := by
                    exact_mod_cast card_incidentPlaquettes_le_six e₁
                  linarith
              _ = 12 := by norm_num
        unfold linkLocalKernel linkLocalAction
        refine ⟨Real.exp_le_exp.mpr (by nlinarith [hsum_bounds.2]),
          Real.exp_le_one_iff.mpr (by nlinarith [hsum_bounds.1])⟩
      have hden_pos : 0 < linkLocalDenom e₁ β U := linkLocalDenom_pos e₁ β U
      have hden_le1 : linkLocalDenom e₁ β U ≤ 1 := by
        unfold linkLocalDenom
        calc
          ∫ V : SUN N, linkLocalKernel e₁ β U V ∂(sunHaar N)
              ≤ ∫ _V : SUN N, (1 : ℝ) ∂(sunHaar N) :=
                integral_mono
                  ((continuous_linkLocalKernel_right e₁ β U).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (integrable_const 1) fun V => (hker_bounds V).2
          _ = 1 := by simp [Measure.real]
      have hcU : Continuous (fun V : SUN N => Function.update U e₁ V) := by
        refine continuous_pi fun e => ?_
        by_cases h : e = e₁
        · rw [h]
          have hfn : (fun V : SUN N => Function.update U e₁ V e₁) = id :=
            funext fun V => Function.update_self e₁ V U
          rw [hfn]; exact continuous_id
        · have hfn : (fun V : SUN N => Function.update U e₁ V e) = fun _ => U e :=
            funext fun V => Function.update_of_ne h V U
          rw [hfn]; exact continuous_const
      have hHU_eq : ∀ V : SUN N,
          H (Function.update U e₁ V) = (P (Function.update U e₁ V) - Q U) ^ 2 := by
        intro V; dsimp only [H, Q]; rw [linkGibbsUpdate_update_self]
      have hinj := plaquetteBoundaryLinks_injective hL p₀
      have hne0 : plaquetteBoundaryLinks p₀ 0 ≠ e₁ := fun h =>
        absurd (hinj h) (show (0 : Fin 4) ≠ 1 by decide)
      have hne2 : plaquetteBoundaryLinks p₀ 2 ≠ e₁ := fun h =>
        absurd (hinj h) (show (2 : Fin 4) ≠ 1 by decide)
      have hne3 : plaquetteBoundaryLinks p₀ 3 ≠ e₁ := fun h =>
        absurd (hinj h) (show (3 : Fin 4) ≠ 1 by decide)
      let W : SUN N :=
        (U (plaquetteBoundaryLinks p₀ 2))⁻¹ *
          (U (plaquetteBoundaryLinks p₀ 3))⁻¹ *
          U (plaquetteBoundaryLinks p₀ 0)
      let c_rest : ℝ :=
        (∑ q ∈ (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12,
          (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) / (3 * (N : ℝ))
      have hPU_eq : ∀ V : SUN N,
          P (Function.update U e₁ V) =
            c_rest + (1 / 3 : ℝ) * ((V * W).1.trace.re / (N : ℝ)) := by
        intro V
        dsimp only [P, zeroSliceCubicScalarPlaquette, c_rest]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q12)]
        have hother_eq :
            (∑ q ∈ (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12,
              (plaquetteHolonomy (Function.update U e₁ V)
                (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) =
            ∑ q ∈ (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12,
              (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset
            (hnot_mem_other q (Finset.ne_of_mem_erase hq))]
        rw [hother_eq]
        have hhol12 :
            (plaquetteHolonomy (Function.update U e₁ V) p₀).1.trace = (V * W).1.trace := by
          have hmul : plaquetteHolonomy (Function.update U e₁ V) p₀ =
              U (plaquetteBoundaryLinks p₀ 0) * V *
                (U (plaquetteBoundaryLinks p₀ 2))⁻¹ *
                (U (plaquetteBoundaryLinks p₀ 3))⁻¹ := by
            change Function.update U e₁ V (plaquetteBoundaryLinks p₀ 0) *
                Function.update U e₁ V e₁ *
                (Function.update U e₁ V (plaquetteBoundaryLinks p₀ 2))⁻¹ *
                (Function.update U e₁ V (plaquetteBoundaryLinks p₀ 3))⁻¹ = _
            rw [Function.update_of_ne hne0, Function.update_self,
              Function.update_of_ne hne2, Function.update_of_ne hne3]
          rw [hmul]
          change ((U (plaquetteBoundaryLinks p₀ 0)).1 * V.1 *
              ((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
              ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1).trace =
            (V.1 * (((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
              ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1 *
              (U (plaquetteBoundaryLinks p₀ 0)).1)).trace
          have hassoc :
              (U (plaquetteBoundaryLinks p₀ 0)).1 * V.1 *
                ((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
                ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1 =
              (U (plaquetteBoundaryLinks p₀ 0)).1 *
                (V.1 * (((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
                  ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1)) := by
            simp only [Matrix.mul_assoc]
          rw [hassoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        change ((plaquetteHolonomy (Function.update U e₁ V) p₀).1.trace.re + _) / (3 * (N : ℝ)) = _
        rw [hhol12]
        ring
      have hnum_ge :
          (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
            ∫ V : SUN N, H (Function.update U e₁ V) * linkLocalKernel e₁ β U V ∂(sunHaar N) := by
        calc
          (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
              = (Real.exp (-12 * β) * (1 / 9 : ℝ)) * haarTraceVariance N := by ring
          _ ≤ (Real.exp (-12 * β) * (1 / 9 : ℝ)) *
                ∫ V : SUN N,
                  ((V * W).1.trace.re / (N : ℝ) - 3 * (Q U - c_rest)) ^ 2 ∂(sunHaar N) :=
              mul_le_mul_of_nonneg_left
                (haarTraceVariance_le_mul_right_sq W (3 * (Q U - c_rest)))
                (by positivity)
          _ = ∫ V : SUN N,
                Real.exp (-12 * β) * (P (Function.update U e₁ V) - Q U) ^ 2 ∂(sunHaar N) := by
                rw [← integral_const_mul]
                refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
                dsimp only
                rw [hPU_eq V]
                ring
          _ ≤ ∫ V : SUN N, H (Function.update U e₁ V) * linkLocalKernel e₁ β U V ∂(sunHaar N) := by
                refine integral_mono
                  ((continuous_const.mul (((hP_cont.comp hcU).sub continuous_const).pow 2)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (((hH_cont.comp hcU).mul (continuous_linkLocalKernel_right e₁ β U)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)) fun V => ?_
                rw [hHU_eq V, mul_comm (Real.exp (-12 * β))]
                exact mul_le_mul_of_nonneg_left (hker_bounds V).1 (sq_nonneg _)
      unfold linkGibbsUpdate
      have hnum_nn : 0 ≤ (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N :=
        mul_nonneg (by positivity) (le_of_lt (haarTraceVariance_pos hN))
      calc
        (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
            = ((1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) / 1 := (div_one _).symm
        _ ≤ ((1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) / linkLocalDenom e₁ β U :=
            div_le_div_of_nonneg_left hnum_nn hden_pos hden_le1
        _ ≤ (∫ V : SUN N, H (Function.update U e₁ V) * linkLocalKernel e₁ β U V ∂(sunHaar N)) /
              linkLocalDenom e₁ β U :=
            div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
    calc
      (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
          = wilsonExpectation N L β
              (fun _ => (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) :=
            (wilsonExpectation_const β _).symm
      _ ≤ wilsonExpectation N L β (linkGibbsUpdate e₁ β H) :=
          wilsonExpectation_mono β continuous_const
            (continuous_linkGibbsUpdate e₁ β hH_cont) hpt_lb
      _ = wilsonExpectation N L β H := htower.symm
      _ ≤ sliceConnectedCorrelator N L β P 0 := htot_var
  · rw [hcorr0]
    have hvar_split :
        (fun U => (P U - μP) ^ 2) =
          fun U => ((P U) ^ 2 + (-2 * μP) * P U) + μP ^ 2 := by
      funext U; ring
    rw [hvar_split,
      wilsonExpectation_add β
        (f := fun U => (P U) ^ 2 + (-2 * μP) * P U)
        (g := fun _ => μP ^ 2)
        ((hP_cont.pow 2).add (continuous_const.mul hP_cont))
        continuous_const,
      wilsonExpectation_add β
        (f := fun U => (P U) ^ 2)
        (g := fun U => (-2 * μP) * P U)
        (hP_cont.pow 2) (continuous_const.mul hP_cont),
      wilsonExpectation_const_mul, wilsonExpectation_const]
    have hPsq_le1 : wilsonExpectation N L β (fun U => (P U) ^ 2) ≤ 1 := by
      calc
        wilsonExpectation N L β (fun U => (P U) ^ 2)
            ≤ wilsonExpectation N L β (fun _ => (1 : ℝ)) :=
              wilsonExpectation_mono β (hP_cont.pow 2) continuous_const fun U => by
                have habs := habs_P_le1 U
                have hsq : |P U| ^ 2 ≤ 1 ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) habs 2
                simpa only [sq_abs, one_pow] using hsq
        _ = 1 := wilsonExpectation_const β 1
    have hμP_sq_nn : 0 ≤ μP ^ 2 := sq_nonneg μP
    nlinarith

/-- Uniform linkwise oscillation bound `∑ e ∈ sliceSpatialLinks L 0, linkOsc e (zeroSliceSpatialPlaquette x) ≤ 8`
across all `N ≥ 1`, all 4D periodic tori `L`, and all sites `x : Site4D L`. -/
theorem sum_linkOsc_zeroSliceSpatialPlaquette_le_eight
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x : Site4D L) :
    ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (zeroSliceSpatialPlaquette (N := N) x) ≤ 8 := by
  let p₀ : Plaquette4D L := zeroSlicePlaquette12 x
  have hP_cont : Continuous (zeroSliceSpatialPlaquette (N := N) x) :=
    continuous_zeroSliceSpatialPlaquette x
  have hzero_out : ∀ e : Link4D L, e ∉ boundaryFinset p₀ →
      linkOsc e (zeroSliceSpatialPlaquette (N := N) x) = 0 := by
    intro e he
    refine linkOsc_eq_zero_of_indep e hP_cont fun U V₁ V₂ => ?_
    unfold zeroSliceSpatialPlaquette
    change (plaquetteHolonomy (Function.update U e V₁) p₀).1.trace.re / (N : ℝ) =
      (plaquetteHolonomy (Function.update U e V₂) p₀).1.trace.re / (N : ℝ)
    rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset he,
      plaquetteHolonomy_update_of_not_mem_boundaryFinset he]
  have hle_two : ∀ e : Link4D L,
      linkOsc e (zeroSliceSpatialPlaquette (N := N) x) ≤ 2 := by
    intro e
    rw [linkOsc_le_iff e hP_cont (by norm_num)]
    intro U V₁ V₂
    have h1 := abs_zeroSliceSpatialPlaquette_le_one hN x (Function.update U e V₁)
    have h2 := abs_zeroSliceSpatialPlaquette_le_one hN x (Function.update U e V₂)
    calc
      |zeroSliceSpatialPlaquette x (Function.update U e V₁) -
          zeroSliceSpatialPlaquette x (Function.update U e V₂)|
          ≤ |zeroSliceSpatialPlaquette x (Function.update U e V₁)| +
              |zeroSliceSpatialPlaquette x (Function.update U e V₂)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hrestrict :
      ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (zeroSliceSpatialPlaquette (N := N) x) =
        ∑ e ∈ (sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀),
          linkOsc e (zeroSliceSpatialPlaquette (N := N) x) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun e => e ∈ boundaryFinset p₀) (sliceSpatialLinks L 0))]
    intro e he_sl he_not_filt
    have he_not_bd : e ∉ boundaryFinset p₀ := fun hbd =>
      he_not_filt (Finset.mem_filter.mpr ⟨he_sl, hbd⟩)
    exact hzero_out e he_not_bd
  rw [hrestrict]
  calc
    ∑ e ∈ (sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀),
        linkOsc e (zeroSliceSpatialPlaquette (N := N) x)
        ≤ ∑ _e ∈ (sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀), (2 : ℝ) :=
          Finset.sum_le_sum fun e _ => hle_two e
    _ = (((sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀)).card : ℝ) * 2 := by simp
    _ ≤ ((boundaryFinset p₀).card : ℝ) * 2 := by
        have hsub : (sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀) ⊆
            boundaryFinset p₀ := fun e he => (Finset.mem_filter.mp he).2
        have hcard : (((sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀)).card : ℝ) ≤
            ((boundaryFinset p₀).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith
    _ ≤ 4 * 2 := by
        have hcard4 : (boundaryFinset p₀).card ≤ 4 := by
          unfold boundaryFinset
          exact le_trans Finset.card_image_le (by simp)
        have hcard4r : ((boundaryFinset p₀).card : ℝ) ≤ 4 := by exact_mod_cast hcard4
        linarith
    _ = 8 := by norm_num

/-! ## Section 4: Volume-Independent 4D `SU(N)` Dobrushin Mass Gap and Infinite-Volume `ℤ⁴` Thermodynamic Limit -/

/-- Volume- and `N`-independent 4D `SU(N)` strong-coupling Dobrushin mass gap
`m_Dob(β) := -(1 / 2) * log (72 * β)` (`0 < β < 1 / 72`). -/
noncomputable def dobrushinMassGap (β : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (72 * β)

theorem dobrushinMassGap_pos {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) :
    0 < dobrushinMassGap β := by
  have hlog_neg : Real.log (72 * β) < 0 := Real.log_neg (by linarith) (by linarith)
  unfold dobrushinMassGap
  linarith

private theorem mul_exp_dobrushinMassGap {β : ℝ} (hβ_pos : 0 < β) :
    72 * β * Real.exp (dobrushinMassGap β) = Real.sqrt (72 * β) := by
  set u : ℝ := 72 * β
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsqrt_ne : Real.sqrt u ≠ 0 := ne_of_gt hsqrt_pos
  have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
  have hlog_sqrt : Real.log (Real.sqrt u) = (1 / 2 : ℝ) * Real.log u := by
    have h2 : Real.log ((Real.sqrt u) ^ 2) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt u) :=
      Real.log_pow (Real.sqrt u) 2
    rw [hsq] at h2
    push_cast at h2
    linarith
  have hd_eq : dobrushinMassGap β = -Real.log (Real.sqrt u) := by
    unfold dobrushinMassGap
    change -(1 / 2 : ℝ) * Real.log u = -Real.log (Real.sqrt u)
    linarith
  rw [hd_eq, Real.exp_neg, Real.exp_log hsqrt_pos]
  calc
    u * (Real.sqrt u)⁻¹ = (Real.sqrt u) ^ 2 * (Real.sqrt u)⁻¹ := by rw [hsq]
    _ = Real.sqrt u := by field_simp [hsqrt_ne]

/-- **Volume- & `N`-Uniform Exponential Decay of the 4D `SU(N)` Connected Spatial-Plaquette Correlator**:
For **every** `N ≥ 1`, **every** 4D periodic torus `L : Fin 4 → ℕ` (`[∀ μ, NeZero (L μ)]`),
**every** `0 < β < 1 / 72`, **every** site `x : Site4D L`, and **every** `1 ≤ τ < L 0`,
`|C_{P_{12}}(τ)| ≤ (64 * √(72β) / (1 - √(72β))) * exp(-dobrushinMassGap β * min(τ, L_0 - τ))`. -/
theorem zeroSliceSpatialPlaquette_volumeUniform_expDecay
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (x : Site4D L) {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_lt : τ < L 0) :
    |sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) τ| ≤
      (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
        Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) := by
  have hm_pos : 0 < dobrushinMassGap β := dobrushinMassGap_pos hβ_pos hβ_lt
  have hρ_eq : 72 * β * Real.exp (dobrushinMassGap β) = Real.sqrt (72 * β) :=
    mul_exp_dobrushinMassGap hβ_pos
  have hsqrt_pos : 0 < Real.sqrt (72 * β) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt1 : Real.sqrt (72 * β) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hρ_lt1 : 72 * β * Real.exp (dobrushinMassGap β) < 1 := by
    rw [hρ_eq]; exact hsqrt_lt1
  have hgen := abs_sliceConnectedCorrelator_le_volumeUniformDecay hN
    (le_of_lt hβ_pos) (le_of_lt hm_pos) hρ_lt1
    (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
    (continuous_zeroSliceSpatialPlaquette x) hτ_pos hτ_lt
  rw [hρ_eq] at hgen
  have hosc_le8 : ∑ e ∈ sliceSpatialLinks L 0,
      linkOsc e (zeroSliceSpatialPlaquette (N := N) x) ≤ 8 :=
    sum_linkOsc_zeroSliceSpatialPlaquette_le_eight hN x
  have hosc_nn : 0 ≤ ∑ e ∈ sliceSpatialLinks L 0,
      linkOsc e (zeroSliceSpatialPlaquette (N := N) x) :=
    Finset.sum_nonneg fun e _ => linkOsc_nonneg e (continuous_zeroSliceSpatialPlaquette x)
  have hsq_le64 : (∑ e ∈ sliceSpatialLinks L 0,
      linkOsc e (zeroSliceSpatialPlaquette (N := N) x)) ^ 2 ≤ 64 := by
    nlinarith
  have hratio_nn : 0 ≤ Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β)) :=
    div_nonneg (le_of_lt hsqrt_pos) (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) :=
    le_of_lt (Real.exp_pos _)
  calc
    |sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) τ|
        ≤ (Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
            (∑ e ∈ sliceSpatialLinks L 0,
              linkOsc e (zeroSliceSpatialPlaquette (N := N) x)) ^ 2 *
            Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) := hgen
    _ ≤ (Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) * 64 *
          Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le64 hratio_nn) hexp_nn
    _ = (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) := by ring

/-- Uniform linkwise oscillation bound `∑ e ∈ sliceSpatialLinks L 0, linkOsc e (zeroSliceCubicScalarPlaquette x) ≤ 8`
for the `S₃`-symmetric cubic spatial scalar plaquette across all `N ≥ 1`, 4D periodic tori `L`,
and sites `x : Site4D L`. -/
theorem sum_linkOsc_zeroSliceCubicScalarPlaquette_le_eight
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x : Site4D L) :
    ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (zeroSliceCubicScalarPlaquette (N := N) x) ≤ 8 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Pq : { q : Fin 3 × Fin 3 // q.1 < q.2 } → GaugeConfig N L → ℝ := fun q U =>
    (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re / (N : ℝ)
  have hPq_cont : ∀ q, Continuous (Pq q) := fun q =>
    (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)).div_const _
  have hPq_abs : ∀ q U, |Pq q U| ≤ 1 := fun q U => by
    dsimp only [Pq]
    rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
    exact abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp
        (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).2).1)
  have hPq_sum_le8 : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
      ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (Pq q) ≤ 8 := by
    intro q
    let p₀ : Plaquette4D L := zeroSliceSpatialPlanePlaquette x q
    have hzero_out : ∀ e : Link4D L, e ∉ boundaryFinset p₀ → linkOsc e (Pq q) = 0 := by
      intro e he
      refine linkOsc_eq_zero_of_indep e (hPq_cont q) fun U V₁ V₂ => ?_
      dsimp only [Pq]
      rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset he,
        plaquetteHolonomy_update_of_not_mem_boundaryFinset he]
    have hle_two : ∀ e : Link4D L, linkOsc e (Pq q) ≤ 2 := by
      intro e
      rw [linkOsc_le_iff e (hPq_cont q) (by norm_num)]
      intro U V₁ V₂
      calc
        |Pq q (Function.update U e V₁) - Pq q (Function.update U e V₂)|
            ≤ |Pq q (Function.update U e V₁)| + |Pq q (Function.update U e V₂)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hPq_abs q _) (hPq_abs q _)
        _ = 2 := by norm_num
    have hrestrict :
        ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (Pq q) =
          ∑ e ∈ (sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀),
            linkOsc e (Pq q) := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun e => e ∈ boundaryFinset p₀) (sliceSpatialLinks L 0))]
      intro e he_sl he_not_filt
      exact hzero_out e fun hbd => he_not_filt (Finset.mem_filter.mpr ⟨he_sl, hbd⟩)
    rw [hrestrict]
    calc
      ∑ e ∈ (sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀), linkOsc e (Pq q)
          ≤ ∑ _e ∈ (sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀), (2 : ℝ) :=
            Finset.sum_le_sum fun e _ => hle_two e
      _ = (((sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀)).card : ℝ) * 2 := by
            simp
      _ ≤ ((boundaryFinset p₀).card : ℝ) * 2 := by
            have hsub : (sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀) ⊆
                boundaryFinset p₀ := fun e he => (Finset.mem_filter.mp he).2
            have hcard :
                (((sliceSpatialLinks L 0).filter (fun e => e ∈ boundaryFinset p₀)).card : ℝ) ≤
                  ((boundaryFinset p₀).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            linarith
      _ ≤ 4 * 2 := by
            have hcard4 : (boundaryFinset p₀).card ≤ 4 := by
              unfold boundaryFinset
              exact le_trans Finset.card_image_le (by simp)
            have hcard4r : ((boundaryFinset p₀).card : ℝ) ≤ 4 := by exact_mod_cast hcard4
            linarith
      _ = 8 := by norm_num
  have hpoint : ∀ e : Link4D L,
      linkOsc e (zeroSliceCubicScalarPlaquette (N := N) x) ≤
        (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, linkOsc e (Pq q)) / 3 := by
    intro e
    have hrhs_nn : 0 ≤ (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, linkOsc e (Pq q)) / 3 :=
      div_nonneg (Finset.sum_nonneg fun q _ => linkOsc_nonneg e (hPq_cont q)) (by norm_num)
    rw [linkOsc_le_iff e (continuous_zeroSliceCubicScalarPlaquette x) hrhs_nn]
    intro U V₁ V₂
    have heq_avg : ∀ W : GaugeConfig N L,
        zeroSliceCubicScalarPlaquette x W =
          (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, Pq q W) / 3 := by
      intro W
      unfold zeroSliceCubicScalarPlaquette
      dsimp only [Pq]
      rw [← Finset.sum_div, div_div, mul_comm (N : ℝ) 3]
    rw [heq_avg, heq_avg, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun q _ => abs_sub_update_le_linkOsc e (hPq_cont q) U V₁ V₂)
  calc
    ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (zeroSliceCubicScalarPlaquette (N := N) x)
        ≤ ∑ e ∈ sliceSpatialLinks L 0,
            ((∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, linkOsc e (Pq q)) / 3) :=
          Finset.sum_le_sum fun e _ => hpoint e
    _ = (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (Pq q)) / 3 := by
          rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ _q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, (8 : ℝ)) / 3 := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => hPq_sum_le8 q)
            (by norm_num)
    _ = 8 := by
          have hcard : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
          simp [Finset.sum_const, Finset.card_univ, hcard]

/-- **Volume- & `N`-Uniform Exponential Decay & Cubic `S₃` Rotational Symmetry of
`zeroSliceCubicScalarPlaquette`**:
For every `N ≥ 2`, 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), `0 < β < 1 / 72`, site `x : Site4D L`,
and `1 ≤ τ < L 0`, the cubic-axis-symmetric zero-slice spatial scalar plaquette correlator is
invariant under all `3! = 6` spatial axis permutations `π : Equiv.Perm (Fin 3)`, has strictly
positive zero-time variance `0 < C_{P_{\mathrm{cubic}}}(0)`, and decays exponentially at rate
`dobrushinMassGap β` uniformly in `L` and `N`. -/
theorem zeroSliceCubicScalarPlaquette_volumeUniform_expDecay
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (x : Site4D L) {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_lt : τ < L 0) :
    0 < sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 ∧
      (∀ π : Equiv.Perm (Fin 3),
        sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) τ =
          sliceConnectedCorrelator N (spatialPermDim π L) β
            (zeroSliceCubicScalarPlaquette (spatialPermSiteEquiv π L x)) τ) ∧
      |sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) τ| ≤
        (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hm_pos : 0 < dobrushinMassGap β := dobrushinMassGap_pos hβ_pos hβ_lt
  have hρ_eq : 72 * β * Real.exp (dobrushinMassGap β) = Real.sqrt (72 * β) :=
    mul_exp_dobrushinMassGap hβ_pos
  have hsqrt_pos : 0 < Real.sqrt (72 * β) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt1 : Real.sqrt (72 * β) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hρ_lt1 : 72 * β * Real.exp (dobrushinMassGap β) < 1 := by rw [hρ_eq]; exact hsqrt_lt1
  have hgen := abs_sliceConnectedCorrelator_le_volumeUniformDecay hN1
    (le_of_lt hβ_pos) (le_of_lt hm_pos) hρ_lt1
    (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
    (continuous_zeroSliceCubicScalarPlaquette x) hτ_pos hτ_lt
  rw [hρ_eq] at hgen
  have hosc_le8 := sum_linkOsc_zeroSliceCubicScalarPlaquette_le_eight hN1 x
  have hosc_nn : 0 ≤ ∑ e ∈ sliceSpatialLinks L 0,
      linkOsc e (zeroSliceCubicScalarPlaquette (N := N) x) :=
    Finset.sum_nonneg fun e _ => linkOsc_nonneg e (continuous_zeroSliceCubicScalarPlaquette x)
  have hsq_le64 : (∑ e ∈ sliceSpatialLinks L 0,
      linkOsc e (zeroSliceCubicScalarPlaquette (N := N) x)) ^ 2 ≤ 64 := by nlinarith
  have hratio_nn : 0 ≤ Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β)) :=
    div_nonneg (le_of_lt hsqrt_pos) (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) :=
    le_of_lt (Real.exp_pos _)
  refine ⟨zeroSliceCubicScalarPlaquette_correlator_zero_pos hN hL β x,
    fun π => sliceConnectedCorrelator_zeroSliceCubicScalarPlaquette_spatialPerm π β x τ, ?_⟩
  calc
    |sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) τ|
        ≤ (Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
            (∑ e ∈ sliceSpatialLinks L 0,
              linkOsc e (zeroSliceCubicScalarPlaquette (N := N) x)) ^ 2 *
            Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) := hgen
    _ ≤ (Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) * 64 *
          Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le64 hratio_nn) hexp_nn
    _ = (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-dobrushinMassGap β * ((min τ (L 0 - τ) : ℕ) : ℝ)) := by ring

/-- **Infinite-Volume 4D `SU(N)` (`N ≥ 2`) Connected Spatial-Plaquette Correlator Limit, All-Order
OS Hankel Positivity, and Exponential Decay (`0 < β < 1 / 72`)**:
Along any sequence of 4D even-time periodic tori `Lseq k` (`∀ k μ, 2 ≤ Lseq k μ`,
`Lseq k 0 = 2 * Mseq k`, `Mseq k → ∞`, with arbitrary spatial growth `Lseq k 1, Lseq k 2, Lseq k 3`),
every pointwise limit `G(τ) = lim_{k → ∞} C_{P_{12}}^{(k)}(τ)` for `0 < β < 1 / 72` satisfies:
1. `0 < dobrushinMassGap β`;
2. Non-degenerate infinite-volume zero-time variance
   `0 < e^{-12β} * haarTraceVariance N ≤ G(0) ≤ 1`;
3. **Full all-order Osterwalder–Schrader Hankel reflection positivity** on both unit Euclidean steps
   (`IsHankelPositiveCorrelator G`) and even Euclidean steps
   (`IsHankelPositiveCorrelator (fun t => G (2 * t))`), together with even-time monotone descent and
   three-point log-convexity (`IsContinuumOSCorrelator (fun t => G (2 * t)) ∧ Antitone (fun t => G (2 * t))`);
4. Exponential clustering `|G(τ)| ≤ (64 √(72β) / (1 - √(72β))) * exp(-dobrushinMassGap β * τ)`
   for all `τ ≥ 1`, and `Tendsto G atTop (nhds 0)`. -/
theorem infiniteVolume_zeroSlicePlaquette_massGap_of_tendsto
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (hL : ∀ k μ, 2 ≤ Lseq k μ)
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (hM_top : Tendsto Mseq atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    {G : ℕ → ℝ}
    (hlim : ∀ τ : ℕ,
      Tendsto
        (fun k => sliceConnectedCorrelator N (Lseq k) β (zeroSliceSpatialPlaquette (xseq k)) τ)
        atTop (nhds (G τ))) :
    0 < dobrushinMassGap β ∧
    0 < Real.exp (-12 * β) * haarTraceVariance N ∧
    Real.exp (-12 * β) * haarTraceVariance N ≤ G 0 ∧
    G 0 ≤ 1 ∧
    IsHankelPositiveCorrelator G ∧
    IsHankelPositiveCorrelator (fun t => G (2 * t)) ∧
    IsContinuumOSCorrelator (fun t => G (2 * t)) ∧
    Antitone (fun t => G (2 * t)) ∧
    (∀ τ : ℕ, 1 ≤ τ →
      |G τ| ≤ (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
        Real.exp (-dobrushinMassGap β * (τ : ℝ))) ∧
    Tendsto G atTop (nhds 0) := by
  have hm_pos : 0 < dobrushinMassGap β := dobrushinMassGap_pos hβ_pos hβ_lt
  have hvar_pos : 0 < Real.exp (-12 * β) * haarTraceVariance N :=
    mul_pos (Real.exp_pos _) (haarTraceVariance_pos hN)
  have hG0_lb : Real.exp (-12 * β) * haarTraceVariance N ≤ G 0 :=
    ge_of_tendsto (hlim 0) (Filter.Eventually.of_forall fun k =>
      (zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform
        hN (hL k) (le_of_lt hβ_pos) (xseq k)).1)
  have hG0_ub : G 0 ≤ 1 :=
    le_of_tendsto (hlim 0) (Filter.Eventually.of_forall fun k =>
      (zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform
        hN (hL k) (le_of_lt hβ_pos) (xseq k)).2)
  have hhankel_unit : IsHankelPositiveCorrelator G :=
    continuum_sliceCorrelator_hankelPositive N Lseq Mseq heven
      (fun _ => β) (fun _ => 1) (fun _ => zero_le_one) (fun _ => 1)
      (fun K => by simpa only [mul_one] using hM_top.eventually_ge_atTop K)
      (fun k => zeroSliceSpatialPlaquette (xseq k))
      (fun k => isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette (xseq k))
      (fun k => continuous_zeroSliceSpatialPlaquette (xseq k))
      (fun n => by simpa only [one_mul, mul_one] using hlim n)
  obtain ⟨hhankel_even, hOS, hanti⟩ :=
    continuum_sliceCorrelator_pos_monotone_logConvex N Lseq Mseq heven
      (fun _ => β) (fun _ => 1) (fun _ => zero_le_one) (fun _ => 1)
      (fun n => by simpa only [mul_one] using hM_top.eventually_ge_atTop n)
      (fun k => zeroSliceSpatialPlaquette (xseq k))
      (fun k => isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette (xseq k))
      (fun k => continuous_zeroSliceSpatialPlaquette (xseq k))
      (fun n => by simpa only [one_mul, mul_one] using hlim (2 * n))
  have hdecay : ∀ τ : ℕ, 1 ≤ τ →
      |G τ| ≤ (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
        Real.exp (-dobrushinMassGap β * (τ : ℝ)) := by
    intro τ hτ_pos
    have habs_lim :
        Tendsto
          (fun k => |sliceConnectedCorrelator N (Lseq k) β (zeroSliceSpatialPlaquette (xseq k)) τ|)
          atTop (nhds |G τ|) :=
      (hlim τ).abs
    refine le_of_tendsto habs_lim ?_
    filter_upwards [hM_top.eventually_ge_atTop τ] with k hkM
    have hτ_lt : τ < Lseq k 0 := by
      have := heven k
      omega
    have hmin_eq : min τ (Lseq k 0 - τ) = τ :=
      Nat.min_eq_left (by have := heven k; omega)
    have hbd := zeroSliceSpatialPlaquette_volumeUniform_expDecay
      (by omega : 1 ≤ N) hβ_pos hβ_lt (xseq k) hτ_pos hτ_lt
    rwa [hmin_eq] at hbd
  have hG_zero : Tendsto G atTop (nhds 0) := by
    set C : ℝ := 64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))
    have hexp0 : Tendsto (fun τ : ℕ => Real.exp (-dobrushinMassGap β * (τ : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
    have hCexp0 : Tendsto (fun τ : ℕ => C * Real.exp (-dobrushinMassGap β * (τ : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hCexp0
    filter_upwards [eventually_ge_atTop 1] with τ hτ
    rw [Real.norm_eq_abs]
    exact hdecay τ hτ
  exact ⟨hm_pos, hvar_pos, hG0_lb, hG0_ub, hhankel_unit, hhankel_even, hOS, hanti, hdecay, hG_zero⟩

/-- Exhausting 4D even-extent hypercubic torus sequence `L_k = (2(k + 1), 2(k + 1), 2(k + 1), 2(k + 1))`. -/
def evenHypercubicTorus (k : ℕ) : Fin 4 → ℕ := fun _ => 2 * (k + 1)

instance instNeZeroEvenHypercubicTorus (k : ℕ) (μ : Fin 4) :
    NeZero (evenHypercubicTorus k μ) :=
  ⟨by dsimp [evenHypercubicTorus]; omega⟩

/-- **Subsequential Infinite-Volume 4D `SU(N)` (`N ≥ 2`) `ℤ⁴` Connected Spatial-Plaquette Correlator
Limit & Exponential Decay (`0 < β < 1 / 72`)**:
For every non-Abelian gauge rank `N ≥ 2` and inverse coupling `0 < β < 1 / 72`, along the
4D hypercubic exhausting sequence `L_k = (2(k + 1), 2(k + 1), 2(k + 1), 2(k + 1)) → ∞⁴`, there
exists a strictly increasing subsequence `φ : ℕ → ℕ` and an infinite-volume connected
spatial-plaquette two-point correlator `G : ℕ → ℝ` on `ℤ⁴` (upgraded to a unique subsequence-free
limit across arbitrary exhausting 4D tori in `UniqueInfiniteVolumeLimit`) satisfying:
1. Pointwise thermodynamic convergence
   `∀ τ : ℕ, Tendsto (fun k => C_{N, (2(φ(k)+1))⁴, β, P_{12}}(τ)) atTop (nhds (G τ))`;
2. Strictly positive infinite-volume zero-time variance
   `0 < e^{-12β} * haarTraceVariance N ≤ G(0) ≤ 1`;
3. **Full all-order Osterwalder–Schrader Hankel reflection positivity**
   `IsHankelPositiveCorrelator G` and `IsHankelPositiveCorrelator (fun t => G (2 * t))`, together
   with even-time monotone decay and three-point log-convexity;
4. Strictly positive volume- and `N`-independent decay rate `0 < dobrushinMassGap β` with
   `∀ τ ≥ 1, |G(τ)| ≤ (64 √(72β) / (1 - √(72β))) * exp(-dobrushinMassGap β * τ)`
   and `Tendsto G atTop (nhds 0)`. -/
theorem exists_infiniteVolume_zeroSlicePlaquette_massGap
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → ℝ),
      StrictMono φ ∧
      (∀ τ : ℕ,
        Tendsto
          (fun k =>
            sliceConnectedCorrelator N (evenHypercubicTorus (φ k)) β
              (zeroSliceSpatialPlaquette (fun _ => 0)) τ)
          atTop (nhds (G τ))) ∧
      0 < dobrushinMassGap β ∧
      0 < Real.exp (-12 * β) * haarTraceVariance N ∧
      Real.exp (-12 * β) * haarTraceVariance N ≤ G 0 ∧
      G 0 ≤ 1 ∧
      IsHankelPositiveCorrelator G ∧
      IsHankelPositiveCorrelator (fun t => G (2 * t)) ∧
      IsContinuumOSCorrelator (fun t => G (2 * t)) ∧
      Antitone (fun t => G (2 * t)) ∧
      (∀ τ : ℕ, 1 ≤ τ →
        |G τ| ≤ (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-dobrushinMassGap β * (τ : ℝ))) ∧
      Tendsto G atTop (nhds 0) := by
  let xseq : ℕ → (ℕ → ℝ) := fun k τ =>
    sliceConnectedCorrelator N (evenHypercubicTorus k) β
      (zeroSliceSpatialPlaquette (fun _ => 0)) τ
  let Kset : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ => Set.Icc (-1 : ℝ) 1
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hx_mem : ∀ k : ℕ, xseq k ∈ Kset := by
    intro k τ _
    have hle0 : |xseq k τ| ≤ xseq k 0 :=
      abs_sliceConnectedCorrelator_le_zero β
        (continuous_zeroSliceSpatialPlaquette (fun _ => 0)) τ
    have h0_le1 : xseq k 0 ≤ 1 :=
      (zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform
        hN (fun _ => by dsimp [evenHypercubicTorus]; omega)
        (le_of_lt hβ_pos) (fun _ => 0)).2
    have habs_le1 : |xseq k τ| ≤ 1 := le_trans hle0 h0_le1
    exact abs_le.mp habs_le1
  obtain ⟨G, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hx_mem
  have hlim_pt : ∀ τ : ℕ, Tendsto (fun k => xseq (φ k) τ) atTop (nhds (G τ)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hM_top : Tendsto (fun k : ℕ => φ k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => le_trans (hφ_mono.id_le k) (Nat.le_succ _)) tendsto_id
  have hprops := infiniteVolume_zeroSlicePlaquette_massGap_of_tendsto
    hN hβ_pos hβ_lt
    (fun k => evenHypercubicTorus (φ k))
    (fun k _ => by dsimp [evenHypercubicTorus]; omega)
    (fun k => φ k + 1)
    (fun _ => rfl)
    hM_top
    (fun _ _ => 0)
    hlim_pt
  exact ⟨φ, G, hφ_mono, hlim_pt, hprops⟩

/-! ## Section 5: All-Coupling 4D-Volume-Uniform Positive-Time Lower Bounds and Unconditional Continuum UV Horizon Discharge -/

/-- **All-Coupling (`β > 0`), 4D-Volume-Uniform Exponential Lower Bound for `zeroSliceSpatialPlaquette`**:
For every `N ≥ 2`, even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`, `∀ μ, 2 ≤ L μ`),
inverse coupling `0 < β`, site `x : Site4D L`, and Euclidean time `τ ≤ M`,
`C_{P_{12}}(0) * (haarTraceVariance N / (e^{24β} (2 + 768 N⁶ / β⁴))) ^ τ ≤ C_{P_{12}}(τ)`,
with base strictly positive and **completely independent of `L 0, L 1, L 2, L 3`**. -/
theorem zeroSliceSpatialPlaquette_correlator_ratio_ge_volumeUniform
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 < β) (x : Site4D L) {τ : ℕ} (hτ : τ ≤ M) :
    0 < (haarTraceVariance N /
          (Real.exp (24 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))) ^ τ ∧
      sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 *
        (haarTraceVariance N /
          (Real.exp (24 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))) ^ τ ≤
      sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) τ := by
  have hN1 : 1 ≤ N := by omega
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x)
  let r₀ : ℝ := haarTraceVariance N /
    (Real.exp (24 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))
  have hv_pos : 0 < haarTraceVariance N := haarTraceVariance_pos hN
  have hden_pos : 0 < Real.exp (24 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) := by positivity
  have hr₀_pos : 0 < r₀ := div_pos hv_pos hden_pos
  refine ⟨pow_pos hr₀_pos τ, ?_⟩
  have hC0_pos : 0 < C 0 :=
    zeroSliceSpatialPlaquette_correlator_pos hN heven hM2 hL hβ x 0
  have hC0_lb : Real.exp (-12 * β) * haarTraceVariance N ≤ C 0 :=
    (zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform hN hL (le_of_lt hβ) x).1
  have hsq : (C 0) ^ 2 ≤ Real.exp (12 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) * C 1 :=
    zeroSliceSpatialPlaquette_correlator_zero_sq_le_one hN1 heven hM2 hβ x
  have hK1_pos : 0 < Real.exp (12 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) := by positivity
  have hr₀_le_unit : r₀ ≤ C 1 / C 0 := by
    have h1 : C 0 / (Real.exp (12 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) ≤ C 1 / C 0 := by
      rw [div_le_div_iff₀ hK1_pos hC0_pos]
      linarith [sq (C 0)]
    have h2 : (Real.exp (-12 * β) * haarTraceVariance N) /
        (Real.exp (12 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) ≤
        C 0 / (Real.exp (12 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) :=
      div_le_div_of_nonneg_right hC0_lb (le_of_lt hK1_pos)
    have heq : (Real.exp (-12 * β) * haarTraceVariance N) /
        (Real.exp (12 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) = r₀ := by
      dsimp only [r₀]
      have hexp : Real.exp (24 * β) = Real.exp (12 * β) * Real.exp (12 * β) := by
        rw [← Real.exp_add]; congr 1; ring
      have hneg : Real.exp (-12 * β) = (Real.exp (12 * β))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp, hneg]
      have he12 : Real.exp (12 * β) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hpoly : 2 + 768 * (N : ℝ) ^ 6 / β ^ 4 ≠ 0 := by positivity
      field_simp [he12, hpoly]
    rw [heq] at h2
    exact le_trans h2 h1
  have hpow_le : r₀ ^ τ ≤ (C 1 / C 0) ^ τ :=
    pow_le_pow_left₀ (le_of_lt hr₀_pos) hr₀_le_unit τ
  have hpow_C : C 0 * (C 1 / C 0) ^ τ ≤ C τ :=
    sliceConnectedCorrelator_ge_pow_unit_ratio heven hM2 (le_of_lt hβ)
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
      (zeroSliceSpatialPlaquette_gaugeTransform x)
      (continuous_zeroSliceSpatialPlaquette x) hτ
  exact le_trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC0_pos)) hpow_C

/-- **All-Coupling (`β > 0`), 4D-Volume-Uniform Exponential Lower Bound for `zeroSliceCubicScalarPlaquette`**:
For every `N ≥ 2`, even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`, `∀ μ, 2 ≤ L μ`),
inverse coupling `0 < β`, site `x : Site4D L`, and Euclidean time `τ ≤ M`,
`C_{P_{\mathrm{cubic}}}(0) * (haarTraceVariance N / (9 e^{48β} (2 + 768 N⁶ / β⁴))) ^ τ ≤ C_{P_{\mathrm{cubic}}}(τ)`,
with base strictly positive and **completely independent of `L 0, L 1, L 2, L 3`**. -/
theorem zeroSliceCubicScalarPlaquette_correlator_ratio_ge_volumeUniform
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 < β) (x : Site4D L) {τ : ℕ} (hτ : τ ≤ M) :
    0 < (haarTraceVariance N /
          (9 * Real.exp (48 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))) ^ τ ∧
      sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 *
        (haarTraceVariance N /
          (9 * Real.exp (48 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))) ^ τ ≤
      sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) τ := by
  have hN1 : 1 ≤ N := by omega
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x)
  let r₀ : ℝ := haarTraceVariance N /
    (9 * Real.exp (48 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))
  have hv_pos : 0 < haarTraceVariance N := haarTraceVariance_pos hN
  have hden_pos : 0 < 9 * Real.exp (48 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) := by positivity
  have hr₀_pos : 0 < r₀ := div_pos hv_pos hden_pos
  refine ⟨pow_pos hr₀_pos τ, ?_⟩
  have hC0_pos : 0 < C 0 :=
    zeroSliceCubicScalarPlaquette_correlator_pos hN heven hM2 hL hβ x 0
  have hC0_lb : (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤ C 0 :=
    (zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform hN hL (le_of_lt hβ) x).1
  have hsq : (C 0) ^ 2 ≤ Real.exp (36 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) * C 1 :=
    zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one hN1 heven hM2 hβ x
  have hK1_pos : 0 < Real.exp (36 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) := by positivity
  have hr₀_le_unit : r₀ ≤ C 1 / C 0 := by
    have h1 : C 0 / (Real.exp (36 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) ≤ C 1 / C 0 := by
      rw [div_le_div_iff₀ hK1_pos hC0_pos]
      linarith [sq (C 0)]
    have h2 : ((1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) /
        (Real.exp (36 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) ≤
        C 0 / (Real.exp (36 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) :=
      div_le_div_of_nonneg_right hC0_lb (le_of_lt hK1_pos)
    have heq : ((1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) /
        (Real.exp (36 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) = r₀ := by
      dsimp only [r₀]
      have hexp : Real.exp (48 * β) = Real.exp (36 * β) * Real.exp (12 * β) := by
        rw [← Real.exp_add]; congr 1; ring
      have hneg : Real.exp (-12 * β) = (Real.exp (12 * β))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp, hneg]
      have he36 : Real.exp (36 * β) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have he12 : Real.exp (12 * β) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hpoly : 2 + 768 * (N : ℝ) ^ 6 / β ^ 4 ≠ 0 := by positivity
      field_simp [he36, he12, hpoly]
    rw [heq] at h2
    exact le_trans h2 h1
  have hpow_le : r₀ ^ τ ≤ (C 1 / C 0) ^ τ :=
    pow_le_pow_left₀ (le_of_lt hr₀_pos) hr₀_le_unit τ
  have hpow_C : C 0 * (C 1 / C 0) ^ τ ≤ C τ :=
    sliceConnectedCorrelator_ge_pow_unit_ratio heven hM2 (le_of_lt hβ)
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
      (zeroSliceCubicScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceCubicScalarPlaquette x) hτ
  exact le_trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC0_pos)) hpow_C

/-- **Unconditional 4D `SU(N)` (`N ≥ 2`) Vanishing of the Continuum UV Contact-Term Horizon (`huv_log`)**:
Across **every** 4D `SU(N)` (`N ≥ 2`) infinite-physical-volume continuum scaling sequence
(`β_k → +∞`, `L_k(μ) a_k → +∞` for all `μ`, `m_k a_k → δ > 0`), the geometric temporal-extent
schedule `(m_k² β_k) / M_k → 0` (e.g., choosing physical temporal extent `T_k = 2 M_k a_k` such
that `T_k / (δ² β_k / a_k) → +∞`) **unconditionally** forces
`((m_k : ℝ) * log (C_k(0) / C_k(m_k))) / (M_k : ℝ) → 0` with zero dynamical hypotheses. -/
theorem tendsto_cubicPlaquette_uvContactHorizon_zero
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0)) :
    Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0) := by
  have hN1 : 1 ≤ N := by omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        (ha0.eventually (gt_mem_nhds zero_lt_one))] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hL2_all : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ := by
    have h0 := (hL_top 0).eventually_ge_atTop 2
    have h1 := (hL_top 1).eventually_ge_atTop 2
    have h2 := (hL_top 2).eventually_ge_atTop 2
    have h3 := (hL_top 3).eventually_ge_atTop 2
    filter_upwards [h0, h1, h2, h3] with k hk0 hk1 hk2 hk3 μ
    fin_cases μ
    · exact hk0
    · exact hk1
    · exact hk2
    · exact hk3
  have hc_var : 0 < (1 / 9 : ℝ) * haarTraceVariance N :=
    mul_pos (by norm_num) (haarTraceVariance_pos hN)
  refine tendsto_uvContactHorizon_zero_of_correlator_zero_ge
    hN hΛ hδ hc_var Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh ?_ htemp_sched
  filter_upwards [hL2_all, hβ_top.eventually_gt_atTop 0] with k hkL2 hβk
  have hlb := (zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform
    hN hkL2 (le_of_lt hβk) (xseq k)).1
  linarith [show (1 / 9 : ℝ) * haarTraceVariance N * Real.exp (-12 * βseq k) =
    (1 / 9 : ℝ) * Real.exp (-12 * βseq k) * haarTraceVariance N by ring]

/-- **Two-Hypothesis (`huv_log`-Free) Macroscopic-Physical-Volume Continuum Mass-Gap Construction
from Centered Slab Covariance Contraction and Uniform Positive-Time Doubling**:
Discharges `huv_log` **unconditionally** under the purely geometric temporal-extent choice
`(m_k² β_k) / M_k → 0`, reducing construction of a non-trivial positive-time continuum
`zeroSliceCubicScalarPlaquette` correlator `H : ℕ → ℝ` with finite positive single-channel
effective mass `0 < (-log q₀) / d_blk ≤ m_gap ≤ (-log c₀) / δ` to **two** weak-coupling hypotheses:
1. Macroscopic physical-volume (`D_phys ≤ L'_i a(β_k)`) fixed-physical-thickness
   (`ℓ_k = ⌈d_blk / a(β_k)⌉`) centered two-region gauge-invariant slab covariance contraction
   `q₀ ∈ (0, 1)`; and
2. Uniform positive-time doubling `c₀ * C_k(m_k) ≤ C_k(2 m_k)` (`c₀ > 0`). -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling_uvDischarged
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hc_pos : 0 < c₀)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_slab : ∃ D_phys : ℝ, 0 < D_phys ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hdoubling : ∀ᶠ k in atTop,
      c₀ * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      c₀ ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < c₀ ^ n ∧
          c₀ ^ n ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ (-Real.log c₀) / δ ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) :=
  exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh
    (tendsto_cubicPlaquette_uvContactHorizon_zero
      hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh htemp_sched)
    hmacro_slab hdoubling

/-- **Two-Hypothesis (`huv_log`-Free) Macroscopic-Physical-Volume Continuum Mass-Gap Construction
from Interior-Slab Conditional-Variance Poincaré Floor and Uniform Positive-Time Doubling**: -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling_uvDischarged
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hc_pos : 0 < c₀)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_floor : ∃ D_phys : ℝ, 0 < D_phys ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasGaugeInvariantSlabConditionalVarianceFloor N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hdoubling : ∀ᶠ k in atTop,
      c₀ * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      c₀ ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < c₀ ^ n ∧
          c₀ ^ n ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ (-Real.log c₀) / δ ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) :=
  exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh
    (tendsto_cubicPlaquette_uvContactHorizon_zero
      hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh htemp_sched)
    hmacro_floor hdoubling

/-- **Positive-Time Single-Step OS Log-Convexity Telescoping Lower Bound**:
On any even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`) at `0 ≤ β`, for any continuous
globally `SU(N)` gauge-invariant zero-slice spatial observable `O`, Euclidean base time `m : ℕ`,
and positive step ratio `0 < r`, if `0 < C(m)` and `r * C(m) ≤ C(m + 1)`, then unit-step OS
log-convexity (`(C τ)² ≤ C(τ - 1) C(τ + 1)`) propagates the single-step ratio `r ≤ C(t + 1) / C(t)`
monotonically forward across all `t ∈ [m, M - 1]`, yielding
`r ^ j * C(m) ≤ C(m + j)` for every `j : ℕ` with `m + j ≤ M` (and in particular at `j = m`,
`r ^ m * C(m) ≤ C(2 * m)` whenever `2 * m ≤ M`).

Applying this at positive physical base time `m = m_k` (`m_k a_k → δ > 0`) completely bypasses the
`t = 0` UV contact divergence `C_k(0) / C_k(m_k) → +∞` (where the `t = 0` all-coupling unit-step
ratio `r_C(β_k) = O(e^{-48 β_k})` satisfies `r_C(β_k)^{m_k} → 0` and therefore cannot supply
uniform positive-time doubling). -/
theorem sliceConnectedCorrelator_ge_pow_posTime_unit_ratio {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hCm_pos : 0 < sliceConnectedCorrelator N L β O m)
    (hstep0 : r * sliceConnectedCorrelator N L β O m ≤
      sliceConnectedCorrelator N L β O (m + 1)) :
    ∀ j : ℕ, m + j ≤ M →
      0 < sliceConnectedCorrelator N L β O (m + j) ∧
        (m + j + 1 ≤ M →
          r * sliceConnectedCorrelator N L β O (m + j) ≤
            sliceConnectedCorrelator N L β O (m + j + 1)) ∧
        r ^ j * sliceConnectedCorrelator N L β O m ≤
          sliceConnectedCorrelator N L β O (m + j) := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  intro j
  induction j with
  | zero =>
      intro _
      simp only [Nat.add_zero, pow_zero, one_mul]
      exact ⟨hCm_pos, fun _ => hstep0, le_rfl⟩
  | succ j ih =>
      intro hmj1
      rcases ih (by omega) with ⟨hpos_j, hstep_imp, hpow_j⟩
      have hstep_j : r * C (m + j) ≤ C (m + j + 1) := hstep_imp (by omega)
      have hpos_j1 : 0 < C (m + j + 1) := lt_of_lt_of_le (mul_pos hr hpos_j) hstep_j
      have hmj_eq : m + (j + 1) = m + j + 1 := by omega
      rw [hmj_eq]
      refine ⟨hpos_j1, fun hmj2 => ?_, ?_⟩
      · have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
          (τ := m + j + 1) (by omega) (by omega)
        rw [show m + j + 1 - 1 = m + j by omega] at hlc
        have hmul : C (m + j) * (r * C (m + j + 1)) ≤ C (m + j) * C (m + j + 1 + 1) := by
          calc
            C (m + j) * (r * C (m + j + 1))
                = (r * C (m + j)) * C (m + j + 1) := by ring
            _ ≤ C (m + j + 1) * C (m + j + 1) :=
                mul_le_mul_of_nonneg_right hstep_j (le_of_lt hpos_j1)
            _ = (C (m + j + 1)) ^ 2 := (sq _).symm
            _ ≤ C (m + j) * C (m + j + 1 + 1) := hlc
        exact le_of_mul_le_mul_left hmul hpos_j
      · calc
          r ^ (j + 1) * C m = r * (r ^ j * C m) := by ring
          _ ≤ r * C (m + j) := mul_le_mul_of_nonneg_left hpow_j (le_of_lt hr)
          _ ≤ C (m + j + 1) := hstep_j

/-- **4D Macroscopic-Spacetime (`D_time ≤ M' a(β_k)`, `D_phys ≤ L'_i a(β_k)`) Continuum Mass-Gap
Sandwich from Centered Slab Covariance Contraction and Positive-Time Single-Step Effective-Mass
Ceiling (with Both `huv_log` and `hdoubling` Discharged)**:
Refines the continuum bridge simultaneously in two ways:
1. Requires centered two-region gauge-invariant slab covariance contraction `q₀ ∈ (0, 1)` at
   `ℓ_k = ⌈d_blk / a(β_k)⌉` **only** on 4D tori of macroscopic physical temporal and spatial
   extent (`D_time ≤ M' a(β_k)` and `D_phys ≤ L'_i a(β_k)` with `D_time, D_phys > 0`), decoupling
   short finite-temperature temporal periods `M' ≈ ℓ_k`; and
2. Replaces macroscopic doubling `c₀ C_k(m_k) ≤ C_k(2 m_k)` by a **single-lattice-step
   positive-time effective-mass ceiling** at `t = m_k` (`t_phys ≈ δ > 0`, away from the `t = 0`
   UV contact singularity): `exp(-K a(β_k)) * C_k(m_k) ≤ C_k(m_k + 1)` (`0 ≤ K`), yielding the
   `δ`-exact continuum sandwich `exp(-K n δ) ≤ H(n) ≤ exp(-((-log q₀) / d_blk) n δ)` and
   `0 < (-log q₀) / d_blk ≤ m_gap ≤ K`. -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_posTimeStepCeiling_uvDischarged
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ K : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hK_nn : 0 ≤ K)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_4d_slab : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hpos_step_ceiling : ∀ᶠ k in atTop,
      Real.exp (-K * twoLoopLatticeSpacing N Λ_L (βseq k)) *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k + 1)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      Real.exp (-K * δ) ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < Real.exp (-K * ((n : ℝ) * δ)) ∧
          Real.exp (-K * ((n : ℝ) * δ)) ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ K ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        (ha0.eventually (gt_mem_nhds zero_lt_one))] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hL2_all : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ := by
    have h0 := (hL_top 0).eventually_ge_atTop 2
    have h1 := (hL_top 1).eventually_ge_atTop 2
    have h2 := (hL_top 2).eventually_ge_atTop 2
    have h3 := (hL_top 3).eventually_ge_atTop 2
    filter_upwards [h0, h1, h2, h3] with k hk0 hk1 hk2 hk3 μ
    fin_cases μ
    · exact hk0
    · exact hk1
    · exact hk2
    · exact hk3
  have hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4] with k hk
    have he := heven k
    omega
  have h2m_le_M : ∀ᶠ k in atTop, 2 * mseq k ≤ Mseq k := by
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      (hphys_vol 0).eventually_ge_atTop (4 * (δ + 1)),
      hβ_top.eventually_gt_atTop 0] with k hkm hk0 hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_lt :
        ((2 * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((2 * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by push_cast; ring
      linarith
    exact le_of_lt (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hprod_lt (le_of_lt ha_pos)))
  have hdoub_exact : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ∧
      Real.exp (-K * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k) := by
    filter_upwards [hM2, hL2_all, hβ_top.eventually_gt_atTop 0, h2m_le_M, hpos_step_ceiling]
      with k hkM2 hkL2 hβk hk2m hk_step
    have hCm_pos := zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk
      (xseq k) (mseq k)
    have hpow := (sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
      (heven k) hkM2 (le_of_lt hβk)
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
      (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
      (continuous_zeroSliceCubicScalarPlaquette (xseq k))
      (Real.exp_pos (-K * twoLoopLatticeSpacing N Λ_L (βseq k)))
      hCm_pos hk_step (mseq k) (by omega)).2.2
    have hexp_pow :
        (Real.exp (-K * twoLoopLatticeSpacing N Λ_L (βseq k))) ^ (mseq k) =
          Real.exp (-K * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow, show mseq k + mseq k = 2 * mseq k by omega] at hpow
    exact ⟨hCm_pos, hpow⟩
  let c₀ : ℝ := Real.exp (-K * (δ + 1))
  have hc_pos : 0 < c₀ := Real.exp_pos (-K * (δ + 1))
  have hdoubling : ∀ᶠ k in atTop,
      c₀ * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k) := by
    filter_upwards [hdoub_exact,
      hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1))] with k ⟨hCm_pos, hdk⟩ hkm
    have hc_le : c₀ ≤ Real.exp (-K * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans (mul_le_mul_of_nonneg_right hc_le (le_of_lt hCm_pos)) hdk
  rcases exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_doubling
      hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh
      (tendsto_cubicPlaquette_uvContactHorizon_zero
        hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh htemp_sched)
      hmacro_4d_slab hdoubling with
    ⟨φ, H, hφ_mono, hlim_sub, hH0_eq, _, hst, hOS, hanti, hbounds_c0,
      ⟨m_gap, hm_phys_pos, hm_gap_lb, _, hm_gap_lim⟩⟩
  have hH1_ge : Real.exp (-K * δ) ≤ H 1 := by
    have hlow_lim :
        Tendsto
          (fun j =>
            Real.exp (-K * ((mseq (φ j) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ j)))))
          atTop
          (nhds (Real.exp (-K * δ))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp (hmesh.const_mul (-K))).comp
        hφ_mono.tendsto_atTop
    refine le_of_tendsto_of_tendsto hlow_lim (hlim_sub 1) ?_
    have hev : ∀ᶠ k in atTop,
        Real.exp (-K * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) ≤
          sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) ((1 + 1) * mseq k) /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) := by
      filter_upwards [hdoub_exact] with k ⟨hCm_pos, hdk⟩
      rw [show (1 + 1) * mseq k = 2 * mseq k by ring, le_div_iff₀ hCm_pos]
      exact hdk
    exact hφ_mono.tendsto_atTop.eventually hev
  have hH1_pos : 0 < H 1 := lt_of_lt_of_le (Real.exp_pos (-K * δ)) hH1_ge
  have hupper_H0 : ∀ n : ℕ,
      H n ≤ H 0 * Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) := by
    intro n; rw [hH0_eq, one_mul]; exact (hbounds_c0 n).2.2
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS hδ hupper_H0 hH1_pos with
    ⟨_, htwo, _, ⟨m_gap', _, hm_gap'_ub0, hm_gap'_lim⟩⟩
  have hmgap_eq : m_gap = m_gap' := tendsto_nhds_unique hm_gap_lim hm_gap'_lim
  have hmeff0_le_K : continuumEffectiveMass δ H 0 ≤ K := by
    unfold continuumEffectiveMass
    simp only [Nat.zero_add, hH0_eq, div_one]
    have hlog_le : -K * δ ≤ Real.log (H 1) := by
      have h := Real.log_le_log (Real.exp_pos (-K * δ)) hH1_ge
      rwa [Real.log_exp] at h
    rw [div_le_iff₀ hδ]
    linarith
  have hbounds_K : ∀ n : ℕ,
      0 < Real.exp (-K * ((n : ℝ) * δ)) ∧
        Real.exp (-K * ((n : ℝ) * δ)) ≤ H n ∧
        H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) := by
    intro n
    have hlow_eff : Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) ≤ H n := by
      have h := (htwo n).1
      rwa [hH0_eq, one_mul] at h
    have hK_le_eff :
        Real.exp (-K * ((n : ℝ) * δ)) ≤
          Real.exp (-continuumEffectiveMass δ H 0 * ((n : ℝ) * δ)) := by
      apply Real.exp_le_exp.mpr
      have hnδ_nn : 0 ≤ (n : ℝ) * δ := by positivity
      have hm := mul_le_mul_of_nonneg_right hmeff0_le_K hnδ_nn
      linarith
    exact ⟨Real.exp_pos _, le_trans hK_le_eff hlow_eff, (hbounds_c0 n).2.2⟩
  exact ⟨φ, H, hφ_mono, hlim_sub, hH0_eq, hH1_ge, hst, hOS, hanti, hbounds_K,
    ⟨m_gap, hm_phys_pos, hm_gap_lb, hmgap_eq ▸ le_trans hm_gap'_ub0 hmeff0_le_K, hm_gap_lim⟩⟩

/-- **4D Macroscopic-Spacetime (`D_time ≤ M' a(β_k)`, `D_phys ≤ L'_i a(β_k)`) Continuum Mass-Gap
Sandwich from Interior-Slab Conditional-Variance Poincaré Floor and Positive-Time Single-Step
Effective-Mass Ceiling**: -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlabConditionalVarianceFloor_and_posTimeStepCeiling_uvDischarged
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ K : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hK_nn : 0 ≤ K)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_4d_floor : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasGaugeInvariantSlabConditionalVarianceFloor N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hpos_step_ceiling : ∀ᶠ k in atTop,
      Real.exp (-K * twoLoopLatticeSpacing N Λ_L (βseq k)) *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k + 1)) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
      StrictMono φ ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H n))) ∧
      H 0 = 1 ∧
      Real.exp (-K * δ) ≤ H 1 ∧
      IsStieltjesHankelPositiveCorrelator H ∧
      IsContinuumOSCorrelator H ∧
      Antitone H ∧
      (∀ n : ℕ,
        0 < Real.exp (-K * ((n : ℝ) * δ)) ∧
          Real.exp (-K * ((n : ℝ) * δ)) ≤ H n ∧
          H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ K ∧
          Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  rcases (tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top) with ⟨hℓ2_ev, _⟩
  rcases hmacro_4d_floor with ⟨D_phys, D_time, hDp_pos, hDt_pos, hfl_ev⟩
  have hmacro_4d_slab : ∃ D_phys' D_time' : ℝ, 0 < D_phys' ∧ 0 < D_time' ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time' ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys' ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    refine ⟨D_phys, D_time, hDp_pos, hDt_pos, ?_⟩
    filter_upwards [hfl_ev, hℓ2_ev] with k hk_fl hk_ℓ2
    intro L' _ M' heven' hDt' hDp'
    have hblk := (hasBlockTransferContraction_iff_slabConditionalVarianceFloor
      heven' hk_ℓ2 (βseq k) q₀).mpr (hk_fl L' M' heven' hDt' hDp')
    exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      heven' hk_ℓ2 (βseq k) q₀).mp hblk
  exact
    exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_posTimeStepCeiling_uvDischarged
      hN hΛ hδ hd hq_pos hq_lt1 hK_nn Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh
      htemp_sched hmacro_4d_slab hpos_step_ceiling

/-- **Macroscopic Positive-Time Half-Interval `[m / 2, m]` Geometric-Mean-to-Single-Step &
Doubling Reduction**:
On any even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`) at `0 ≤ β`, for any continuous
globally `SU(N)` gauge-invariant zero-slice spatial observable `O`, Euclidean base time `m : ℕ`
with `2 ≤ m` and `2 * m ≤ M`, and `0 < c_half`, if `0 < C(m / 2)` and
`c_half * C(m / 2) ≤ C(m)`, then unit-step OS log-convexity across the positive-time interval
`[m / 2, m]` forces the single-step ratio `r = C(m + 1) / C(m)` to exceed the geometric mean of
the `m - m / 2` step ratios on `[m / 2, m]` (`c_half ≤ r ^ (m - m / 2)`), simultaneously yielding:
1. `c_half ≤ 1` (by OS monotonicity `C(m) ≤ C(m / 2)`);
2. The `O(1 / m)` single-lattice-step effective-mass ceiling at `t = m`:
   `exp(-((-log c_half) / (m - m / 2))) * C(m) ≤ C(m + 1)`; and
3. Macroscopic positive-time doubling on `[m, 2 * m]`:
   `c_half ^ 2 * C(m) ≤ C(2 * m)` (since `m ≤ 2 * (m - m / 2)` and `0 < r ≤ 1`). -/
theorem sliceConnectedCorrelator_posTime_step_and_doubling_of_halfInterval_ratio {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {m : ℕ} (hm2 : 2 ≤ m) (h2m_le_M : 2 * m ≤ M)
    {c_half : ℝ} (hc_pos : 0 < c_half)
    (hChalf_pos : 0 < sliceConnectedCorrelator N L β O (m / 2))
    (hhalf : c_half * sliceConnectedCorrelator N L β O (m / 2) ≤
      sliceConnectedCorrelator N L β O m) :
    c_half ≤ 1 ∧
      0 < sliceConnectedCorrelator N L β O m ∧
      Real.exp (-((-Real.log c_half) / ((m - m / 2 : ℕ) : ℝ))) *
          sliceConnectedCorrelator N L β O m ≤
        sliceConnectedCorrelator N L β O (m + 1) ∧
      c_half ^ 2 * sliceConnectedCorrelator N L β O m ≤
        sliceConnectedCorrelator N L β O (2 * m) := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hCm_pos : 0 < C m := lt_of_lt_of_le (mul_pos hc_pos hChalf_pos) hhalf
  have hCm_le_half : C m ≤ C (m / 2) :=
    sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
      (Nat.div_le_self m 2) (by omega)
  have hc_le1 : c_half ≤ 1 := by
    have h1 : c_half * C (m / 2) ≤ 1 * C (m / 2) := by linarith
    exact le_of_mul_le_mul_right h1 hChalf_pos
  have hCt_pos : ∀ t : ℕ, t ≤ m → 0 < C t := fun t ht =>
    lt_of_lt_of_le hCm_pos
      (sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont ht (by omega))
  have hCm1_pos : 0 < C (m + 1) := by
    have hlc : (C m) ^ 2 ≤ C (m - 1) * C (m + 1) :=
      sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
        (τ := m) (by omega) (by omega)
    have hnn : 0 ≤ C (m + 1) :=
      sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont (m + 1)
    by_contra hnot
    have hzero : C (m + 1) = 0 := le_antisymm (not_lt.mp hnot) hnn
    rw [hzero, mul_zero] at hlc
    linarith [sq_pos_of_pos hCm_pos]
  let r : ℝ := C (m + 1) / C m
  have hr_pos : 0 < r := div_pos hCm1_pos hCm_pos
  have hr_mul : r * C m = C (m + 1) := div_mul_cancel₀ (C (m + 1)) (ne_of_gt hCm_pos)
  have hr_le1 : r ≤ 1 :=
    (div_le_one hCm_pos).mpr
      (sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
        (by omega : m ≤ m + 1) (by omega))
  have hback : ∀ k : ℕ, k ≤ m → C (m - k + 1) ≤ r * C (m - k) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [Nat.sub_zero]
        exact le_of_eq hr_mul.symm
    | succ k ih =>
        intro hk1
        have hs1 : 1 ≤ m - k := by omega
        have hs_le : m - k ≤ m := by omega
        have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
          (τ := m - k) hs1 (by omega)
        have hprev_nn : 0 ≤ C (m - k - 1) := le_of_lt (hCt_pos (m - k - 1) (by omega))
        have hs_pos : 0 < C (m - k) := hCt_pos (m - k) hs_le
        have hmul : C (m - k) * C (m - k) ≤ (r * C (m - k - 1)) * C (m - k) := by
          calc
            C (m - k) * C (m - k) = (C (m - k)) ^ 2 := (sq _).symm
            _ ≤ C (m - k - 1) * C (m - k + 1) := hlc
            _ ≤ C (m - k - 1) * (r * C (m - k)) :=
                mul_le_mul_of_nonneg_left (ih (by omega)) hprev_nn
            _ = (r * C (m - k - 1)) * C (m - k) := by ring
        have hle := le_of_mul_le_mul_right hmul hs_pos
        rwa [show m - (k + 1) + 1 = m - k by omega,
          show m - (k + 1) = m - k - 1 by omega]
  set d : ℕ := m - m / 2
  have hd_pos : 1 ≤ d := by omega
  have htele : ∀ j : ℕ, j ≤ d → C (m / 2 + j) ≤ r ^ j * C (m / 2) := by
    intro j
    induction j with
    | zero =>
        intro _
        simp
    | succ j ih =>
        intro hj1
        have hk_le : d - j ≤ m := by omega
        have hidx : m - (d - j) = m / 2 + j := by omega
        have hstep : C (m / 2 + j + 1) ≤ r * C (m / 2 + j) := by
          have hb := hback (d - j) hk_le
          rwa [hidx] at hb
        calc
          C (m / 2 + (j + 1)) = C (m / 2 + j + 1) := by rw [Nat.add_assoc]
          _ ≤ r * C (m / 2 + j) := hstep
          _ ≤ r * (r ^ j * C (m / 2)) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (le_of_lt hr_pos)
          _ = r ^ (j + 1) * C (m / 2) := by rw [pow_succ']; ring
  have hCm_le_rd : C m ≤ r ^ d * C (m / 2) := by
    have h := htele d le_rfl
    rwa [show m / 2 + d = m by omega] at h
  have hc_le_rd : c_half ≤ r ^ d :=
    le_of_mul_le_mul_right (le_trans hhalf hCm_le_rd) hChalf_pos
  have hstep_m :
      Real.exp (-((-Real.log c_half) / (d : ℝ))) * C m ≤ C (m + 1) := by
    set α : ℝ := Real.exp (-((-Real.log c_half) / (d : ℝ)))
    have hdr_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα_pow : α ^ d = c_half := by
      dsimp only [α]
      rw [← Real.exp_nat_mul]
      have harg : (d : ℝ) * (-((-Real.log c_half) / (d : ℝ))) = Real.log c_half := by
        field_simp [hdr_ne]
      rw [harg, Real.exp_log hc_pos]
    have hα_le_r : α ≤ r :=
      le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (le_of_lt hr_pos) (hα_pow.symm ▸ hc_le_rd)
    calc
      α * C m ≤ r * C m := mul_le_mul_of_nonneg_right hα_le_r (le_of_lt hCm_pos)
      _ = C (m + 1) := hr_mul
  have hdoub : c_half ^ 2 * C m ≤ C (2 * m) := by
    have hm_le_2d : m ≤ 2 * d := by omega
    have hc2_le_r2d : c_half ^ 2 ≤ r ^ (2 * d) := by
      calc
        c_half ^ 2 ≤ (r ^ d) ^ 2 := pow_le_pow_left₀ (le_of_lt hc_pos) hc_le_rd 2
        _ = r ^ (2 * d) := by rw [← pow_mul, Nat.mul_comm]
    have hr2d_le_rm : r ^ (2 * d) ≤ r ^ m :=
      pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 hm_le_2d
    have hrm_le_C2m : r ^ m * C m ≤ C (2 * m) := by
      have h := (sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
        heven hM2 hβ hO hO_gauge hO_cont hr_pos hCm_pos (le_of_eq hr_mul) m (by omega)).2.2
      rwa [show m + m = 2 * m by omega] at h
    exact le_trans
      (mul_le_mul_of_nonneg_right (le_trans hc2_le_r2d hr2d_le_rm) (le_of_lt hCm_pos))
      hrm_le_C2m
  exact ⟨hc_le1, hCm_pos, hstep_m, hdoub⟩

/-- **4D Macroscopic-Spacetime Continuum Mass-Gap Sandwich from Centered Slab Covariance
Contraction and Macroscopic Positive-Time Half-Interval Lower Bound `[m_k / 2, m_k]`**:
Replaces both `hdoubling` (`[m_k, 2 m_k]`) and `hpos_step_ceiling` by a single macroscopic
positive-time half-interval bound `c_half * C_k(m_k / 2) ≤ C_k(m_k)` (`0 < c_half`, corresponding
to physical time `[δ / 2, δ]` away from `t = 0`), automatically deducing `c_half ≤ 1`,
`c_half ^ 2 ≤ H 1`, and the two-sided finite positive continuum mass-gap sandwich
`0 < (-log q₀) / d_blk ≤ m_gap ≤ (2 * (-log c_half)) / δ`. -/
theorem exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio_uvDischarged
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hc_pos : 0 < c_half)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_4d_slab : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k / 2) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k)) :
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (H : ℕ → ℝ),
        StrictMono φ ∧
        (∀ n : ℕ,
          Tendsto
            (fun j =>
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
            atTop (nhds (H n))) ∧
        H 0 = 1 ∧
        c_half ^ 2 ≤ H 1 ∧
        IsStieltjesHankelPositiveCorrelator H ∧
        IsContinuumOSCorrelator H ∧
        Antitone H ∧
        (∀ n : ℕ,
          0 < Real.exp (-((2 * (-Real.log c_half)) / δ) * ((n : ℝ) * δ)) ∧
            Real.exp (-((2 * (-Real.log c_half)) / δ) * ((n : ℝ) * δ)) ≤ H n ∧
            H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
            (-Real.log q₀) / d_blk ≤ m_gap ∧
            m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
            Tendsto (continuumEffectiveMass δ H) atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        (ha0.eventually (gt_mem_nhds zero_lt_one))] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hL2_all : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ := by
    have h0 := (hL_top 0).eventually_ge_atTop 2
    have h1 := (hL_top 1).eventually_ge_atTop 2
    have h2 := (hL_top 2).eventually_ge_atTop 2
    have h3 := (hL_top 3).eventually_ge_atTop 2
    filter_upwards [h0, h1, h2, h3] with k hk0 hk1 hk2 hk3 μ
    fin_cases μ
    · exact hk0
    · exact hk1
    · exact hk2
    · exact hk3
  have hM2 : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4] with k hk
    have he := heven k
    omega
  have hm2 : ∀ᶠ k in atTop, 2 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (by linarith : δ / 2 < δ)),
      ha0.eventually (gt_mem_nhds (div_pos (half_pos hδ) (by norm_num : (0 : ℝ) < 2)))]
      with k hkm hka
    by_contra hlt
    have hm_le1 : (mseq k : ℝ) ≤ 1 := by exact_mod_cast (show mseq k ≤ 1 by omega)
    have hprod : (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ (δ / 2) / 2 := by
      have ha_nn : 0 ≤ twoLoopLatticeSpacing N Λ_L (βseq k) :=
        le_of_lt (by
          by_contra hnp
          have hnp' : twoLoopLatticeSpacing N Λ_L (βseq k) ≤ 0 := not_lt.mp hnp
          have h1 : (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hnp'
          linarith [half_pos hδ])
      nlinarith
    linarith [half_pos hδ]
  have h2m_le_M : ∀ᶠ k in atTop, 2 * mseq k ≤ Mseq k := by
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      (hphys_vol 0).eventually_ge_atTop (4 * (δ + 1)),
      hβ_top.eventually_gt_atTop 0] with k hkm hk0 hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_lt :
        ((2 * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((2 * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by push_cast; ring
      linarith
    exact le_of_lt (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hprod_lt (le_of_lt ha_pos)))
  have hstep_ev : ∀ᶠ k in atTop,
      c_half ≤ 1 ∧
        0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ∧
        c_half ^ 2 * sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
          sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k) := by
    filter_upwards [hM2, hL2_all, hβ_top.eventually_gt_atTop 0, hm2, h2m_le_M, hhalf_ratio]
      with k hkM2 hkL2 hβk hkm2 hk2m hkhalf
    have hChalf_pos := zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk
      (xseq k) (mseq k / 2)
    rcases sliceConnectedCorrelator_posTime_step_and_doubling_of_halfInterval_ratio
        (heven k) hkM2 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k))
        hkm2 hk2m hc_pos hChalf_pos hkhalf with
      ⟨hc1, hCm_pos, _, hdoub⟩
    exact ⟨hc1, hCm_pos, hdoub⟩
  obtain ⟨k₀, hk₀⟩ := hstep_ev.exists
  have hc_le1 : c_half ≤ 1 := hk₀.1
  have hc2_pos : 0 < c_half ^ 2 := sq_pos_of_pos hc_pos
  have hdoubling : ∀ᶠ k in atTop,
      (c_half ^ 2) * sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k) ≤
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (2 * mseq k) :=
    hstep_ev.mono fun _ h => h.2.2
  rcases exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_doubling
      hN hΛ hδ hd hq_pos hq_lt1 hc2_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh
      (tendsto_cubicPlaquette_uvContactHorizon_zero
        hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh htemp_sched)
      hmacro_4d_slab hdoubling with
    ⟨φ, H, hφ_mono, hlim_sub, hH0_eq, hH1_ge, hst, hOS, hanti, hbounds_c2,
      ⟨m_gap, hm_phys_pos, hm_gap_lb, hm_gap_ub, hm_gap_lim⟩⟩
  have hlog_c2 : (-Real.log (c_half ^ 2)) / δ = (2 * (-Real.log c_half)) / δ := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlog_c2] at hm_gap_ub
  have hbounds' : ∀ n : ℕ,
      0 < Real.exp (-((2 * (-Real.log c_half)) / δ) * ((n : ℝ) * δ)) ∧
        Real.exp (-((2 * (-Real.log c_half)) / δ) * ((n : ℝ) * δ)) ≤ H n ∧
        H n ≤ Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ)) := by
    intro n
    have hb := hbounds_c2 n
    have hpow_eq :
        (c_half ^ 2) ^ n = Real.exp (-((2 * (-Real.log c_half)) / δ) * ((n : ℝ) * δ)) := by
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      calc
        (c_half ^ 2) ^ n = (Real.exp (Real.log (c_half ^ 2))) ^ n := by
          rw [Real.exp_log hc2_pos]
        _ = Real.exp ((n : ℝ) * Real.log (c_half ^ 2)) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-((2 * (-Real.log c_half)) / δ) * ((n : ℝ) * δ)) := by
          congr 1; rw [Real.log_pow]; push_cast; field_simp [hδ_ne]
    rwa [hpow_eq] at hb
  exact ⟨hc_le1, φ, H, hφ_mono, hlim_sub, hH0_eq, hH1_ge, hst, hOS, hanti, hbounds',
    ⟨m_gap, hm_phys_pos, hm_gap_lb, hm_gap_ub, hm_gap_lim⟩⟩

/-- **Volume-Uniform Disjoint-Support Covariance Decay on Arbitrary 4D Periodic `SU(N)` Tori**:
For every `N ≥ 1`, 4D periodic torus `L`, `0 ≤ β`, `0 ≤ γ` with `72 * β * Real.exp γ < 1`,
reference time `τ₀ : ZMod (L 0)`, temporal half-width `w : ℕ`, target link set
`B : Finset (Link4D L)` satisfying `∀ b ∈ B, circleDist (b.1 0) τ₀ ≤ w`, and continuous observables
`H, G : GaugeConfig N L → ℝ` such that `H` has zero oscillation on `B` and `G` depends only on `B`,
`|wilsonCovariance N L β H G|` decays exponentially with the `circleDist` from `supp(H)` to `τ₀`,
completely independent of `L 0, L 1, L 2, L 3` and `N`. -/
theorem abs_wilsonCovariance_le_volumeUniformDecay {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 72 * β * Real.exp γ < 1)
    (τ₀ : ZMod (L 0)) (w : ℕ) (B : Finset (Link4D L))
    (hB_dist : ∀ b ∈ B, circleDist (b.1 0) τ₀ ≤ w)
    {H G : GaugeConfig N L → ℝ} (hH_cont : Continuous H) (hG_cont : Continuous G)
    (hH_disj : ∀ b ∈ B, linkOsc b H = 0)
    (hG_indep : ∀ e : Link4D L, e ∉ B →
      ∀ (U : GaugeConfig N L) (V : SUN N), G (Function.update U e V) = G U) :
    |wilsonCovariance N L β H G| ≤
      ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) * Real.exp (γ * (w : ℝ)) *
        (∑ b ∈ B, linkOsc b G) *
        (∑ e ∈ (Finset.univ : Finset (Link4D L)).filter (fun e => e ∉ B),
          Real.exp (-γ * (circleDist (e.1 0) τ₀ : ℝ)) * linkOsc e H) := by
  set A : Finset (Link4D L) := (Finset.univ : Finset (Link4D L)).filter (fun e => e ∉ B)
  set ρ : ℝ := 72 * β * Real.exp γ
  have hρ_nn : 0 ≤ ρ := mul_nonneg (mul_nonneg (by norm_num) hβ) (le_of_lt (Real.exp_pos _))
  have hρ_le : ρ ≤ 1 := le_of_lt hρ
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hG_supp : ∀ e : Link4D L, e ∉ B → linkOsc e G = 0 := fun e he =>
    linkOsc_eq_zero_of_indep e hG_cont fun U V₁ V₂ => by
      rw [hG_indep e he U V₁, hG_indep e he U V₂]
  have hEB_H : weightedOscSum τ₀ γ B H = 0 := by
    unfold weightedOscSum
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [hH_disj b hb, mul_zero]
  let Fseq : ℕ → GaugeConfig N L → ℝ := fun K => (gibbsComplementSweep B β)^[K] H
  set μG : ℝ := wilsonExpectation N L β G
  have hiter : ∀ K : ℕ,
      Continuous (Fseq K) ∧
      wilsonExpectation N L β (Fseq K) = wilsonExpectation N L β H ∧
      wilsonExpectation N L β (fun U => Fseq K U * (G U - μG)) =
        wilsonExpectation N L β (fun U => H U * (G U - μG)) ∧
      weightedOscSum τ₀ γ A (Fseq K) ≤ ρ ^ K * weightedOscSum τ₀ γ A H ∧
      (1 - ρ) * weightedOscSum τ₀ γ B (Fseq K) +
          ρ * weightedOscSum τ₀ γ A (Fseq K) ≤
        ρ * weightedOscSum τ₀ γ A H := by
    intro K
    induction K with
    | zero =>
      dsimp only [Fseq, Function.iterate_zero, id_eq]
      rw [pow_zero, one_mul, hEB_H, mul_zero, zero_add]
      exact ⟨hH_cont, rfl, rfl, le_rfl, le_rfl⟩
    | succ K ih =>
      rcases ih with ⟨hcK, hmeanK, hcovK, hEAK, hlyapK⟩
      have hnext : Fseq (K + 1) = gibbsComplementSweep B β (Fseq K) :=
        Function.iterate_succ_apply' (gibbsComplementSweep B β) K H
      rw [hnext]
      have hc_next : Continuous (gibbsComplementSweep B β (Fseq K)) :=
        continuous_gibbsListSweep A.toList β hcK
      have hmean_next : wilsonExpectation N L β (gibbsComplementSweep B β (Fseq K)) =
          wilsonExpectation N L β H :=
        (wilsonExpectation_gibbsListSweep A.toList β hcK).trans hmeanK
      have hcov_next :
          wilsonExpectation N L β
              (fun U => gibbsComplementSweep B β (Fseq K) U * (G U - μG)) =
            wilsonExpectation N L β (fun U => H U * (G U - μG)) := by
        refine (wilsonExpectation_gibbsListSweep_mul A.toList β hcK
          (hG_cont.sub continuous_const) ?_).trans hcovK
        intro e he U V
        have he_not_B : e ∉ B := (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2
        exact congrArg (· - μG) (hG_indep e he_not_B U V)
      rcases gibbsComplementSweep_step_bounds hN τ₀ hβ hγ hρ_le B hcK with ⟨hstepA, hstepL⟩
      have hEA_next : weightedOscSum τ₀ γ A (gibbsComplementSweep B β (Fseq K)) ≤
          ρ ^ (K + 1) * weightedOscSum τ₀ γ A H := by
        calc
          weightedOscSum τ₀ γ A (gibbsComplementSweep B β (Fseq K))
              ≤ ρ * weightedOscSum τ₀ γ A (Fseq K) := hstepA
          _ ≤ ρ * (ρ ^ K * weightedOscSum τ₀ γ A H) :=
              mul_le_mul_of_nonneg_left hEAK hρ_nn
          _ = ρ ^ (K + 1) * weightedOscSum τ₀ γ A H := by rw [pow_succ']; ring
      exact ⟨hc_next, hmean_next, hcov_next, hEA_next, le_trans hstepL hlyapK⟩
  have hbd_K : ∀ K : ℕ,
      |wilsonCovariance N L β H G| ≤
        (∑ b ∈ B, linkOsc b G) *
          (Real.exp (γ * (w : ℝ)) * (ρ / (1 - ρ)) * weightedOscSum τ₀ γ A H +
            (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A H) * ρ ^ K) := by
    intro K
    rcases hiter K with ⟨hcK, hmeanK, hcovK, hEAK, hlyapK⟩
    set μH : ℝ := wilsonExpectation N L β H
    have hcorr_eq :
        wilsonCovariance N L β H G =
          wilsonExpectation N L β
            (fun U => (Fseq K U - wilsonExpectation N L β (Fseq K)) *
              (G U - wilsonExpectation N L β G)) := by
      unfold wilsonCovariance
      change wilsonExpectation N L β (fun U => (H U - μH) * (G U - μG)) =
        wilsonExpectation N L β (fun U => (Fseq K U - wilsonExpectation N L β (Fseq K)) * (G U - μG))
      rw [hmeanK]
      have hpt1 : (fun U => (H U - μH) * (G U - μG)) =
          fun U => H U * (G U - μG) + (-μH) * (G U - μG) := by funext U; ring
      have hpt2 : (fun U => (Fseq K U - μH) * (G U - μG)) =
          fun U => Fseq K U * (G U - μG) + (-μH) * (G U - μG) := by funext U; ring
      rw [hpt1, hpt2,
        wilsonExpectation_add β
          (f := fun U => H U * (G U - μG))
          (g := fun U => -μH * (G U - μG))
          (hH_cont.mul (hG_cont.sub continuous_const))
          (continuous_const.mul (hG_cont.sub continuous_const)),
        wilsonExpectation_add β
          (f := fun U => Fseq K U * (G U - μG))
          (g := fun U => -μH * (G U - μG))
          (hcK.mul (hG_cont.sub continuous_const))
          (continuous_const.mul (hG_cont.sub continuous_const)),
        hcovK]
    have hcov_bd := abs_wilsonCovariance_le_mul_sum_linkOsc β hcK hG_cont B hG_supp
    rw [← hcorr_eq] at hcov_bd
    have hsplit_univ :
        ∑ e : Link4D L, linkOsc e (Fseq K) =
          (∑ b ∈ B, linkOsc b (Fseq K)) + (∑ e ∈ A, linkOsc e (Fseq K)) := by
      have h := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Link4D L)))
        (p := fun e => e ∈ B) (f := fun e => linkOsc e (Fseq K))
      have hfiltB : (Finset.univ : Finset (Link4D L)).filter (fun e => e ∈ B) = B := by
        ext e; simp
      rw [hfiltB] at h
      exact h.symm
    have hB_le : ∑ b ∈ B, linkOsc b (Fseq K) ≤
        Real.exp (γ * (w : ℝ)) * (ρ / (1 - ρ)) * weightedOscSum τ₀ γ A H := by
      have hBw : ∑ b ∈ B, linkOsc b (Fseq K) ≤
          Real.exp (γ * (w : ℝ)) * weightedOscSum τ₀ γ B (Fseq K) := by
        rw [weightedOscSum, Finset.mul_sum]
        refine Finset.sum_le_sum fun b hb => ?_
        have hdist_r : (circleDist (b.1 0) τ₀ : ℝ) ≤ (w : ℝ) := by exact_mod_cast hB_dist b hb
        have hexp_ge : (1 : ℝ) ≤ Real.exp (γ * (w : ℝ)) * linkWeight τ₀ γ b := by
          unfold linkWeight
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        calc
          linkOsc b (Fseq K) = 1 * linkOsc b (Fseq K) := (one_mul _).symm
          _ ≤ (Real.exp (γ * (w : ℝ)) * linkWeight τ₀ γ b) * linkOsc b (Fseq K) :=
              mul_le_mul_of_nonneg_right hexp_ge (linkOsc_nonneg b hcK)
          _ = Real.exp (γ * (w : ℝ)) * (linkWeight τ₀ γ b * linkOsc b (Fseq K)) := mul_assoc _ _ _
      have hEAK_nn : 0 ≤ ρ * weightedOscSum τ₀ γ A (Fseq K) :=
        mul_nonneg hρ_nn (weightedOscSum_nonneg τ₀ γ A hcK)
      have h1 : (1 - ρ) * weightedOscSum τ₀ γ B (Fseq K) ≤ ρ * weightedOscSum τ₀ γ A H := by
        linarith
      have h2 : weightedOscSum τ₀ γ B (Fseq K) ≤ (ρ / (1 - ρ)) * weightedOscSum τ₀ γ A H := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mρ_pos, mul_comm]
        exact h1
      calc
        ∑ b ∈ B, linkOsc b (Fseq K)
            ≤ Real.exp (γ * (w : ℝ)) * weightedOscSum τ₀ γ B (Fseq K) := hBw
        _ ≤ Real.exp (γ * (w : ℝ)) * ((ρ / (1 - ρ)) * weightedOscSum τ₀ γ A H) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (γ * (w : ℝ)) * (ρ / (1 - ρ)) * weightedOscSum τ₀ γ A H := by ring
    have hA_le : ∑ e ∈ A, linkOsc e (Fseq K) ≤
        (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A H) * ρ ^ K := by
      calc
        ∑ e ∈ A, linkOsc e (Fseq K)
            ≤ ∑ e ∈ A, Real.exp (γ * (L 0 : ℝ)) *
                (linkWeight τ₀ γ e * linkOsc e (Fseq K)) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hdist_le : (circleDist (e.1 0) τ₀ : ℝ) ≤ (L 0 : ℝ) := by
                have hnat : circleDist (e.1 0) τ₀ ≤ L 0 :=
                  le_trans (Nat.min_le_left _ _) (le_of_lt (ZMod.val_lt _))
                exact_mod_cast hnat
              have hexp_ge : (1 : ℝ) ≤ Real.exp (γ * (L 0 : ℝ)) * linkWeight τ₀ γ e := by
                unfold linkWeight
                rw [← Real.exp_add]
                exact Real.one_le_exp (by nlinarith)
              calc
                linkOsc e (Fseq K) = 1 * linkOsc e (Fseq K) := (one_mul _).symm
                _ ≤ (Real.exp (γ * (L 0 : ℝ)) * linkWeight τ₀ γ e) * linkOsc e (Fseq K) :=
                    mul_le_mul_of_nonneg_right hexp_ge (linkOsc_nonneg e hcK)
                _ = Real.exp (γ * (L 0 : ℝ)) * (linkWeight τ₀ γ e * linkOsc e (Fseq K)) :=
                    mul_assoc _ _ _
        _ = Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A (Fseq K) := by
              rw [← Finset.mul_sum]; rfl
        _ ≤ Real.exp (γ * (L 0 : ℝ)) * (ρ ^ K * weightedOscSum τ₀ γ A H) :=
              mul_le_mul_of_nonneg_left hEAK (le_of_lt (Real.exp_pos _))
        _ = (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A H) * ρ ^ K := by ring
    have hB_nn : 0 ≤ ∑ b ∈ B, linkOsc b G :=
      Finset.sum_nonneg fun b _ => linkOsc_nonneg b hG_cont
    calc
      |wilsonCovariance N L β H G|
          ≤ (∑ b ∈ B, linkOsc b G) * (∑ e : Link4D L, linkOsc e (Fseq K)) := hcov_bd
      _ = (∑ b ∈ B, linkOsc b G) *
            ((∑ b ∈ B, linkOsc b (Fseq K)) + (∑ e ∈ A, linkOsc e (Fseq K))) := by
          rw [hsplit_univ]
      _ ≤ (∑ b ∈ B, linkOsc b G) *
            (Real.exp (γ * (w : ℝ)) * (ρ / (1 - ρ)) * weightedOscSum τ₀ γ A H +
              (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A H) * ρ ^ K) :=
          mul_le_mul_of_nonneg_left (add_le_add hB_le hA_le) hB_nn
  have hpow_zero : Tendsto (fun K : ℕ => ρ ^ K) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ
  have hrhs_lim :
      Tendsto
        (fun K : ℕ =>
          (∑ b ∈ B, linkOsc b G) *
            (Real.exp (γ * (w : ℝ)) * (ρ / (1 - ρ)) * weightedOscSum τ₀ γ A H +
              (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A H) * ρ ^ K))
        atTop
        (nhds
          ((∑ b ∈ B, linkOsc b G) *
            (Real.exp (γ * (w : ℝ)) * (ρ / (1 - ρ)) * weightedOscSum τ₀ γ A H +
              (Real.exp (γ * (L 0 : ℝ)) * weightedOscSum τ₀ γ A H) * 0))) :=
    ((hpow_zero.const_mul _).const_add _).const_mul _
  have hlim_le := ge_of_tendsto hrhs_lim (Filter.Eventually.of_forall hbd_K)
  unfold weightedOscSum linkWeight at hlim_le
  linarith [show
    (∑ b ∈ B, linkOsc b G) *
      (Real.exp (γ * (w : ℝ)) * (ρ / (1 - ρ)) *
        (∑ e ∈ A, Real.exp (-γ * (circleDist (e.1 0) τ₀ : ℝ)) * linkOsc e H) +
        (Real.exp (γ * (L 0 : ℝ)) *
          (∑ e ∈ A, Real.exp (-γ * (circleDist (e.1 0) τ₀ : ℝ)) * linkOsc e H)) * 0) =
    (ρ / (1 - ρ)) * Real.exp (γ * (w : ℝ)) *
      (∑ b ∈ B, linkOsc b G) *
      (∑ e ∈ A, Real.exp (-γ * (circleDist (e.1 0) τ₀ : ℝ)) * linkOsc e H) by ring]

end TruthMines.YangMills4DMassGap
