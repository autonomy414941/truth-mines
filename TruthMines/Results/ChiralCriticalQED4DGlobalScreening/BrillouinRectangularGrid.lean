/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinCovarianceBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Rectangular Brillouin Riemann sums with independent axis lengths

The half-open Brillouin box is partitioned into actual equal-volume
rectangular cells. A centered integer-frequency representative is
chosen in each cell. Its distance from the cell point is bounded by
the side mesh, without any condition on relative axis lengths.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Filter Set MeasureTheory Topology
open scoped ENNReal

abbrev BrillouinGrid (L : Fin 4 → ℕ) := (μ : Fin 4) → Fin (L μ)

/-- A half-open fundamental Brillouin box, equal a.e. to the closed
box in the frozen statement. -/
def brillouinHalfOpen : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ico (-Real.pi) Real.pi)

theorem brillouinHalfOpen_ae_eq : brillouinHalfOpen =ᵐ[volume] brillouinZone4D := by
  unfold brillouinHalfOpen brillouinZone4D
  exact Measure.pi_Ico_ae_eq_pi_Icc (μ := fun _ : Fin 4 => (volume : Measure ℝ))

def brillouinMesh (L : Fin 4 → ℕ) (μ : Fin 4) : ℝ :=
  2 * Real.pi / (L μ : ℝ)

theorem brillouinMesh_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (μ : Fin 4) :
    0 < brillouinMesh L μ := by
  unfold brillouinMesh
  exact div_pos (by positivity) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem brillouinMesh_mul_length (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (μ : Fin 4) :
    brillouinMesh L μ * (L μ : ℝ) = 2 * Real.pi := by
  unfold brillouinMesh
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))

/-- Nonnegative index of the containing cell in the shifted box. -/
def brillouinCellIndex (L : Fin 4 → ℕ) (q : Fin 4 → ℝ) (μ : Fin 4) : ℕ :=
  ⌊(q μ + Real.pi) / brillouinMesh L μ⌋₊

/-- Integer index shift which centers the Brillouin grid at zero. -/
def brillouinCenterIndex (L : Fin 4 → ℕ) (μ : Fin 4) : ℕ :=
  ⌊Real.pi / brillouinMesh L μ⌋₊

def brillouinGridInteger (L : Fin 4 → ℕ) (p : BrillouinGrid L) : Fin 4 → ℤ :=
  fun μ => ((p μ).val : ℤ) - (brillouinCenterIndex L μ : ℤ)

def brillouinGridPoint (L : Fin 4 → ℕ) (p : BrillouinGrid L) : Fin 4 → ℝ :=
  fun μ => brillouinMesh L μ * (brillouinGridInteger L p μ : ℝ)

def brillouinGridSample (L : Fin 4 → ℕ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => brillouinMesh L μ * ((brillouinCellIndex L q μ : ℝ) -
    (brillouinCenterIndex L μ : ℝ))

def brillouinCell (L : Fin 4 → ℕ) (p : BrillouinGrid L) : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ (fun μ => Set.Ico
    (-Real.pi + brillouinMesh L μ * ((p μ).val : ℝ))
    (-Real.pi + brillouinMesh L μ * ((p μ).val + 1 : ℝ)))

theorem measurableSet_brillouinCell (L : Fin 4 → ℕ) (p : BrillouinGrid L) :
    MeasurableSet (brillouinCell L p) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem brillouinCell_subset_halfOpen (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) : brillouinCell L p ⊆ brillouinHalfOpen := by
  intro q hq μ _
  have h := hq μ (mem_univ μ)
  have hw := brillouinMesh_pos L μ
  have hN := brillouinMesh_mul_length L μ
  have hi : ((p μ).val : ℝ) + 1 ≤ (L μ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (p μ).isLt)
  exact ⟨by nlinarith [h.1],by nlinarith [h.2, mul_le_mul_of_nonneg_left hi hw.le]⟩

theorem brillouinCellIndex_of_mem (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) {q : Fin 4 → ℝ} (hq : q ∈ brillouinCell L p) (μ : Fin 4) :
    brillouinCellIndex L q μ = (p μ).val := by
  have h := hq μ (mem_univ μ)
  have hw := brillouinMesh_pos L μ
  unfold brillouinCellIndex
  have hq' : 0 ≤ q μ + Real.pi := by nlinarith [h.1]
  refine (Nat.floor_eq_iff (div_nonneg hq' hw.le)).mpr ⟨?_,?_⟩
  · apply (le_div_iff₀ hw).mpr
    nlinarith [h.1]
  · apply (div_lt_iff₀ hw).mpr
    nlinarith [h.2]

theorem brillouinGridSample_of_mem (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) {q : Fin 4 → ℝ} (hq : q ∈ brillouinCell L p) :
    brillouinGridSample L q = brillouinGridPoint L p := by
  funext μ
  unfold brillouinGridSample brillouinGridPoint brillouinGridInteger
  rw [brillouinCellIndex_of_mem L p hq μ]
  push_cast
  rfl

theorem brillouinCell_pairwiseDisjoint (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Pairwise (fun p r => Disjoint (brillouinCell L p) (brillouinCell L r)) := by
  intro p r hpr
  apply Set.disjoint_left.mpr
  intro q hp hr
  apply hpr
  funext μ
  apply Fin.ext
  exact (brillouinCellIndex_of_mem L p hp μ).symm.trans
    (brillouinCellIndex_of_mem L r hr μ)

theorem brillouinCell_cover (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    (⋃ p : BrillouinGrid L, brillouinCell L p) = brillouinHalfOpen := by
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hq
    exact brillouinCell_subset_halfOpen L p hp
  · intro hq
    have hnonneg (μ : Fin 4) : 0 ≤ q μ + Real.pi := by
      linarith [(hq μ (mem_univ μ)).1]
    have hsmall (μ : Fin 4) : brillouinCellIndex L q μ < L μ := by
      apply (Nat.floor_lt (div_nonneg (hnonneg μ) (brillouinMesh_pos L μ).le)).mpr
      rw [div_lt_iff₀ (brillouinMesh_pos L μ),mul_comm,brillouinMesh_mul_length]
      linarith [(hq μ (mem_univ μ)).2]
    let p : BrillouinGrid L := fun μ => ⟨brillouinCellIndex L q μ,hsmall μ⟩
    refine Set.mem_iUnion.mpr ⟨p,?_⟩
    intro μ _
    have hw := brillouinMesh_pos L μ
    have hfl := Nat.floor_le (div_nonneg (hnonneg μ) hw.le)
    have hfu := Nat.lt_floor_add_one ((q μ + Real.pi) / brillouinMesh L μ)
    have hfl' := (le_div_iff₀ hw).mp hfl
    have hfu' := (div_lt_iff₀ hw).mp hfu
    change -Real.pi + brillouinMesh L μ * (brillouinCellIndex L q μ:ℝ) ≤ q μ ∧
      q μ < -Real.pi + brillouinMesh L μ * ((brillouinCellIndex L q μ:ℝ)+1)
    unfold brillouinCellIndex
    constructor <;> nlinarith [hfl',hfu']

theorem brillouinCell_volume_real (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) :
    (volume (brillouinCell L p)).toReal = ∏ μ, brillouinMesh L μ := by
  unfold brillouinCell
  rw [Real.volume_pi_Ico_toReal]
  · apply prod_congr rfl
    intro μ _
    ring
  · intro μ
    nlinarith [brillouinMesh_pos L μ]

theorem measurable_brillouinGridSample (L : Fin 4 → ℕ) :
    Measurable (brillouinGridSample L) := by
  apply Measurable.of_eval
  intro μ
  unfold brillouinGridSample brillouinCellIndex
  apply measurable_const.mul
  apply Measurable.sub _ measurable_const
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (Nat.measurable_floor.comp ((measurable_pi_apply μ).add measurable_const |>.div_const _))

/-- The actual sample approaches every Brillouin point as all mesh
lengths go to infinity, with no relative-rate hypothesis. -/
theorem brillouinGridSample_error (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {q : Fin 4 → ℝ} (hq : q ∈ brillouinHalfOpen) (μ : Fin 4) :
    |brillouinGridSample L q μ - q μ| ≤ brillouinMesh L μ := by
  have hw := brillouinMesh_pos L μ
  have hq' : 0 ≤ q μ + Real.pi := by linarith [(hq μ (mem_univ μ)).1]
  have hk₁ := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hq' hw.le))
  have hk₂ := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one ((q μ+Real.pi)/brillouinMesh L μ))
  have hc₁ := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg Real.pi_pos.le hw.le))
  have hc₂ := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (Real.pi/brillouinMesh L μ))
  unfold brillouinGridSample brillouinCellIndex brillouinCenterIndex
  apply abs_le.mpr
  constructor <;> nlinarith [hk₁,hk₂,hc₁,hc₂]

theorem brillouinGridSample_tendsto (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)]
    (hL : ∀ μ, Tendsto (fun n => L n μ) atTop atTop)
    {q : Fin 4 → ℝ} (hq : q ∈ brillouinHalfOpen) :
    Tendsto (fun n => brillouinGridSample (L n) q) atTop (𝓝 q) := by
  apply tendsto_pi_nhds.mpr
  intro μ
  have hw : Tendsto (fun n => brillouinMesh (L n) μ) atTop (𝓝 0) := by
    unfold brillouinMesh
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hL μ))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hw ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  refine (brillouinGridSample_error (L n) hq μ).trans_lt ?_
  simpa [Real.dist_eq,abs_of_nonneg (brillouinMesh_pos (L n) μ).le] using hN n hn

theorem measurableSet_brillouinHalfOpen : MeasurableSet brillouinHalfOpen :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem brillouinHalfOpen_volume_lt_top : volume brillouinHalfOpen < ∞ := by
  unfold brillouinHalfOpen
  rw [Real.volume_pi_Ico]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

theorem brillouinCell_volume_lt_top (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) : volume (brillouinCell L p) < ∞ :=
  lt_of_le_of_lt (measure_mono (brillouinCell_subset_halfOpen L p)) brillouinHalfOpen_volume_lt_top

/-- Integration of the rectangular step approximation gives exactly
the normalized finite grid sum; no quadrature approximation is
assumed at this stage. -/
theorem integral_brillouinGridSample (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (K : (Fin 4 → ℝ) → ℝ) (hK : Measurable K) (C : ℝ) (hbound : ∀ q, ‖K q‖ ≤ C) :
    ∫ q in brillouinHalfOpen, K (brillouinGridSample L q) =
      (∏ μ, brillouinMesh L μ) * ∑ p : BrillouinGrid L, K (brillouinGridPoint L p) := by
  rw [← brillouinCell_cover L, integral_iUnion_fintype (measurableSet_brillouinCell L)
    (brillouinCell_pairwiseDisjoint L)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [setIntegral_congr_fun (measurableSet_brillouinCell L p)
      (g := fun _ => K (brillouinGridPoint L p)) (fun q hq => by rw [brillouinGridSample_of_mem L p hq]),
      setIntegral_const,smul_eq_mul,measureReal_def,brillouinCell_volume_real]
  · intro p
    have : IsFiniteMeasure (volume.restrict (brillouinCell L p)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact brillouinCell_volume_lt_top L p⟩
    exact Integrable.of_bound (hK.comp (measurable_brillouinGridSample L)).aestronglyMeasurable
      C (Eventually.of_forall fun q => hbound _)

theorem brillouinMesh_prod (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    (∏ μ, brillouinMesh L μ) = (2 * Real.pi)^4 / (Fintype.card (BrillouinGrid L):ℝ) := by
  unfold brillouinMesh BrillouinGrid
  rw [Finset.prod_div_distrib, Finset.prod_const, Fintype.card_pi]
  simp

/-- Rectangular Riemann sums of a bounded measurable kernel continuous
almost everywhere on the actual Brillouin box converge for any
independently diverging sequence of axis lengths. -/
theorem brillouinGridAverage_tendsto (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)]
    (hL : ∀ μ, Tendsto (fun n => L n μ) atTop atTop)
    (K : (Fin 4 → ℝ) → ℝ) (hK : Measurable K) (C : ℝ) (hbound : ∀ q, ‖K q‖ ≤ C)
    (hcontinuous : ∀ᵐ q ∂volume.restrict brillouinHalfOpen, ContinuousAt K q) :
    Tendsto (fun n => (Fintype.card (BrillouinGrid (L n)):ℝ)⁻¹ *
      ∑ p : BrillouinGrid (L n), K (brillouinGridPoint (L n) p)) atTop
      (𝓝 (((2*Real.pi)^4)⁻¹ * ∫ q in brillouinZone4D, K q)) := by
  have : IsFiniteMeasure (volume.restrict brillouinHalfOpen) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact brillouinHalfOpen_volume_lt_top⟩
  have ht : Tendsto (fun n => ∫ q in brillouinHalfOpen, K (brillouinGridSample (L n) q))
      atTop (𝓝 (∫ q in brillouinHalfOpen, K q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro n
      exact (hK.comp (measurable_brillouinGridSample (L n))).aestronglyMeasurable
    · exact integrable_const C
    · intro n
      exact Eventually.of_forall fun q => hbound _
    · filter_upwards [hcontinuous,ae_restrict_mem measurableSet_brillouinHalfOpen] with q hc hq
      exact hc.tendsto.comp (brillouinGridSample_tendsto L hL hq)
  have ht' : Tendsto (fun n => ((2*Real.pi)^4)⁻¹ *
      (∫ q in brillouinHalfOpen,K (brillouinGridSample (L n) q))) atTop
      (𝓝 (((2*Real.pi)^4)⁻¹ * ∫ q in brillouinHalfOpen,K q)) := tendsto_const_nhds.mul ht
  have he (n : ℕ) : ((2*Real.pi)^4)⁻¹ * (∫ q in brillouinHalfOpen, K (brillouinGridSample (L n) q)) =
      (Fintype.card (BrillouinGrid (L n)):ℝ)⁻¹ *
        ∑ p : BrillouinGrid (L n),K (brillouinGridPoint (L n) p) := by
    rw [integral_brillouinGridSample (L n) K hK C hbound,brillouinMesh_prod]
    have hp : (2*Real.pi)^4 ≠ 0 := by positivity
    simp [div_eq_mul_inv,← mul_assoc,hp]
  rw [show (∫ q in brillouinHalfOpen,K q) = ∫ q in brillouinZone4D,K q from
    setIntegral_congr_set brillouinHalfOpen_ae_eq] at ht'
  exact Tendsto.congr' (Eventually.of_forall he) ht'

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
