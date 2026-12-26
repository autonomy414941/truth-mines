module
public import TruthMines.Results.WilsonAdjointEdge.Ramp
public import TruthMines.Results.WilsonAdjointEdge.Directions
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Unit grid cells and tensor product interpolation weights. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

abbrev Grid := Fin 4 → ℤ

def point (z : Grid) : X := WithLp.toLp 2 (fun i => (z i : ℝ))
def step (i : Fin 4) : Grid := Pi.single i 1

def base (x : X) : Grid := fun i => ⌊x i⌋
def cell (z : Grid) := {x | base x = z}

def corners (z : Grid) : Finset Grid :=
  Fintype.piFinset fun i => {z i, z i+1}

theorem mem_corners {z y : Grid} :
    y ∈ corners z ↔ ∀ i, y i = z i ∨ y i = z i + 1 := by
  simp [corners, Fintype.mem_piFinset]

theorem base_bounds (x : X) (i : Fin 4) :
    0 ≤ x i - base x i ∧ x i - base x i < 1 := by
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

theorem cell_eq (z : Grid) : cell z = (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹'
    Set.pi univ (fun i => Ico (z i : ℝ) (z i + 1)) := by
  ext x
  simp [cell, base, funext_iff, Int.floor_eq_iff, Set.mem_pi]

theorem cell_meas (z : Grid) : MeasurableSet (cell z) := by
  rw [cell_eq]
  exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)).preimage
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurable

theorem cell_vol (z : Grid) : volume (cell z) = 1 := by
  rw [cell_eq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
    ).measure_preimage (MeasurableSet.pi Set.countable_univ (fun _ _ =>
      measurableSet_Ico)).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

def tensor (k : Fin 4 → ℝ → ℝ) (z : Grid) (x : X) :=
  ∏ i, k i (x i - z i)

variable {k : Fin 4 → ℝ → ℝ}

theorem tensor_norm (hk : ∀ i, ∫ t, k i t = 1) (z : Grid) : ∫ x, tensor k z x = 1 := by
  let f := fun i (t : ℝ) => k i (t - z i)
  have h : (∫ x, tensor k z x) = ∫ x : Fin 4 → ℝ, ∏ i, f i (x i) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
      ).integral_comp' (fun x => ∏ i, f i (x i))
  rw [h, integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) f]
  refine Finset.prod_eq_one fun i _ => ?_
  simpa only [f, sub_eq_add_neg] using
    (integral_add_right_eq_self (μ := volume) (k i) (-(z i : ℝ))).trans (hk i)

theorem tensor_nn (hn : ∀ i t, 0 ≤ k i t) (z : Grid) (x : X) : 0 ≤ tensor k z x :=
  Finset.prod_nonneg fun i _ => hn i _

theorem tensor_bounds (hout : ∀ i t, t ≤ -1 ∨ 1 ≤ t → k i t = 0)
    {z : Grid} {x : X} (h : tensor k z x ≠ 0) (i : Fin 4) : |x i - z i| < 1 := by
  by_contra! bad
  apply h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact hout _ _ ((le_abs.mp bad).symm.imp_left fun ht => by linarith)

theorem dist_point {z : Grid} {x : X} (h : ∀ i, |x i - z i| ≤ 1) :
    dist x (point z) ≤ 2 := by
  rw [dist_eq_norm]
  have hh : ‖x - point z‖ ^2 ≤ 2^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by norm_num)
    intro i _
    change ‖x i - (z i : ℝ)‖^2 ≤ 1
    rw [Real.norm_eq_abs]
    nlinarith [h i, abs_nonneg (x i - (z i : ℝ))]
  nlinarith

theorem tensor_compact (hout : ∀ i t, t ≤ -1 ∨ 1 ≤ t → k i t = 0)
    (z : Grid) : HasCompactSupport (tensor k z) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (point z) 2)
  intro x hx
  exact mem_closedBall.mpr (dist_point fun i => (tensor_bounds hout hx i).le)

theorem tensor_local (hout : ∀ i t, t ≤ -1 ∨ 1 ≤ t → k i t = 0)
    {z : Grid} {x : X} (h : tensor k z x ≠ 0) : z ∈ corners (base x) := by
  apply mem_corners.mpr
  intro i
  have hb := base_bounds x i
  have hh := abs_lt.mp (tensor_bounds hout h i)
  have h1 : base x i - 1 < z i := by
    exact_mod_cast (show (base x i : ℝ) - 1 < z i by linarith)
  have h2 : z i < base x i + 2 := by
    exact_mod_cast (show (z i : ℝ) < base x i + 2 by linarith)
  omega

theorem tensor_partition (x : X) :
    (∑ z ∈ corners (base x), tensor k z x) =
      ∏ i, (k i (x i - base x i) + k i (x i - base x i - 1)) := by
  unfold corners tensor
  rw [← Finset.prod_univ_sum (fun i => ({base x i, base x i + 1} : Finset ℤ))
    (fun i j => k i (x i - j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_pair (show base x i ≠ base x i + 1 by omega)]
  simp [sub_add_eq_sub_sub]

theorem tensor_sum_le (hn : ∀ i t, 0 ≤ k i t)
    (hout : ∀ i t, t ≤ -1 ∨ 1 ≤ t → k i t = 0)
    (s : Finset Grid) (x : X) :
    (∑ z ∈ s, tensor k z x) ≤ ∏ i, (k i (x i - base x i) + k i (x i - base x i - 1)) := by
  rw [← tensor_partition]
  let t := corners (base x)
  have hs : ∑ z ∈ s ∩ t, tensor k z x = ∑ z ∈ s, tensor k z x := by
    apply Finset.sum_subset Finset.inter_subset_left
    exact fun z hz hzt => by_contra fun h => hzt (Finset.mem_inter.mpr
      ⟨hz, tensor_local hout h⟩)
  rw [← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun z _ _ => tensor_nn hn z x

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
