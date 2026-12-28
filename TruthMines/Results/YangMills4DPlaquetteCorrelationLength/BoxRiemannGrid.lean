module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.BoxHodgeCoordinates

/-!
# Equal-volume frequency cells for the open Wilson box
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

/-- The lower corner indexed by a scalar mode of an open rectangle. -/
noncomputable def boxGridLow {m : Fin 4 → ℕ} (k : BoxSite m) : Fin 4 → ℝ :=
  fun i => ((k i).val : ℝ) / (m i : ℝ)

/-- The upper corner of the same frequency cell. -/
noncomputable def boxGridHigh {m : Fin 4 → ℕ} (k : BoxSite m) : Fin 4 → ℝ :=
  fun i => (((k i).val : ℝ) + 1) / (m i : ℝ)

/-- Half-open product cell, so adjacent frequencies have disjoint cells. -/
noncomputable def boxGridCell {m : Fin 4 → ℕ} (k : BoxSite m) : Set (Fin 4 → ℝ) :=
  Set.univ.pi fun i => Set.Ioc (boxGridLow k i) (boxGridHigh k i)

theorem mem_boxGridCell {m : Fin 4 → ℕ} {k : BoxSite m} {x : Fin 4 → ℝ} :
    x ∈ boxGridCell k ↔ ∀ i, boxGridLow k i < x i ∧ x i ≤ boxGridHigh k i := by
  simp [boxGridCell]

theorem boxGridLow_mem {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) (k : BoxSite m) :
    boxGridLow k ∈ Set.Icc 0 1 := by
  constructor
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro i
    have hp : (0 : ℝ) < m i := by exact_mod_cast hm i
    exact (div_le_one hp).2 (by exact_mod_cast (k i).isLt.le)

theorem boxGridHigh_mem {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) (k : BoxSite m) :
    boxGridHigh k ∈ Set.Icc 0 1 := by
  constructor
  · intro i
    exact div_nonneg (by positivity) (Nat.cast_nonneg _)
  · intro i
    have hp : (0 : ℝ) < m i := by exact_mod_cast hm i
    change (((k i).val : ℝ) + 1) / (m i : ℝ) ≤ 1
    exact (div_le_one hp).2 (by exact_mod_cast (k i).isLt)

theorem boxGridCell_subset_cube {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) (k : BoxSite m) :
    boxGridCell k ⊆ Set.Icc 0 1 := by
  intro x hx
  exact ⟨fun i => (boxGridLow_mem hm k).1 i |>.trans (mem_boxGridCell.mp hx i).1.le,
    fun i => (mem_boxGridCell.mp hx i).2.trans ((boxGridHigh_mem hm k).2 i)⟩

theorem measurableSet_boxGridCell {m : Fin 4 → ℕ} (k : BoxSite m) : MeasurableSet (boxGridCell k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private theorem boxGridCoordinate_exists {m : ℕ} (hm : 0 < m) {x : ℝ}
    (h : x ∈ Set.Ioc 0 1) :
    ∃ k : Fin m, (k.val : ℝ) / (m : ℝ) < x ∧ x ≤ ((k.val : ℝ) + 1) / (m : ℝ) := by
  let y := x * (m : ℝ)
  let q := ⌈y⌉₊
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : 0 < y := mul_pos h.1 hmp
  have hqy : y ≤ (q : ℝ) := Nat.le_ceil _
  have hq₀ : 0 < q := Nat.ceil_pos.mpr hy
  have hqm : q ≤ m := Nat.ceil_le.mpr (by simpa [y] using mul_le_mul_of_nonneg_right h.2 hmp.le)
  have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq₀
  refine ⟨⟨q - 1, by omega⟩, ?_, ?_⟩
  · apply (div_lt_iff₀ hmp).2
    have hq_lt : (q : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.le
    have hc : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hq'
    linarith only [hq_lt, hc]
  · apply (le_div_iff₀ hmp).2
    have hc : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hq'
    simpa only [hc] using hqy

theorem boxGridCell_iUnion (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    (⋃ k : BoxSite m, boxGridCell k) = Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) := by
  classical
  ext x
  rw [Set.mem_iUnion, Set.mem_univ_pi]
  constructor
  · rintro ⟨k, hk⟩ i
    exact ⟨lt_of_le_of_lt ((boxGridLow_mem hm k).1 i) (mem_boxGridCell.mp hk i).1,
      (mem_boxGridCell.mp hk i).2.trans ((boxGridHigh_mem hm k).2 i)⟩
  · intro hx
    choose k hk using fun i => boxGridCoordinate_exists (hm i) (hx i)
    exact ⟨k, mem_boxGridCell.mpr hk⟩

theorem boxGridCell_pairwiseDisjoint (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    Pairwise (fun k l : BoxSite m => Disjoint (boxGridCell k) (boxGridCell l)) := by
  intro k l hkl
  refine Set.disjoint_left.mpr fun x hk hl => ?_
  apply hkl
  funext i
  have hc : (0 : ℝ) < m i := by exact_mod_cast hm i
  have hj := mem_boxGridCell.mp hk i
  have hv := mem_boxGridCell.mp hl i
  by_contra h
  rcases lt_or_gt_of_ne h with h' | h'
  · have hn : ((k i).val : ℝ) + 1 ≤ ((l i).val : ℝ) := by
      have hh : (k i).val < (l i).val := Fin.lt_def.mp h'
      exact_mod_cast hh
    exact (not_lt_of_ge (hj.2.trans (div_le_div_of_nonneg_right hn hc.le))) hv.1
  · have hn : ((l i).val : ℝ) + 1 ≤ ((k i).val : ℝ) := by
      have hh : (l i).val < (k i).val := Fin.lt_def.mp h'
      exact_mod_cast hh
    exact (not_lt_of_ge (hv.2.trans (div_le_div_of_nonneg_right hn hc.le))) hj.1

theorem boxSite_card (m : Fin 4 → ℕ) : Fintype.card (BoxSite m) = ∏ i, m i := by
  simp [BoxSite, Fintype.card_pi]

theorem boxGridCell_volume_real {m : Fin 4 → ℕ} (k : BoxSite m) :
    (volume : Measure (Fin 4 → ℝ)).real (boxGridCell k) = (Fintype.card (BoxSite m) : ℝ)⁻¹ := by
  rw [Measure.real, boxGridCell, volume_pi, Measure.pi_pi]
  have hw (i : Fin 4) : boxGridHigh k i - boxGridLow k i = (m i : ℝ)⁻¹ := by
    dsimp only [boxGridHigh, boxGridLow]
    ring
  simp only [Real.volume_Ioc, hw, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]
  rw [Finset.prod_inv_distrib, boxSite_card, Nat.cast_prod]

theorem restrict_boxUnitCube_Ioc :
    (volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc 0 1) =
      volume.restrict (Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1)) := by
  exact Measure.restrict_congr_set Measure.univ_pi_Ioc_ae_eq_Icc.symm

/-- Lower and upper corner quadratures bound the cube integral of any
continuous coordinatewise monotone function. -/
theorem boxGridCornerIntegralBounds (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (f : (Fin 4 → ℝ) → ℝ) (hf : Continuous f) (hmono : MonotoneOn f (Set.Icc 0 1)) :
    (∑ k : BoxSite m, f (boxGridLow k)) / (Fintype.card (BoxSite m) : ℝ) ≤
      (∫ x in Set.Icc (0 : Fin 4 → ℝ) 1, f x) ∧
    (∫ x in Set.Icc (0 : Fin 4 → ℝ) 1, f x) ≤
      (∑ k : BoxSite m, f (boxGridHigh k)) / (Fintype.card (BoxSite m) : ℝ) := by
  have hInt : IntegrableOn f (Set.Icc (0 : Fin 4 → ℝ) 1) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hCell (k : BoxSite m) : IntegrableOn f (boxGridCell k) :=
    hInt.mono_set (boxGridCell_subset_cube hm k)
  have hConst (k : BoxSite m) (c : ℝ) : IntegrableOn (fun _ => c) (boxGridCell k) :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set (boxGridCell_subset_cube hm k)
  have hCube :
      (∫ x in Set.Icc (0 : Fin 4 → ℝ) 1, f x) = ∑ k : BoxSite m, ∫ x in boxGridCell k, f x := by
    rw [restrict_boxUnitCube_Ioc, ← boxGridCell_iUnion m hm]
    exact integral_iUnion_fintype measurableSet_boxGridCell (boxGridCell_pairwiseDisjoint m hm) hCell
  have hLow (k : BoxSite m) :
      (Fintype.card (BoxSite m) : ℝ)⁻¹ * f (boxGridLow k) ≤ ∫ x in boxGridCell k, f x := by
    rw [← boxGridCell_volume_real k, ← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on (hConst k _) (hCell k) (measurableSet_boxGridCell k)
    intro x hx
    exact hmono (boxGridLow_mem hm k) (boxGridCell_subset_cube hm k hx)
      (fun i => (mem_boxGridCell.mp hx i).1.le)
  have hHigh (k : BoxSite m) :
      (∫ x in boxGridCell k, f x) ≤ (Fintype.card (BoxSite m) : ℝ)⁻¹ * f (boxGridHigh k) := by
    rw [← boxGridCell_volume_real k, ← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on (hCell k) (hConst k _) (measurableSet_boxGridCell k)
    intro x hx
    exact hmono (boxGridCell_subset_cube hm k hx) (boxGridHigh_mem hm k)
      (fun i => (mem_boxGridCell.mp hx i).2)
  rw [hCube]
  constructor
  · simpa only [← Finset.mul_sum, div_eq_inv_mul] using Finset.sum_le_sum (fun k _ => hLow k)
  · simpa only [← Finset.mul_sum, div_eq_inv_mul] using Finset.sum_le_sum (fun k _ => hHigh k)

end TruthMines.YangMills4DPlaquetteCorrelationLength
