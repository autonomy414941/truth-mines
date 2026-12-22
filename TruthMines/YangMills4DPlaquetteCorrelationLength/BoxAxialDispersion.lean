module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxNativeHodgeBlocks

/-!
# Exact positive dispersion determinant of the axial Wilson box
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open Matrix
open scoped Matrix BigOperators

theorem boxCellModeTotal_nonneg (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4)) (k : BoxSite (boxCellSide m s)) : 0 ≤ boxCellModeTotal m hm s k := by
  apply Finset.sum_nonneg
  intro i _
  rw [boxCoordinateModeValue_formula]
  positivity

/-- Only the scalar origin can have zero dispersion. -/
theorem boxCellModeTotal_pos_of_direction (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4)) (k : BoxSite (boxCellSide m s)) (a : Fin 4)
    (ha : 0 < (k a).val ∨ a ∈ s) : 0 < boxCellModeTotal m hm s k := by
  have hM : (0 : ℝ) < m a := by exact_mod_cast hm a
  let t : ℝ := ((k a).val : ℝ) + if a ∈ s then 1 else 0
  have ht : 0 < t ∧ t < (m a : ℝ) := by
    have hk := (k a).isLt
    by_cases hs : a ∈ s
    · simp only [boxCellSide, ite_eq_left hs] at hk
      have hc : (k a).val + 1 < m a := by omega
      have hc' : ((k a).val : ℝ) + 1 < (m a : ℝ) := by exact_mod_cast hc
      have h0 : 0 ≤ ((k a).val : ℝ) := by positivity
      simp only [t, ite_eq_left hs, hc', and_true]
      linarith
    · have h0 : 0 < ((k a).val : ℝ) := by exact_mod_cast ha.resolve_right hs
      simp only [boxCellSide, ite_eq_right hs] at hk
      have h1 : ((k a).val : ℝ) < (m a : ℝ) := by exact_mod_cast hk
      simpa only [t, ite_eq_right hs, add_zero] using And.intro h0 h1
  have harg : Real.pi * t / (2 * (m a : ℝ)) < Real.pi := by
    apply (div_lt_iff₀ (by positivity)).2
    have hmid : t < 2 * (m a : ℝ) := by linarith [ht.2]
    simpa only [mul_comm (2 * (m a : ℝ)) Real.pi] using
      mul_lt_mul_of_pos_left hmid Real.pi_pos
  have harg0 : 0 < Real.pi * t / (2 * (m a : ℝ)) :=
    div_pos (mul_pos Real.pi_pos ht.1) (mul_pos (by norm_num) hM)
  have hSin := Real.sin_pos_of_pos_of_lt_pi harg0 harg
  have hA : 0 < boxCoordinateModeValue m hm s a (k a) := by
    rw [boxCoordinateModeValue_formula]
    change 0 < 4 * Real.sin (Real.pi * t / (2 * (m a : ℝ))) ^ 2
    positivity
  apply hA.trans_le
  unfold boxCellModeTotal
  refine Finset.single_le_sum (f := fun i => boxCoordinateModeValue m hm s i (k i))
    (fun i _ => ?_) (Finset.mem_univ a)
  rw [boxCoordinateModeValue_formula]
  positivity

theorem boxCellModeTotal_pos_of_not_origin (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (k : BoxSite (boxCellSide m ∅)) (hk : k ≠ boxScalarZeroMode m hm) :
    0 < boxCellModeTotal m hm ∅ k := by
  have h : ∃ a, 0 < (k a).val := by
    by_contra! h
    apply hk
    funext a
    exact Fin.ext (Nat.eq_zero_of_le_zero (h a))
  obtain ⟨a, ha⟩ := h
  exact boxCellModeTotal_pos_of_direction m hm ∅ k a (Or.inl ha)

/-- An edge-type mode is a full scalar mode with one nonzero frequency,
via the shift from the sine index to the actual path frequency. -/
def boxEdgeFrequencyEquiv (m : Fin 4 → ℕ) (a : Fin 4) :
    BoxSite (boxCellSide m {a}) ≃ {k : BoxSite (boxCellSide m ∅) // 0 < (k a).val} where
  toFun k :=
    ⟨fun i => ⟨(k i).val + (if i = a then 1 else 0), by
      have hi := (k i).isLt
      by_cases h : i = a
      · subst i
        simp [boxCellSide] at hi ⊢
        omega
      · simpa [boxCellSide, h] using hi⟩, by simp⟩
  invFun k i := ⟨(k.1 i).val - (if i = a then 1 else 0), by
    have hi := (k.1 i).isLt
    by_cases h : i = a
    · subst i
      simp [boxCellSide] at hi ⊢
      have ha := k.2
      omega
    · simpa [boxCellSide, h] using hi⟩
  left_inv k := by
    funext i
    apply Fin.ext
    exact Nat.add_sub_cancel _ _
  right_inv k := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (k.1 i).val - (if i = a then 1 else 0) + (if i = a then 1 else 0) = (k.1 i).val
    by_cases h : i = a
    · subst i
      simpa using Nat.sub_add_cancel k.2
    · simp [h]

theorem boxEdgeFrequencyEquiv_modeTotal {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i)
    (a : Fin 4) (k : BoxSite (boxCellSide m {a})) :
    boxCellModeTotal m hm ∅ (boxEdgeFrequencyEquiv m a k).1 = boxCellModeTotal m hm {a} k := by
  unfold boxCellModeTotal
  apply Finset.sum_congr rfl
  intro i _
  rw [boxCoordinateModeValue_formula, boxCoordinateModeValue_formula]
  simp [boxEdgeFrequencyEquiv, apply_ite Nat.cast]

theorem boxNativeHodge_modes_pos (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    0 < ∏ a : Fin 4, ∏ k : BoxSite (boxCellSide m {a}), boxCellModeTotal m hm {a} k := by
  apply Finset.prod_pos
  intro a _
  apply Finset.prod_pos
  intro k _
  exact boxCellModeTotal_pos_of_direction m hm {a} k a (Or.inr (by simp))

theorem boxNonzeroScalarModes_prod_pos (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    0 < ∏ k ∈ Finset.univ.erase (boxScalarZeroMode m hm), boxCellModeTotal m hm ∅ k :=
  Finset.prod_pos fun k hk => boxCellModeTotal_pos_of_not_origin m hm k (Finset.mem_erase.mp hk).1

/-- Exact all-volume non-tree Maxwell determinant on the genuine open box.
The vertex count is the residual scalar constant-mode correction. -/
theorem det_boxNativeAxialMaxwell_modes (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    (boxNativeAxialMaxwellMatrix m).det =
      ((Fintype.card (BoxSite m) : ℝ) *
        ∏ a : Fin 4, ∏ k : BoxSite (boxCellSide m {a}), boxCellModeTotal m hm {a} k) /
      (∏ k ∈ Finset.univ.erase (boxScalarZeroMode m hm), boxCellModeTotal m hm ∅ k) ^ 2 := by
  apply (eq_div_iff (pow_ne_zero 2 (boxNonzeroScalarModes_prod_pos m hm).ne')).2
  rw [← det_boxNativeHodge_modes m hm, det_boxNativeHodge_eq_axial hm, ← boxScalarDispersionProduct m hm]
  ring

theorem det_boxNativeAxialMaxwell_pos (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    0 < (boxNativeAxialMaxwellMatrix m).det := by
  have hV : (0 : ℝ) < Fintype.card (BoxSite m) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨boxRoot m hm⟩ : 0 < Fintype.card (BoxSite m))
  rw [det_boxNativeAxialMaxwell_modes m hm]
  exact div_pos (mul_pos hV (boxNativeHodge_modes_pos m hm))
    (pow_pos (boxNonzeroScalarModes_prod_pos m hm) _)

/-- Logarithmic mode formula for direct use in the box pressure estimate. -/
theorem boxNativeAxialMaxwell_logdet_modes (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    Real.log (boxNativeAxialMaxwellMatrix m).det =
      Real.log (Fintype.card (BoxSite m) : ℝ) +
        (∑ a : Fin 4, ∑ k : BoxSite (boxCellSide m {a}), Real.log (boxCellModeTotal m hm {a} k)) -
          2 * ∑ k ∈ Finset.univ.erase (boxScalarZeroMode m hm), Real.log (boxCellModeTotal m hm ∅ k) := by
  have hV : (0 : ℝ) < Fintype.card (BoxSite m) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨boxRoot m hm⟩ : 0 < Fintype.card (BoxSite m))
  have hP := boxNativeHodge_modes_pos m hm
  have hS := boxNonzeroScalarModes_prod_pos m hm
  rw [det_boxNativeAxialMaxwell_modes m hm, Real.log_div (mul_ne_zero hV.ne' hP.ne') (pow_ne_zero _ hS.ne'),
    Real.log_mul hV.ne' hP.ne', Real.log_pow, Nat.cast_ofNat]
  congr 2
  · rw [Real.log_prod (fun a _ => (Finset.prod_pos fun k _ =>
      boxCellModeTotal_pos_of_direction m hm {a} k a (Or.inr (by simp))).ne')]
    exact Finset.sum_congr rfl fun a _ => Real.log_prod fun k _ =>
      (boxCellModeTotal_pos_of_direction m hm {a} k a (Or.inr (by simp))).ne'
  · exact Real.log_prod fun k hk =>
      (boxCellModeTotal_pos_of_not_origin m hm k (Finset.mem_erase.mp hk).1).ne'

/-- The edge-type log sum is an ordinary scalar-grid sum with one
coordinate frequency required to be nonzero. -/
theorem boxEdgeModeLogSum_eq_filter (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) (a : Fin 4) :
    (∑ k : BoxSite (boxCellSide m {a}), Real.log (boxCellModeTotal m hm {a} k)) =
      ∑ k ∈ Finset.univ.filter (fun k : BoxSite (boxCellSide m ∅) => 0 < (k a).val),
        Real.log (boxCellModeTotal m hm ∅ k) := by
  let f (k : BoxSite (boxCellSide m ∅)) := Real.log (boxCellModeTotal m hm ∅ k)
  let e := boxEdgeFrequencyEquiv m a
  calc
    _ = ∑ k, f (e k).1 := by simp only [e, f, boxEdgeFrequencyEquiv_modeTotal]
    _ = ∑ k : {k : BoxSite (boxCellSide m ∅) // 0 < (k a).val}, f k.1 :=
      Equiv.sum_comp e (f ∘ Subtype.val)
    _ = _ := by
      have h := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun k : BoxSite (boxCellSide m ∅) => 0 < (k a).val) f
      simpa only [Finset.subtype_univ] using h

/-- The axial log determinant is twice the full four-dimensional dispersion
sum, minus its four boundary-frequency sums, plus the scalar normalization. -/
theorem boxNativeAxialMaxwell_logdet_scalar_faces (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    Real.log (boxNativeAxialMaxwellMatrix m).det =
      Real.log (Fintype.card (BoxSite m) : ℝ) +
        2 * (∑ k : BoxSite (boxCellSide m ∅), Real.log (boxCellModeTotal m hm ∅ k)) -
        ∑ a : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : BoxSite (boxCellSide m ∅) => (k a).val = 0),
          Real.log (boxCellModeTotal m hm ∅ k) := by
  classical
  let f (k : BoxSite (boxCellSide m ∅)) := Real.log (boxCellModeTotal m hm ∅ k)
  have hf₀ : f (boxScalarZeroMode m hm) = 0 := by simp [f, boxCellModeTotal_zero]
  have hErase : (∑ k ∈ Finset.univ.erase (boxScalarZeroMode m hm), f k) = ∑ k, f k := by
    simpa only [hf₀, zero_add] using
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ (boxScalarZeroMode m hm))
  have hFace (a : Fin 4) :
      (∑ k ∈ Finset.univ.filter (fun k => 0 < (k a).val), f k) =
        (∑ k, f k) - ∑ k ∈ Finset.univ.filter (fun k => (k a).val = 0), f k := by
    apply eq_sub_of_add_eq
    have hp (k : BoxSite (boxCellSide m ∅)) : (k a).val = 0 ↔ ¬0 < (k a).val := by omega
    simp_rw [hp]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 < (k a).val) f
  rw [boxNativeAxialMaxwell_logdet_modes m hm]
  simp_rw [boxEdgeModeLogSum_eq_filter m hm]
  change Real.log _ + (∑ a, ∑ k ∈ Finset.univ.filter (fun k => 0 < (k a).val), f k) -
    2 * (∑ k ∈ Finset.univ.erase (boxScalarZeroMode m hm), f k) = _
  simp_rw [hFace]
  rw [hErase, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength
