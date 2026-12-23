/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.IntegralGroupVolume
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.MatrixFiber
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.ShellCoefficient

/-! Exact additive matrix volume of the genuine hyperspecial group, by trailing rows. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Rows" => Fin n → Fin (n + 1) → Fv
local notation "Row" => Fin (n + 1) → Fv

private def hyperspecialMatrixSet (m : ℕ) : Set (Matrix (Fin m) (Fin m) Fv) :=
  (fun g : FinitePlaceGL m v => g.val) '' (finitePlaceIntegralSubgroup m v : Set (FinitePlaceGL m v))

private theorem isOpen_hyperspecial_matrices (n : ℕ) : IsOpen (hyperspecialMatrixSet v n) :=
  (matrixVal_isOpenEmbedding v n).isOpenMap _ (finitePlaceIntegralSubgroup_isOpen n v)

private def hyperspecialIndicator (n : ℕ) : Matrix (Fin n) (Fin n) Fv → ℝ≥0∞ :=
  (hyperspecialMatrixSet v n).indicator (fun _ => 1)

private theorem hyperspecialIndicator_measurable (n : ℕ) :
    Measurable (hyperspecialIndicator v n) :=
  measurable_const.indicator (isOpen_hyperspecial_matrices v n).measurableSet

private theorem hyperspecialIndicator_mul_right (A : Matrix (Fin n) (Fin n) Fv)
    (k : finitePlaceIntegralSubgroup n v) :
    hyperspecialIndicator v n (A * k.val.val) = hyperspecialIndicator v n A := by
  have he : A * k.val.val ∈ hyperspecialMatrixSet v n ↔ A ∈ hyperspecialMatrixSet v n := by
    constructor
    · rintro ⟨g, hg, he⟩
      refine ⟨g * k⁻¹.val, (finitePlaceIntegralSubgroup n v).mul_mem hg k⁻¹.property, ?_⟩
      change g.val * k⁻¹.val.val = A
      change g.val = A * k.val.val at he
      rw [he, mul_assoc]
      change A * (k.val * k⁻¹.val).val = A
      rw [Subgroup.coe_inv, mul_inv_cancel, Units.val_one, mul_one]
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g * k.val, (finitePlaceIntegralSubgroup n v).mul_mem hg k.property, rfl⟩
  unfold hyperspecialIndicator
  by_cases ha : A ∈ hyperspecialMatrixSet v n
  · rw [Set.indicator_of_mem (he.2 ha), Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem (fun h => ha (he.1 h)), Set.indicator_of_notMem ha]

private theorem hyperspecialIndicator_appendLastRow_zero (U : Rows) :
    hyperspecialIndicator v (n + 1) (appendLastRow v 0 U) = 0 := by
  unfold hyperspecialIndicator
  apply indicator_of_notMem
  rintro ⟨g, hg, H⟩
  apply g.det_ne_zero
  change g.val = appendLastRow v 0 U at H
  rw [H]
  exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) (by simp)

private theorem trailingBlock_mem_hyperspecial_matrices
    (A : Matrix (Fin n) (Fin n) Fv) (b : Fin n → Fv) (a : Fvˣ)
    (hA : A ∈ matrixUnitCube v n) (hb : b ∈ rowBall v n 0) (ha : 0 ≤ v.ord a) :
    trailingBlock A b a ∈ hyperspecialMatrixSet v (n + 1) ↔ v.ord a = 0 ∧ A ∈ hyperspecialMatrixSet v n := by
  constructor
  · rintro ⟨g, hg, he⟩
    have hne : A.det ≠ 0 := by
      intro hD
      apply g.det_ne_zero
      change g.val = trailingBlock A b a at he
      rw [he, trailingBlock_det, hD, zero_mul]
    let g₀ : FinitePlaceGL n v := Matrix.GeneralLinearGroup.mkOfDetNeZero A hne
    have hg' : g = trailingBlockGL v g₀ b a := Units.ext he
    have hD := determinant_order_eq_zero_of_integral v g hg
    rw [hg', determinant_order_trailingBlock] at hD
    have hN := determinant_order_nonneg_of_matrixUnitCube v g₀ hA
    have hD' : v.ord g₀.det = 0 := by omega
    exact ⟨by omega, ⟨g₀, (mem_integralGroup_iff_cube_order v g₀).2 ⟨hA,hD'⟩, rfl⟩⟩
  · rintro ⟨ha₀, g₀, hg₀, rfl⟩
    refine ⟨trailingBlockGL v g₀ b a, (mem_integralGroup_iff_cube_order v _).2 ⟨?_, ?_⟩, rfl⟩
    · rw [trailingBlockGL_val, trailingBlock_mem_matrixUnitCube_iff]
      exact ⟨hA, hb, Local.mem_integers.2 ((v.ord_nonneg_iff a).1 ha)⟩
    · rw [determinant_order_trailingBlock,
        determinant_order_eq_zero_of_integral v g₀ hg₀, ha₀, add_zero]

private theorem lintegral_hyperspecialIndicator (n : ℕ) :
    (∫⁻ A, hyperspecialIndicator v n A ∂matrixUnitProbability v n) = integralGroupMatrixMass v n := by
  exact (lintegral_indicator_one (isOpen_hyperspecial_matrices v n).measurableSet).trans
    (integralGroupMatrixMass_eq_cubeProbability v).symm

private theorem ae_upper_rows_integral :
    ∀ᵐ U : Rows ∂Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1)),
      ∀ i, U i ∈ rowBall v (n + 1) 0 := by
  refine Filter.eventually_all.2 (fun i => ?_)
  exact (measurePreserving_eval (fun _ : Fin n => rowUnitProbability v (n + 1)) i).quasiMeasurePreserving.ae
    (ae_restrict_mem (rowBall_measurable v (n + 1) 0))

private theorem lintegral_hyperspecial_fiber (r : Row) (e : ℕ) (hr : r ∈ rowShell v (n + 1) e) :
    (∫⁻ U : Rows, hyperspecialIndicator v (n + 1) (appendLastRow v r U)
      ∂Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))) =
      if e = 0 then integralGroupMatrixMass v n else 0 := by
  let ν := Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))
  obtain ⟨k, a, hk, ha⟩ := exists_rowShell_pivot v r (rowShell_ne_zero v hr) e hr
  let P : Rows → Rows := fun U i => rowRightEquiv v k.val (U i)
  let T : Rows → Matrix (Fin n) (Fin n) Fv := fun U => Matrix.of (fun i j => U i j.castSucc)
  let F : Rows → ℝ≥0∞ := fun U =>
    hyperspecialIndicator v (n + 1) (appendLastRow v (Pi.single (Fin.last n) (a : Fv)) U)
  have hP := measurePreserving_fiber_rotate v k
  have hT : MeasurePreserving T ν (matrixUnitProbability v n) := measurePreserving_fiber_truncate v
  have hF : Measurable F := (hyperspecialIndicator_measurable v (n + 1)).comp
    ((measurePreserving_appendLastRow (n := n) v).measurable.comp
      (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ U, F (P U) ∂ν := by
      apply lintegral_congr
      intro U
      rw [← hyperspecialIndicator_mul_right v (appendLastRow v r U) k, appendLastRow_mul,
        rowRightEquiv_apply, hk]
    _ = ∫⁻ U, F U ∂ν := by rw [← lintegral_map hF hP.measurable, hP.map_eq]
    _ = ∫⁻ U, (if e = 0 then hyperspecialIndicator v n (T U) else 0) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_upper_rows_integral (n := n) v] with U hU
      have hA : T U ∈ matrixUnitCube v n := (mem_matrixUnitCube_iff v (T U)).2
        (fun i j => (rowBall_zero_mem_iff v (U i)).1 (hU i) j.castSucc)
      have hb : (fun i => U i (Fin.last n)) ∈ rowBall v n 0 :=
        (rowBall_zero_mem_iff v _).2 (fun i => (rowBall_zero_mem_iff v (U i)).1 (hU i) (Fin.last n))
      have hn : 0 ≤ v.ord a := by rw [ha]; positivity
      have he : appendLastRow v (Pi.single (Fin.last n) (a : Fv)) U ∈ hyperspecialMatrixSet v (n + 1) ↔
          e = 0 ∧ T U ∈ hyperspecialMatrixSet v n := by
        rw [appendLastRow_single, trailingBlock_mem_hyperspecial_matrices v (T U) _ a hA hb hn, ha]
        norm_cast
      by_cases hp : e = 0 <;>
        by_cases hs : T U ∈ hyperspecialMatrixSet v n <;>
        simp [F, hyperspecialIndicator, he, hp, hs]
    _ = _ := by
      by_cases he : e = 0
      · simp only [he, ite_true]
        rw [← lintegral_map (hyperspecialIndicator_measurable v n) hT.measurable, hT.map_eq,
          lintegral_hyperspecialIndicator]
      · simp [he]

/-- At rank zero the integral group is the unique empty matrix. -/
theorem integralGroupMatrixMass_zero : integralGroupMatrixMass v 0 = 1 := by
  have : Subsingleton (Matrix (Fin 0) (Fin 0) Fv) :=
    inferInstanceAs (Subsingleton (Fin 0 → Fin 0 → Fv))
  have h : hyperspecialMatrixSet v 0 = univ := eq_univ_of_forall fun A =>
    ⟨1, (finitePlaceIntegralSubgroup 0 v).one_mem, Subsingleton.elim _ _⟩
  rw [integralGroupMatrixMass_eq_cubeProbability v]
  change matrixUnitProbability v 0 (hyperspecialMatrixSet v 0) = 1
  rw [h, measure_univ]

/-- Exact volume recursion for the normalization constant in the spherical
integral. Only the primitive last-row shell can come from an integral unit
matrix. -/
theorem integralGroupMatrixMass_succ :
    integralGroupMatrixMass v (n + 1) =
      integralGroupMatrixMass v n * ENNReal.ofReal (primitiveRowMass v (n + 1)) := by
  let μ := rowUnitProbability v (n + 1)
  let ν := Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))
  let F := fun A => hyperspecialIndicator v (n + 1) A
  let Q := fun r : Row => ∫⁻ U : Rows, F (appendLastRow v r U) ∂ν
  let c := integralGroupMatrixMass v n
  have hA := measurePreserving_appendLastRow (n := n) v
  have hF : Measurable F := hyperspecialIndicator_measurable v (n + 1)
  have hQ₀ : Q 0 = 0 := by simp [Q, F, hyperspecialIndicator_appendLastRow_zero]
  have hmass : μ (rowShell v (n + 1) 0) = ENNReal.ofReal (primitiveRowMass v (n + 1)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (rowShell v (n + 1) 0))]
    simp [μ, rowUnitProbability_shell_mass_real]
  rw [← lintegral_hyperspecialIndicator v (n + 1)]
  calc
    _ = ∫⁻ p : Row × Rows, F (appendLastRow v p.1 p.2) ∂μ.prod ν := by
      rw [← hA.map_eq, lintegral_map hF hA.measurable]
    _ = ∫⁻ r, Q r ∂μ := lintegral_prod _ (hF.comp hA.measurable).aemeasurable
    _ = ∑' e : ℕ, ∫⁻ r in rowShell v (n + 1) e, Q r ∂μ :=
      lintegral_rowUnitProbability_eq_shell_tsum v Q hQ₀
    _ = ∑' e : ℕ, (if e = 0 then c else 0) * μ (rowShell v (n + 1) e) := by
      apply tsum_congr
      intro e
      rw [setLIntegral_congr_fun (rowShell_measurable v (n + 1) e)
        (fun r hr => lintegral_hyperspecial_fiber v r e hr), lintegral_const,
        Measure.restrict_apply_univ]
    _ = _ := by
      rw [tsum_eq_single 0]
      · simp [c, hmass]
      · intro e he
        simp [he]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
