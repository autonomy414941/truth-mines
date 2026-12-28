-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealTwoBlockCoordinates4
public import TruthMines.Core.NumberTheory.Automorphic.UnipotentCoordinates

/-! # Lebesgue disintegration of the rank-four upper unipotent

The internal two-by-two uppers followed by the four free cross entries
give the ordinary six root coordinates by a unit triangular shear.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix ENNReal
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G2" => Gn 2 ℝ
local notation "N6" => Fin 6 → ℝ
local notation "V2" => Fin 2 → ℝ
local notation "J" => Fin 2 ⊕ (Fin 2 ⊕ Fin 2)

def blockUnipotentIndex4 : J → Fin 6
  | .inl i => ![0,5] i
  | .inr (.inl i) => ![1,2] i
  | .inr (.inr i) => ![3,4] i

def blockUnipotentEquiv4 : J ≃ Fin 6 :=
  { toFun := blockUnipotentIndex4
    invFun := ![Sum.inl 0,Sum.inr (Sum.inl 0),Sum.inr (Sum.inl 1),
      Sum.inr (Sum.inr 0),Sum.inr (Sum.inr 1),Sum.inl 1]
    left_inv := by decide
    right_inv := by decide }

def blockUnipotentLinearChart4 : N6 ≃ᵐ V2×M2 :=
  ((MeasurableEquiv.piCongrLeft (fun _ : J=>ℝ) blockUnipotentEquiv4.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : J=>ℝ))).trans
    ((MeasurableEquiv.refl V2).prodCongr
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2⊕Fin 2=>ℝ)).trans
        (MeasurableEquiv.finTwoArrow (α:=V2)).symm))

theorem blockUnipotentLinearChart4_preserving :
    MeasurePreserving blockUnipotentLinearChart4 volume ((volume : Measure V2).prod (realMatrixMeasure 2)) := by
  unfold blockUnipotentLinearChart4
  exact ((MeasurePreserving.id (volume : Measure V2)).prod
    ((volume_preserving_finTwoArrow V2).symm.comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2⊕Fin 2=>ℝ)))).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : J=>ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : J=>ℝ) blockUnipotentEquiv4.symm))

theorem blockUnipotentLinearChart4_apply (x : N6) :
    blockUnipotentLinearChart4 x=(![x 0,x 5],!![x 1,x 2;x 3,x 4]) := by
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl

def blockUnipotentShear4 (x : N6) : N6 :=
  ![x 0,x 1+x 0*x 3,x 2+x 0*x 4,x 3,x 4,x 5]

theorem blockUnipotentShear4_preserving : MeasurePreserving blockUnipotentShear4 volume volume := by
  let weight : Fin 6→ℕ := ![1,0,0,1,1,1]
  let δ (i : Fin 6) (x : N6) : ℝ := ![0,x 0*x 3,x 0*x 4,0,0,0] i
  have hδ (i : Fin 6) : Measurable (δ i) := by
    fin_cases i <;> first | exact measurable_const | exact (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hs (i : Fin 6) (x y : N6)
      (h : ∀ j : Fin 6,weight i<weight j → x j=y j) : δ i x=δ i y := by
    fin_cases i
    all_goals first
      | rfl
      | exact congrArg₂ (·*·) (h 0 (by decide)) (h 3 (by decide))
      | exact congrArg₂ (·*·) (h 0 (by decide)) (h 4 (by decide))
  have hp := measurePreserving_triangular_shear (volume : Measure ℝ) weight δ hδ hs
  have he : blockUnipotentShear4=(fun x : N6=>fun i=>x i+δ i x) := by
    funext x i
    fin_cases i <;> simp [blockUnipotentShear4,δ]
  rwa [←he] at hp

def realUpper2 (x : ℝ) : G2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,x;0,1] (by simp [Matrix.det_fin_two])

theorem realUpper2_continuous : Continuous realUpper2 := by
  apply (realGL_chart 2).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun x : ℝ=>!![1,x;0,1])
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

theorem realUpper2_rootChart (x : ℝ) :
    realUpper2 x=(rootChart 2 (fun _=>x)).val := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The native GL4 unipotent equals the exact block product for the
sheared six coordinates. -/
theorem realUpper4_block_factor (x : N6) :
    upperUnitriangularGL4 (blockUnipotentShear4 x)=
      realBlockDiag4 (realUpper2 (x 0)) (realUpper2 (x 5))*
        realCrossUnipotent4 !![x 1,x 2;x 3,x 4] := by
  rw [realBlockDiag_cross4]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [upperUnitriangularGL4,upperUnitriangularMat4,
    blockUnipotentShear4,realPairBlockGL4,realPairBlockMat4,upperBlocks,realUpper2,
    Matrix.mul_apply,Fin.sum_univ_two] <;> rfl

theorem blockUnipotent_chart_formula4 (F : RealGL4→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ n : N6,F (upperUnitriangularGL4 n))=
      ∫⁻ z : V2×M2, F (realBlockDiag4 (realUpper2 (z.1 0)) (realUpper2 (z.1 1))*
        realCrossUnipotent4 z.2) ∂((volume : Measure V2).prod (realMatrixMeasure 2)) := by
  have hmeas : Measurable (fun n : N6=>F (upperUnitriangularGL4 n)) :=
    hF.comp measurable_upperUnitriangularGL4
  have hmeas' : Measurable (fun z : V2×M2=>F
      (realBlockDiag4 (realUpper2 (z.1 0)) (realUpper2 (z.1 1))*realCrossUnipotent4 z.2)) :=
    hF.comp ((realBlockDiag_continuous4.comp
      ((realUpper2_continuous.comp ((continuous_apply _).comp continuous_fst)).prodMk
        (realUpper2_continuous.comp ((continuous_apply _).comp continuous_fst)))).mul
          (realCrossUnipotent_continuous4.comp continuous_snd)).measurable
  calc
    _ = ∫⁻ x : N6,F (upperUnitriangularGL4 (blockUnipotentShear4 x)) :=
      (blockUnipotentShear4_preserving.lintegral_comp hmeas).symm
    _ = ∫⁻ x : N6,F (realBlockDiag4 (realUpper2 (x 0)) (realUpper2 (x 5))*
          realCrossUnipotent4 !![x 1,x 2;x 3,x 4]) :=
      lintegral_congr fun x=>congrArg F (realUpper4_block_factor x)
    _ = _ := by
      simpa only [blockUnipotentLinearChart4_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
        using blockUnipotentLinearChart4_preserving.lintegral_comp hmeas'

end TruthMines.Results.GL4BeyondEndoscopy
