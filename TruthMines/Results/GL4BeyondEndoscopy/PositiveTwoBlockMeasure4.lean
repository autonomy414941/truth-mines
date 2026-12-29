-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCrossSylvester4

/-! # Splitting the true positive diagonal density into its two blocks -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V2" => Fin 2→ℝ
local notation "V4" => Fin 4→ℝ
local notation "P2" => positiveDiagonal 2
local notation "P4" => positiveDiagonal 4

def twoBlockDiagonalChart4 : V4 ≃ᵐ V2×V2 :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2⊕Fin 2=>ℝ)
    (finSumFinEquiv : Fin 2⊕Fin 2≃Fin 4).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2⊕Fin 2=>ℝ))

theorem twoBlockDiagonalChart4_preserving :
    MeasurePreserving twoBlockDiagonalChart4 volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi _).comp (volume_measurePreserving_piCongrLeft _ _)

theorem twoBlockDiagonalChart4_apply (a : V4) :
    twoBlockDiagonalChart4 a=(![a 0,a 1],![a 2,a 3]) := by
  apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

theorem twoBlockDiagonalChart4_preimage :
    twoBlockDiagonalChart4 ⁻¹' (positiveDiagonal 2 ×ˢ positiveDiagonal 2)=positiveDiagonal 4 := by
  ext a
  simp only [mem_preimage,twoBlockDiagonalChart4_apply,mem_prod,positiveDiagonal,mem_ofPred_eq,Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩⟩ i
    fin_cases i <;> assumption
  · intro ha
    exact ⟨⟨ha 0,ha 1⟩,⟨ha 2,ha 3⟩⟩

def positiveBlockChart4 (a : P4) : P2×P2 :=
  (⟨![a.val 0,a.val 1],by intro i; fin_cases i; exact a.property 0; exact a.property 1⟩,
   ⟨![a.val 2,a.val 3],by intro i; fin_cases i; exact a.property 2; exact a.property 3⟩)

theorem positiveDiagonalLebesgue_sigmaFinite4 (n : ℕ) : SigmaFinite (positiveDiagonalLebesgue n) := by
  apply SigmaFinite.of_map (positiveDiagonalLebesgue n)
    (measurable_subtype_coe (p:=fun x : Fin n→ℝ=>x∈positiveDiagonal n)).aemeasurable
  unfold positiveDiagonalLebesgue
  rw [map_comap_subtype_coe (isOpen_positiveDiagonal n).measurableSet]
  infer_instance

theorem positiveBlockChart4_measurable : Measurable positiveBlockChart4 := by
  have h0 : Measurable (fun a : P4=>![a.val 0,a.val 1]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · change Measurable (fun a : P4=>a.val 0)
      exact (measurable_pi_apply _).comp measurable_subtype_coe
    · change Measurable (fun a : P4=>a.val 1)
      exact (measurable_pi_apply _).comp measurable_subtype_coe
  have h1 : Measurable (fun a : P4=>![a.val 2,a.val 3]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · change Measurable (fun a : P4=>a.val 2)
      exact (measurable_pi_apply _).comp measurable_subtype_coe
    · change Measurable (fun a : P4=>a.val 3)
      exact (measurable_pi_apply _).comp measurable_subtype_coe
  exact h0.subtype_mk.prodMk h1.subtype_mk

theorem positiveBlockChart4_preserving :
    MeasurePreserving positiveBlockChart4 (positiveDiagonalLebesgue 4)
      ((positiveDiagonalLebesgue 2).prod (positiveDiagonalLebesgue 2)) := by
  letI : SigmaFinite (positiveDiagonalLebesgue 2) := positiveDiagonalLebesgue_sigmaFinite4 2
  let e : P2×P2→V2×V2 := Prod.map Subtype.val Subtype.val
  have h₂ := (isOpen_positiveDiagonal 2).isOpenEmbedding_subtypeVal.measurableEmbedding
  have h₄ := (isOpen_positiveDiagonal 4).isOpenEmbedding_subtypeVal.measurableEmbedding
  have he : MeasurableEmbedding e := h₂.prodMap h₂
  have hE := positiveBlockChart4_measurable
  refine ⟨hE,?_⟩
  apply he.map_injective
  rw [Measure.map_map he.measurable hE]
  have hcomp : e ∘ positiveBlockChart4=twoBlockDiagonalChart4 ∘ Subtype.val := by
    funext a
    exact (twoBlockDiagonalChart4_apply a.val).symm
  rw [hcomp,←Measure.map_map twoBlockDiagonalChart4.measurable h₄.measurable]
  letI : SigmaFinite ((volume : Measure V2).comap (Subtype.val : P2→V2)) := positiveDiagonalLebesgue_sigmaFinite4 2
  unfold positiveDiagonalLebesgue
  rw [h₄.map_comap,Subtype.range_coe,←twoBlockDiagonalChart4_preimage,
    ←twoBlockDiagonalChart4.measurableEmbedding.restrict_map,twoBlockDiagonalChart4_preserving.map_eq]
  rw [←Measure.map_prod_map _ _ h₂.measurable h₂.measurable]
  simp only [h₂.map_comap,Subtype.range_coe]
  change ((volume : Measure V2).prod volume).restrict (P2 ×ˢ P2)=_
  exact (Measure.prod_restrict P2 P2).symm

theorem positiveBlockChart4_density (a : P4) :
    positiveTorusDensityANK a=positiveTorusDensityANK (positiveBlockChart4 a).1*
      positiveTorusDensityANK (positiveBlockChart4 a).2 := by
  unfold positiveTorusDensityANK
  rw [Fin.prod_univ_four,Fin.prod_univ_two,Fin.prod_univ_two]
  change ENNReal.ofReal _ = ENNReal.ofReal ((a.val 0)⁻¹*(a.val 1)⁻¹)*ENNReal.ofReal ((a.val 2)⁻¹*(a.val 3)⁻¹)
  rw [←ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (a.property 0).le)
    (inv_nonneg.mpr (a.property 1).le))]
  congr 1
  change _=(a.val 0)⁻¹*(a.val 1)⁻¹*((a.val 2)⁻¹*(a.val 3)⁻¹)
  ring

theorem positiveBlockChart4_group (a : P4) :
    positiveDiagonalGL a=
      realBlockDiag4 (positiveDiagonalGL (positiveBlockChart4 a).1)
        (positiveDiagonalGL (positiveBlockChart4 a).2) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact factorization of the native positive-diagonal density. -/
theorem positiveBlock_lintegral4 (F : P2×P2→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ a : P4,positiveTorusDensityANK a*F (positiveBlockChart4 a) ∂positiveDiagonalLebesgue 4)=
      ∫⁻ a : P2,∫⁻ b : P2,positiveTorusDensityANK a*positiveTorusDensityANK b*F (a,b)
        ∂positiveDiagonalLebesgue 2 ∂positiveDiagonalLebesgue 2 := by
  let : SigmaFinite (positiveDiagonalLebesgue 2) := positiveDiagonalLebesgue_sigmaFinite4 2
  let G (p : P2×P2) := positiveTorusDensityANK p.1*positiveTorusDensityANK p.2*F p
  have hG : Measurable G := ((measurable_positiveTorusDensityANK.comp measurable_fst).mul
    (measurable_positiveTorusDensityANK.comp measurable_snd)).mul hF
  simp_rw [positiveBlockChart4_density]
  change (∫⁻ a : P4,G (positiveBlockChart4 a) ∂positiveDiagonalLebesgue 4)=_
  rw [positiveBlockChart4_preserving.lintegral_comp hG,lintegral_prod _ hG.aemeasurable]

end TruthMines.Results.GL4BeyondEndoscopy
