/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.Character
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.InverseDoubleCoset

/-! # The native Satake character on arbitrary minuscule classes -/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open scoped Classical BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.Spherical
open CompactOpenHecke
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
/-- An arbitrary minuscule double coset is one of the actual fundamental
Cartan generators, or a central class, according to its cardinality. -/
theorem parameterCharacter_minuscule (v : FinPlace K)
    (α : Fin (n+1)→ℂˣ) (I : Finset (Fin (n+1))) :
    parameterCharacter (SatakeParameter.ofInducingValues α)
      (finitePlaceNormalizedSatake n v
        (trueDoubleCoset ℂ (Hyperspecial (n+1) v) (minusculeDiagonal v I)
          (sphericalCosetSupport_finite v (minusculeDiagonal v I)))) =
      (residueCardSqrt v : ℂ)^(I.card*((n+1)-I.card))*minusculeEulerCoefficient α I.card := by
  classical
  rw [parameterCharacter_ofInducingValues]
  have hr : I.card≤ n+1 := by simpa using Finset.card_le_univ I
  let D : Finset (Fin (n+1))→LocalHecke (n+1) v := fun T =>
    trueDoubleCoset ℂ (Hyperspecial (n+1) v) (minusculeDiagonal v T)
      (sphericalCosetSupport_finite v _)
  have cardCongr (J : Finset (Fin (n+1))) (h : I.card=J.card) : D I=D J :=
    trueDoubleCoset_eq_of_sets v _ _ (Minuscule.minusculeDoubleCoset_eq_of_card_eq v I J h)
  change evaluateSymmetricLaurent α (finitePlaceNormalizedSatake n v (D I))=_
  by_cases h0 : I.card=0
  · have hDI : D I=cartanOperator v (constantCartanWeight (n+1) 0) := by
      rw [cardCongr ∅ (by simpa using h0)]
      unfold D cartanOperator
      congr 1
    rw [hDI,finitePlaceNormalizedSatake_central,evaluateSymmetricLaurent_uniform,
      h0,minusculeEulerCoefficient_eq_sum]
    simp
  by_cases htop : I.card=n+1
  · have hDI : D I=cartanOperator v (constantCartanWeight (n+1) 1) := by
      rw [cardCongr Finset.univ (by simpa using htop)]
      unfold D cartanOperator
      congr 1
      apply Units.ext
      rw [uniformizerDiagonal_matrix,Minuscule.minusculeDiagonal_matrix]
      simp [constantCartanWeight]
    rw [hDI,finitePlaceNormalizedSatake_central,evaluateSymmetricLaurent_uniform,
      htop,minusculeEulerCoefficient_top]
    simp
  let i : Fin n := ⟨n-I.card,by omega⟩
  have hi : n-i.val=I.card := by dsimp [i]; omega
  let J := Finset.univ.filter (fun j : Fin (n+1)=>n+1-(n-i.val) ≤ j.val)
  have hJ : J.card=n-i.val := minusculeTail_card (by omega)
  have hD : cartanOperator v (jumpCartanWeight i)=D J := by
    unfold cartanOperator D
    simp only [jumpCartanWeight_eq_tail,minusculeTail_diagonal,J]
  rw [cardCongr J (hJ.trans hi).symm,←hD,finitePlaceNormalizedSatake_minuscule,
    map_smul,evaluateSymmetricLaurent_elementary,satakeNormalizationUnit_val,hi,smul_eq_mul]


end TruthMines.Core.NumberTheory.Automorphic.Spherical
end
