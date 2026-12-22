/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.CosetResidue
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IntegralMatrix
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.PermutedDiagonal
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.SchubertImages

/-!
# The honest minuscule coset-to-Schubert-cell equivalence

The quotient by right multiplication of the actual integer subgroup is
classified by residue column subspaces. Every residue cell has a
representative of exactly the upper triangular form used to compute the
spherical operator.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "ResidueAt" => (fun v : FinPlace K => Local.res (Place.Completion (Place.fin v)))

private theorem matrix_toLin_mul {k : Type*} [Field k] (A B : Matrix (Fin n) (Fin n) k) :
    (A*B).toLin' = A.toLin'.comp B.toLin' :=
  map_mul Matrix.toLinAlgEquiv' A B

theorem residueLinear_surjective (v : FinPlace K) (k : finitePlaceIntegralSubgroup n v) :
    Function.Surjective (residueLinear v k) := by
  intro y
  refine ⟨residueLinear v k⁻¹ y, ?_⟩
  change ((residueLinear v k).comp (residueLinear v k⁻¹)) y = y
  rw [← residueLinear_mul, mul_inv_cancel, residueLinear_one]
  rfl

/-- The reduced minuscule coset really is the image of the reduction of
any of its integral matrix representatives. -/
theorem reducedMinusculeCoset_eq_range (v : FinPlace K) (I : Finset (Fin n))
    (c : sphericalCosetSupport v (minusculeDiagonal v I)) {g : FinitePlaceGL n v}
    (hg : g ∈ DoubleCoset.doubleCoset (minusculeDiagonal v I)
      (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v))
      (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)))
    (hc : QuotientGroup.mk g = c.val) (hInt : HasIntegralEntries v g.val) :
    reducedMinusculeCoset v I c = (reduceIntegerMatrix v g.val hInt).toLin'.range := by
  obtain ⟨k,hk,l,hl,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  let k' : finitePlaceIntegralSubgroup n v := ⟨k,hk⟩
  let l' : finitePlaceIntegralSubgroup n v := ⟨l,hl⟩
  let a := minusculeDiagonal v I
  have hRep : QuotientGroup.mk (k'.val*a) = c.val := by
    rw [← hc, QuotientGroup.eq]
    simpa [k',a,mul_assoc] using hl
  rw [reducedMinusculeCoset_eq_of_representative v I c k' hRep]
  have hr : reduceIntegerMatrix v (k*a*l).val hInt =
      (reduceIntegralGroup n v k').val * coordinateResidueDiagonal (ResidueAt v) I *
        (reduceIntegralGroup n v l').val := by
    change reduceIntegerMatrix v (k'.val.val*a.val*l'.val.val) _ = _
    rw [reduceIntegerMatrix_mul v (hasIntegralEntries_mul v (hasIntegralEntries_of_integralGroup v k')
      (hasIntegralEntries_minusculeDiagonal v I)) (hasIntegralEntries_of_integralGroup v l'),
      reduceIntegerMatrix_mul v (hasIntegralEntries_of_integralGroup v k')
        (hasIntegralEntries_minusculeDiagonal v I),
      reduceIntegerMatrix_integralGroup,reduceIntegerMatrix_integralGroup,
      reduceIntegerMatrix_minusculeDiagonal,coordinateResidueDiagonal]
  rw [hr,Matrix.mul_assoc,matrix_toLin_mul,matrix_toLin_mul,LinearMap.range_comp,LinearMap.range_comp]
  change _ = (((residueLinear v l').range.map (coordinateResidueDiagonal (ResidueAt v) I).toLin').map
    (residueLinear v k'))
  rw [LinearMap.range_eq_top_of_surjective _ (residueLinear_surjective v l'),
    Submodule.map_top,range_coordinateResidueDiagonal]
  rfl

/-- All actual residues of a fixed minuscule double coset have the right
codimension. -/
theorem finrank_reducedMinusculeCoset (v : FinPlace K) (I : Finset (Fin n))
    (c : sphericalCosetSupport v (minusculeDiagonal v I)) :
    Module.finrank (ResidueAt v) (reducedMinusculeCoset v I c) = n-I.card := by
  obtain ⟨k,hk⟩ := exists_integral_coset_representative v _ c
  rw [reducedMinusculeCoset_eq_of_representative v I c k hk]
  let e := (GeneralLinearGroup.toLin (reduceIntegralGroup n v k)).toLinearEquiv
  change Module.finrank (ResidueAt v) ((coordinateResidueSubspace (ResidueAt v) I).map
    e.toLinearMap) = n-I.card
  rw [LinearEquiv.finrank_map_eq,finrank_coordinateResidueSubspace]

theorem finrank_chartSubspace {k : Type*} [Field k] (I : Finset (Fin n))
    (c : minusculeFreePositions I → k) :
    Module.finrank k (chartSubspace I c) = n-I.card := by
  rw [(pivotCoordinates (chartSubspace I c)).finrank_eq]
  simp [pivotIndices_chartSubspace]

theorem schubertRepresentative_mem_doubleCoset (v : FinPlace K) (I J : Finset (Fin n))
    (h : I.card = J.card) (c : minusculeFreePositions J → ResidueAt v) :
    (schubertRepresentative v J c).val ∈
      DoubleCoset.doubleCoset (minusculeDiagonal v I)
        (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v))
        (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)) := by
  rw [minusculeDoubleCoset_eq_of_card_eq v I J h]
  exact DoubleCoset.mem_doubleCoset.mpr ⟨(liftedUnipotent v J c).val,
    (liftedUnipotent v J c).property,1,(finitePlaceIntegralSubgroup n v).one_mem,by
      rw [schubertRepresentative_val,mul_one]⟩

/-- The indexed cell data of a given minuscule degree. -/
abbrev MinusculeCellData (v : FinPlace K) (I : Finset (Fin n)) :=
  Σ J : {J : Finset (Fin n) // J.card = I.card},
    minusculeFreePositions J.val → ResidueAt v

/-- The actual double-coset class of the explicitly lifted Schubert cell. -/
def minusculeSchubertClass (v : FinPlace K) (I : Finset (Fin n)) (t : MinusculeCellData v I) :
    sphericalCosetSupport v (minusculeDiagonal v I) :=
  ⟨QuotientGroup.mk (schubertRepresentative v t.1.val t.2).val, ⟨_,schubertRepresentative_mem_doubleCoset
    v I t.1.val t.1.property.symm t.2,rfl⟩⟩

private theorem reduceIntegerMatrix_liftedUnipotent (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → ResidueAt v) :
    reduceIntegerMatrix v (liftedUnipotent v I c).val.val
      (hasIntegralEntries_of_integralGroup v (liftedUnipotent v I c)) =
        (freeUnipotent I c).val := by
  rw [reduceIntegerMatrix_integralGroup]
  ext i j
  rw [reduceIntegralGroup_apply_entry]
  unfold liftedUnipotent
  rw [MulEquiv.symm_apply_apply]
  change IsLocalRing.residue _ ((1 + freeEntryMatrix I (liftFreeEntries v I c)) i j) =
    (1 + freeEntryMatrix I c) i j
  simp only [Matrix.add_apply,map_add]
  have hOne : IsLocalRing.residue _ ((1 : Matrix (Fin n) (Fin n)
      (Local.integers (Place.fin v).Completion)) i j) =
      (1 : Matrix (Fin n) (Fin n) (ResidueAt v)) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  rw [hOne]
  congr 1
  by_cases h : (i,j) ∈ minusculeFreePositions I
  · simp only [freeEntryMatrix,dite_eq_left h,residue_liftFreeEntries]
  · simp only [freeEntryMatrix,dite_eq_right h,map_zero]

theorem reducedMinusculeCoset_schubertClass (v : FinPlace K) (I : Finset (Fin n))
    (t : MinusculeCellData v I) :
    reducedMinusculeCoset v I (minusculeSchubertClass v I t) = chartSubspace t.1.val t.2 := by
  let J := t.1.val
  let u := liftedUnipotent v J t.2
  let a := minusculeDiagonal v J
  have hInt : HasIntegralEntries v (schubertRepresentative v J t.2).val.val := by
    rw [schubertRepresentative_val]
    exact hasIntegralEntries_mul v (hasIntegralEntries_of_integralGroup v u)
      (hasIntegralEntries_minusculeDiagonal v J)
  rw [reducedMinusculeCoset_eq_range v I _ (schubertRepresentative_mem_doubleCoset v I J
    t.1.property.symm t.2) rfl hInt]
  have hR : reduceIntegerMatrix v (schubertRepresentative v J t.2).val.val hInt =
      (freeUnipotent J t.2).val * coordinateResidueDiagonal (ResidueAt v) J := by
    change reduceIntegerMatrix v (u.val.val*a.val) _ = _
    rw [reduceIntegerMatrix_mul v (hasIntegralEntries_of_integralGroup v u)
      (hasIntegralEntries_minusculeDiagonal v J),
      reduceIntegerMatrix_liftedUnipotent,reduceIntegerMatrix_minusculeDiagonal]
    rfl
  rw [hR, matrix_toLin_mul,LinearMap.range_comp,range_coordinateResidueDiagonal]
  exact map_coordinateResidueSubspace_freeUnipotent J t.2

theorem minusculeSchubertClass_bijective (v : FinPlace K) (I : Finset (Fin n)) :
    Function.Bijective (minusculeSchubertClass v I) := by
  constructor
  · rintro ⟨J,c⟩ ⟨J',d⟩ h
    have he := congrArg (reducedMinusculeCoset v I) h
    simp only [reducedMinusculeCoset_schubertClass] at he
    have hh : (⟨J.val,c⟩ : Σ A : Finset (Fin n), minusculeFreePositions A → ResidueAt v) =
        ⟨J'.val,d⟩ := (schubertChart_bijective (ResidueAt v) n).injective he
    have hJ : J = J' := Subtype.ext (congrArg Sigma.fst hh)
    subst J'
    injection hh with _ hc
    cases hc
    rfl
  · intro w
    let W := reducedMinusculeCoset v I w
    obtain ⟨⟨J,c⟩, hW⟩ := (schubertChart_bijective (ResidueAt v) n).surjective W
    have hF := finrank_reducedMinusculeCoset v I w
    change chartSubspace J c = W at hW
    change Module.finrank (ResidueAt v) W = n-I.card at hF
    rw [← hW,finrank_chartSubspace] at hF
    have hJ := Finset.card_le_univ J
    have hI := Finset.card_le_univ I
    simp only [Fintype.card_fin] at hJ hI
    have hcard : J.card = I.card := by omega
    refine ⟨⟨⟨J,hcard⟩,c⟩,reducedMinusculeCoset_injective v I ?_⟩
    rw [reducedMinusculeCoset_schubertClass]
    exact hW

/-- The finite sum is over exactly these residue-coordinate cells, with no
multiplicity or missing coset. -/
def minusculeSchubertClassEquiv (v : FinPlace K) (I : Finset (Fin n)) :
    MinusculeCellData v I ≃ sphericalCosetSupport v (minusculeDiagonal v I) :=
  Equiv.ofBijective _ (minusculeSchubertClass_bijective v I)

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
