/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.LocalStabilizer
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.ResidueSubspace

/-!
# Residue images distinguish actual minuscule cosets

Conjugation detects the standard residue flag stabilizer. Applying the
actual reduced integer matrix transports that subspace. Equality of the
transported subspaces is equivalent to equality of the classes xK.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The reduced integer action expressed on the ambient residue column
space. It is the same matrix reduction as the actual residue of K. -/
def residueLinear (v : FinPlace K) (k : finitePlaceIntegralSubgroup n v) :
    (Fin n → Local.res (Place.fin v).Completion) →ₗ[Local.res (Place.fin v).Completion]
      (Fin n → Local.res (Place.fin v).Completion) :=
  (GeneralLinearGroup.toLin (reduceIntegralGroup n v k)).val

theorem residueLinear_one (v : FinPlace K) :
    residueLinear v (1 : finitePlaceIntegralSubgroup n v) = LinearMap.id := by
  unfold residueLinear
  rw [map_one,map_one]
  rfl

theorem residueLinear_mul (v : FinPlace K) (k l : finitePlaceIntegralSubgroup n v) :
    residueLinear v (k*l) = (residueLinear v k).comp (residueLinear v l) := by
  unfold residueLinear
  rw [map_mul,map_mul]
  rfl

/-- The residue column subspace transported by an actual integral matrix. -/
def transportedResidueSubspace (v : FinPlace K) (I : Finset (Fin n))
    (k : finitePlaceIntegralSubgroup n v) :
    Submodule (Local.res (Place.fin v).Completion) (Fin n → Local.res (Place.fin v).Completion) :=
  (coordinateResidueSubspace _ I).map (residueLinear v k)

theorem transportedResidueSubspace_eq_base_iff (v : FinPlace K) (I : Finset (Fin n))
    (k : finitePlaceIntegralSubgroup n v) :
    transportedResidueSubspace v I k = coordinateResidueSubspace _ I ↔
      minusculeConjugate v I k ∈ finitePlaceIntegralSubgroup n v := by
  let W := coordinateResidueSubspace (Local.res (Place.fin v).Completion) I
  have hOne : W.map (residueLinear v (1 : finitePlaceIntegralSubgroup n v)) = W := by
    rw [residueLinear_one,Submodule.map_id]
  rw [minusculeConjugate_mem_integralSubgroup_iff,
    ← map_coordinateResidueSubspace_le_iff, ← map_coordinateResidueSubspace_le_iff]
  change W.map (residueLinear v k) = W ↔
    W.map (residueLinear v k) ≤ W ∧ W.map (residueLinear v k⁻¹) ≤ W
  constructor
  · intro h
    refine ⟨h.le,?_⟩
    have h' := congrArg (fun Z : Submodule _ _ => Z.map (residueLinear v k⁻¹)) h
    rw [← Submodule.map_comp, ← residueLinear_mul, inv_mul_cancel,hOne] at h'
    exact h'.ge
  · rintro ⟨h,h'⟩
    have hm := Submodule.map_mono (f := residueLinear v k) h'
    rw [← Submodule.map_comp, ← residueLinear_mul, mul_inv_cancel,hOne] at hm
    exact le_antisymm h hm

/-- The quotient subgroup occurs in the right argument of the class xK.
The direction of the matrix conjugation is consequently forced. -/
theorem transportedResidueSubspace_eq_iff (v : FinPlace K) (I : Finset (Fin n))
    (k l : finitePlaceIntegralSubgroup n v) :
    transportedResidueSubspace v I k = transportedResidueSubspace v I l ↔
      QuotientGroup.mk (s := finitePlaceIntegralSubgroup n v) (k.val*minusculeDiagonal v I) =
        QuotientGroup.mk (l.val*minusculeDiagonal v I) := by
  rw [QuotientGroup.eq]
  have h : (k.val*minusculeDiagonal v I)⁻¹*(l.val*minusculeDiagonal v I) =
      minusculeConjugate v I (k⁻¹*l) := by
    unfold minusculeConjugate
    change _ = (minusculeDiagonal v I)⁻¹*(k.val⁻¹*l.val)*minusculeDiagonal v I
    group
  rw [h, ← transportedResidueSubspace_eq_base_iff]
  let W := coordinateResidueSubspace (Local.res (Place.fin v).Completion) I
  change W.map (residueLinear v k) = W.map (residueLinear v l) ↔
    W.map (residueLinear v (k⁻¹*l)) = W
  constructor
  · intro he
    have hh := congrArg (fun Z : Submodule _ _ => Z.map (residueLinear v k⁻¹)) he
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← residueLinear_mul, ← residueLinear_mul,
      inv_mul_cancel,residueLinear_one,Submodule.map_id] at hh
    exact hh.symm
  · intro he
    have hh := congrArg (fun Z : Submodule _ _ => Z.map (residueLinear v k)) he
    rw [← Submodule.map_comp,← residueLinear_mul,← mul_assoc,mul_inv_cancel,one_mul] at hh
    exact hh.symm

/-- Every class in a spherical double coset admits an actual left integral
representative. -/
theorem exists_integral_coset_representative (v : FinPlace K) (a : FinitePlaceGL n v)
    (c : sphericalCosetSupport v a) :
    ∃ k : finitePlaceIntegralSubgroup n v, QuotientGroup.mk (k.val*a) = c.val := by
  obtain ⟨g,hg,hc⟩ := c.property
  obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  refine ⟨⟨x,hx⟩,?_⟩
  rw [← hc, QuotientGroup.eq]
  simpa [mul_assoc] using hy

/-- The residue column subspace of an actual minuscule coset. -/
def reducedMinusculeCoset (v : FinPlace K) (I : Finset (Fin n))
    (c : sphericalCosetSupport v (minusculeDiagonal v I)) :
    Submodule (Local.res (Place.fin v).Completion) (Fin n → Local.res (Place.fin v).Completion) :=
  transportedResidueSubspace v I (exists_integral_coset_representative v _ c).choose

theorem reducedMinusculeCoset_eq_of_representative (v : FinPlace K) (I : Finset (Fin n))
    (c : sphericalCosetSupport v (minusculeDiagonal v I))
    (k : finitePlaceIntegralSubgroup n v) (hk : QuotientGroup.mk (k.val*minusculeDiagonal v I) = c.val) :
    reducedMinusculeCoset v I c = transportedResidueSubspace v I k :=
  (transportedResidueSubspace_eq_iff v I _ _).mpr
    ((exists_integral_coset_representative v _ c).choose_spec.trans hk.symm)

/-- Different classes yield different genuine residue subspaces. -/
theorem reducedMinusculeCoset_injective (v : FinPlace K) (I : Finset (Fin n)) :
    Function.Injective (reducedMinusculeCoset v I) := by
  intro c d h
  apply Subtype.ext
  have hc := (exists_integral_coset_representative v _ c).choose_spec
  have hd := (exists_integral_coset_representative v _ d).choose_spec
  exact hc.symm.trans ((transportedResidueSubspace_eq_iff v I _ _).mp h |>.trans hd)

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
