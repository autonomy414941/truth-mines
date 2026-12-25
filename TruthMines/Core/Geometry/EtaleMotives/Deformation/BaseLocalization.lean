/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.AffineFamily
public import Mathlib.RingTheory.Localization.Ideal

/-! # Localization of the extended Rees ring in the original affine base

The proof keeps the full ideal powers (not radicals). Clearing denominators on the
finite Laurent support works even if the elements to be inverted are zero divisors. -/

open LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

universe u
variable {R S : Type u} [CommRing R] [CommRing S]

private theorem coeff_mul_C (z : LaurentPolynomial R) (a : R) (i : ℤ) :
    (z * C a).coeff i = z.coeff i * a := by
  rw [← single_eq_C,AddMonoidAlgebra.coeff_mul_single_apply]; simp

private theorem coeff_C_mul (z : LaurentPolynomial R) (a : R) (i : ℤ) :
    (C a * z).coeff i = a * z.coeff i := by
  rw [← single_eq_C,AddMonoidAlgebra.coeff_single_mul_apply]; simp

@[simp] theorem map_coeff (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) (z : extendedRees I) (i : ℤ) :
    (map f I J h z).val.coeff i = f (z.val.coeff i) :=
  AddMonoidAlgebra.coeff_mapRingHom f z.val i

@[simp] theorem map_constant (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) (r : R) :
    map f I J h (algebraMap R (extendedRees I) r) =
      algebraMap S (extendedRees J) (f r) := by
  apply Subtype.ext
  change AddMonoidAlgebra.mapRingHom ℤ f (AddMonoidAlgebra.single 0 r) =
    AddMonoidAlgebra.single 0 (f r)
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

variable [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I : Ideal R)
local notation "Iₛ" => I.map (algebraMap R S)
local notation "φ" => map (algebraMap R S) I Iₛ le_rfl

private theorem clear_denominators (z : extendedRees Iₛ) :
    ∃ (b : extendedRees I) (d : M),
      z * algebraMap S (extendedRees Iₛ) (algebraMap R S d.val) = φ b := by
  classical
  have h (i : ℤ) : ∃ p : ↥(I ^ i.toNat : Ideal R) × M,
      z.val.coeff i * algebraMap R S p.2.val = algebraMap R S p.1.val := by
    apply (IsLocalization.mem_map_algebraMap_iff M S).mp
    rw [Ideal.map_pow]
    exact z.property i
  choose p hp using h
  let A := z.val.coeff.support
  let d (i : ℤ) := (p i).2
  let t (i : ℤ) := ∏ j ∈ A.erase i, d j
  let b (i : ℤ) : R := if i ∈ A then (p i).1.val * (t i).val else 0
  let w : LaurentPolynomial R := .ofCoeff (Finsupp.onFinset A b (fun i hi ↦ by
    by_contra hn
    exact hi (by simp [b,hn])))
  have hw : w ∈ extendedRees I := by
    intro i
    change b i ∈ _
    by_cases hi : i ∈ A
    · simpa [b,hi] using (I ^ i.toNat).mul_mem_right (t i).val (p i).1.property
    · simp [b,hi]
  refine ⟨⟨w,hw⟩,∏ j ∈ A, d j,Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))⟩
  change (z.val * C _).coeff i = (φ ⟨w,hw⟩).val.coeff i
  rw [coeff_mul_C,map_coeff]
  change _ = algebraMap R S (b i)
  by_cases hi : i ∈ A
  · rw [← Finset.mul_prod_erase A d hi]
    simp only [b,hi,ite_true,Submonoid.coe_mul,map_mul,← mul_assoc]
    rw [show z.val.coeff i * algebraMap R S (d i).val = _ from hp i]
  · rw [Finsupp.notMem_support_iff.mp hi,zero_mul]
    simp [b,hi]

private theorem clear_equalities (x y : extendedRees I) (h : φ x = φ y) :
    ∃ d : M, algebraMap R (extendedRees I) d.val * x =
      algebraMap R (extendedRees I) d.val * y := by
  classical
  have eqs (i : ℤ) := congrArg (fun z : extendedRees Iₛ ↦ z.val.coeff i) h
  have e (i : ℤ) : ∃ d : M, d.val * x.val.coeff i = d.val * y.val.coeff i := by
    apply (IsLocalization.eq_iff_exists M S).mp
    simpa only [map_coeff] using eqs i
  choose d hd using e
  let A := x.val.coeff.support ∪ y.val.coeff.support
  refine ⟨∏ i ∈ A, d i, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))⟩
  change (C _ * x.val).coeff i = (C _ * y.val).coeff i
  rw [coeff_C_mul,coeff_C_mul]
  by_cases hi : i ∈ A
  · rw [← Finset.prod_erase_mul A d hi,Submonoid.coe_mul,mul_assoc,mul_assoc,hd i]
  · have hx : i ∉ x.val.coeff.support := fun h ↦ hi (Finset.mem_union_left _ h)
    have hy : i ∉ y.val.coeff.support := fun h ↦ hi (Finset.mem_union_right _ h)
    simp [Finsupp.notMem_support_iff.mp hx,Finsupp.notMem_support_iff.mp hy]

/-- On any localization of the original ring, deformation of the extended ideal is
the localization of the deformation algebra in exactly the same base elements. -/
theorem isLocalization_baseChange :
    letI := (φ).toAlgebra
    IsLocalization (M.map (algebraMap R (extendedRees I))) (extendedRees Iₛ) := by
  let _ := (φ).toAlgebra
  refine {map_units := ?_, surj := ?_, exists_of_eq := ?_}
  · rintro ⟨_,m,hm,rfl⟩
    change IsUnit (φ (algebraMap R (extendedRees I) m))
    rw [map_constant]
    exact (IsLocalization.map_units S ⟨m,hm⟩).map (algebraMap S (extendedRees Iₛ))
  · intro z
    obtain ⟨b,d,hd⟩ := clear_denominators M I z
    exact ⟨(b,⟨algebraMap R (extendedRees I) d.val,d.val,d.property,rfl⟩),by
      change z * φ (algebraMap R (extendedRees I) d.val) = φ b
      rw [map_constant]; exact hd⟩
  · intro x y h
    obtain ⟨d,hd⟩ := clear_equalities M I x y h
    exact ⟨⟨algebraMap R (extendedRees I) d.val,d.val,d.property,rfl⟩,hd⟩

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
