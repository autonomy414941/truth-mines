/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NormalSymmetricAlgebra
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RegularPrincipalNormal

/-! # Naturality of every homogeneous initial form -/

open Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

def mapPowerMember (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J)
    (n : ℕ) (a : ↥(I^n : Ideal R)) : ↥(J^n : Ideal S) :=
  ⟨f a.val, Ideal.pow_right_mono h n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ a.property)⟩

@[simp] theorem normalMap_monomial (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J)
    (n : ℕ) (a : ↥(I^n : Ideal R)) :
    normalMap f I J h (coneMonomial I n a) = coneMonomial J n (mapPowerMember f I J h n a) := by
  let p : reesAlgebra I := ⟨Polynomial.monomial n a.val,reesAlgebra.monomial_mem.mpr a.property⟩
  let q : reesAlgebra J := ⟨Polynomial.monomial n (f a.val),reesAlgebra.monomial_mem.mpr
    (mapPowerMember f I J h n a).property⟩
  change normalMap f I J h (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q
  rw [← specialize_positiveEmbedding I,← specialize_positiveEmbedding J,normalMap_specialize]
  apply congrArg (specialize J)
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [map_coeff]
  change f ((Polynomial.toLaurent (Polynomial.monomial n a.val)).coeff i) =
    (Polynomial.toLaurent (Polynomial.monomial n (f a.val))).coeff i
  cases i with
  | ofNat i =>
    exact (congrArg f (toLaurent_coeff_nat (Polynomial.monomial n a.val) i)).trans
      ((show f ((Polynomial.monomial n a.val).coeff i) = (Polynomial.monomial n (f a.val)).coeff i by
        by_cases e : n = i <;> simp [Polynomial.coeff_monomial,e]).trans
        (toLaurent_coeff_nat (Polynomial.monomial n (f a.val)) i).symm)
  | negSucc i =>
    rw [toLaurent_coeff_neg _ _ (by omega),toLaurent_coeff_neg _ _ (by omega),map_zero]

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
