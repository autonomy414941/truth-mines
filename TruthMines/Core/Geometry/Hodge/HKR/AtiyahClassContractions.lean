module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahPrincipalParts
public import TruthMines.Core.Geometry.Hodge.HKR.CanonicalAffineHKR

/-! # Normalization of the actual principal-parts extension

Pushing out the geometric jet extension by any covector gives the native
smooth HKR generator with its sign. Ordered products test this normalization
in every degree, also prior to any comparison of sheaf representatives.
This is a scalar test, not a replacement for that comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne
universe u
variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- Contracting the actual affine Atiyah extension with a coefficient morphism
returns the negative of the existing conormal connecting functional. -/
theorem universalClass_comp (M : ModuleCat.{u} A) (l : Ω[A⁄k] →ₗ[A] M) :
    (universalClass k A).comp (Ext.mk₀
      ((ModuleCat.restrictScalars (multiplication k A)).map (ModuleCat.ofHom l))) (add_zero 1) =
        -conormalExtOne k A M l := by
  rw [universalClass_eq_conormalExtOne, ← map_neg]
  change (((diagonalSES_exact k A).extClass.comp (Ext.mk₀
    (intoIdealHom k A (ModuleCat.of A Ω[A⁄k]) (-LinearMap.id))) (add_zero 1)).comp
      (Ext.mk₀ _) (add_zero 1)) =
    (diagonalSES_exact k A).extClass.comp (Ext.mk₀ (intoIdealHom k A M (-l))) (add_zero 1)
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  congr 2
  ext r
  exact map_neg l (KaehlerDifferential.fromIdeal k A r)

/-- Iterate contractions of the principal-parts extension in the indicated
Yoneda order; the definition does not use a smooth HKR isomorphism. -/
def contractedPowers :
    (n : ℕ) → (Fin n → Module.Dual A Ω[A⁄k]) → relativeCohomology k A (ModuleCat.of A A) n
  | 0, _ => Ext.mk₀ (𝟙 (diagonal k A))
  | n+1, v => ((universalClass k A).comp (Ext.mk₀
      ((ModuleCat.restrictScalars (multiplication k A)).map
        (ModuleCat.ofHom (v 0)))) (add_zero 1)).comp
      (contractedPowers n (fun i => v i.succ)) (Nat.add_comm 1 n)

/-- The scalar tests in every degree recover the independent smooth affine
Yoneda-HKR isomorphism on the prescribed ordered exterior word. -/
theorem contractedPowers_eq_hkr [Algebra.Smooth k A] (n : ℕ)
    (v : Fin n → Module.Dual A Ω[A⁄k]) :
    contractedPowers k A n v =
      intrinsicSmoothAffineHKRClass k A n (exteriorPower.ιMulti A n v) := by
  rw [intrinsicSmoothAffineHKRClass_on_wedge]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [contractedPowers, intrinsicYonedaMonomial,
      universalClass_comp k A (ModuleCat.of A A) (v 0), ih]

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
