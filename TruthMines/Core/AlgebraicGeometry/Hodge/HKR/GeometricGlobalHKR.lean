module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GlobalHochschildExtDecomposition
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorSheafCoefficientDuality

/-! # Global cohomological Hochschild–Kostant–Rosenberg decomposition

For a smooth separated quasi-compact scheme over a characteristic-zero
field the Hochschild Ext of its actual diagonal, with arbitrary module
coefficients, decomposes into the ordinary cohomology groups of the
dual exterior differential forms tensored with those coefficients.
The exterior-degree cutoff is derived from the scheme itself.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

private def exteriorExtSignedCohomology (M : X.Modules) (q : ℕ) (j : ℤ) :
    signedExt.{_,_,u} (ordinaryForms f q) M j ≃+
      ordinarySheafModuleCohomology (ordinaryTensor X (ordinaryPolyDual f q) M) j := by
  cases j with
  | ofNat n => exact exteriorSheafExtToCohomology f q M n
  | negSucc n =>
    let Z : ModuleCat (Γ(X, ⊤)) := 0
    letI : Subsingleton Z := ModuleCat.subsingleton_of_isZero (isZero_zero _)
    letI : Unique Z := uniqueOfSubsingleton 0
    exact (AddEquiv.ofUnique (M := PUnit) (N := Z))

/-- The standard coefficient action in ordinary sheaf cohomology, including
the zero morphism between the negative-degree zero modules. -/
def ordinarySheafModuleCohomologyMap {X : Scheme.{u}} {M N : X.Modules} (k : M ⟶ N) (j : ℤ) :
    ordinarySheafModuleCohomology M j ⟶ ordinarySheafModuleCohomology N j := by
  cases j with
  | ofNat n => exact ((ordinaryGlobalSections X).rightDerived n).map k
  | negSucc _ => exact 0

private theorem exteriorExtSignedCohomology_postcomp {M N : X.Modules} (k : M ⟶ N) (q : ℕ) (j : ℤ)
    (x : signedExt.{_,_,u} (ordinaryForms f q) M j) :
    exteriorExtSignedCohomology f N q j (signedExtMap.{_,_,u} (ordinaryForms f q) k j x) =
    ordinarySheafModuleCohomologyMap
      (DenseModuleSite.sheafTensorMap X.sheaf (𝟙 (ordinaryPolyDual f q)) k) j
      (exteriorExtSignedCohomology f M q j x) := by
  cases j with
  | ofNat n => exact exteriorSheafExtToCohomology_postcomp f q k n x
  | negSucc _ => exact (ModuleCat.subsingleton_of_isZero (isZero_zero _)).elim _ _

/-- The additive global geometric HKR theorem in every cohomological degree
with arbitrary, not necessarily quasi-coherent, module coefficients. Its
source is Ext on the actual scheme fiber square and its target uses the
derived global-sections functor of ordinary scheme modules. -/
@[no_expose] def geometricGlobalHKR [Fact (IsField (baseGlobalSections S))]
    [CharZero (baseGlobalSections S)] [IsSeparated f] [CompactSpace X]
    (M : X.Modules) (i : ℕ) :
    diagonalHochschildExt f M i ≃+ (∀ q : Fin (exteriorBound f + 1),
      ordinarySheafModuleCohomology (ordinaryTensor X (ordinaryPolyDual f q.val) M)
        ((i : ℤ) - (q.val : ℤ))) :=
  (geometricDiagonalExtDecomposition f M i).trans (AddEquiv.piCongrRight
    (fun q => exteriorExtSignedCohomology f M q.val ((i : ℤ) - (q.val : ℤ))))

/-- Coefficient naturality of the full global HKR theorem: postcomposition
on the geometric square is taken to the ordinary derived-global-sections
map induced by tensoring the coefficient map with the dual exterior forms. -/
theorem geometricGlobalHKR_postcomp [Fact (IsField (baseGlobalSections S))]
    [CharZero (baseGlobalSections S)] [IsSeparated f] [CompactSpace X]
    {M N : X.Modules} (k : M ⟶ N) (i : ℕ) (x : diagonalHochschildExt f M i)
    (q : Fin (exteriorBound f + 1)) :
    geometricGlobalHKR f N i (x.comp (Abelian.Ext.mk₀ ((diagonalPushforward f).map k)) (add_zero i)) q =
    ordinarySheafModuleCohomologyMap
      (DenseModuleSite.sheafTensorMap X.sheaf (𝟙 (ordinaryPolyDual f q.val)) k) ((i : ℤ) - (q.val : ℤ))
      (geometricGlobalHKR f M i x q) := by
  change exteriorExtSignedCohomology f N _ _ (geometricDiagonalExtDecomposition f N i _ q) = _
  rw [geometricDiagonalExtDecomposition_postcomp, exteriorExtSignedCohomology_postcomp]
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
