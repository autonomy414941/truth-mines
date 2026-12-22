import CasselsPeriodicRestrictionMapScratch
import Mathlib.RepresentationTheory.Homological.FiniteCyclic

open CategoryTheory Rep Finset
open CasselsPeriodicRestrictionMapScratch

set_option autoImplicit false
noncomputable section
namespace CasselsPeriodicRestrictionChainScratch

variable {H G : Type} [CommGroup H] [CommGroup G] [Fintype H] [Fintype G]

abbrev periodicRegular {Q : Type} [CommGroup Q] [Fintype Q] (a : Q) :=
  (Rep.FiniteCyclicGroup.chainComplexFunctor ℤ a).obj (leftRegular ℤ Q)

/-- The periodic regular-chain comparison for the cyclic subgroup
generator sent to the index power, with the two cyclic enumerations. -/
def periodicComparison (f : H →* G) (h : H) (g : G) (d n : ℕ)
    (he : f h = g ^ d)
    (hH : (∑ s : H, MonoidAlgebra.single (f s) (1 : ℤ)) =
      ∑ j ∈ range n, ((MonoidAlgebra.of ℤ G g) ^ d) ^ j)
    (hG : (∑ s : G, MonoidAlgebra.single s (1 : ℤ)) =
      ∑ t ∈ range (d*n), (MonoidAlgebra.of ℤ G g) ^ t) :
    periodicRegular h ⟶ ((resFunctor f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (periodicRegular g) where
  f i := if Even i then evenComponent f else oddComponent f g d
  comm' := by
    rintro i j ⟨rfl⟩
    by_cases hj : Even j
    · have hi : ¬ Even (j + 1) := Nat.even_add_one.not_left.mpr hj
      simpa [periodicRegular,Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst, hj, hi]
        using odd_differential_commutes f h g d he
    · have hi : Even (j + 1) := Nat.even_add_one.2 hj
      simpa [periodicRegular,Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst, hj, hi]
        using even_norm_differential_commutes f g d n hH hG

/-- At degree zero the comparison commutes with the augmentation
which sums group-ring coefficients. -/
theorem periodicComparison_augmentation₀ (f : H →* G) (h : H) (g : G) (d n : ℕ)
    (he : f h = g ^ d)
    (hH : (∑ s : H, MonoidAlgebra.single (f s) (1 : ℤ)) =
      ∑ j ∈ range n, ((MonoidAlgebra.of ℤ G g) ^ d) ^ j)
    (hG : (∑ s : G, MonoidAlgebra.single s (1 : ℤ)) =
      ∑ t ∈ range (d*n), (MonoidAlgebra.of ℤ G g) ^ t) :
    (periodicComparison f h g d n he hH hG).f 0 ≫
      (resFunctor f).map (leftRegularHom (trivial ℤ G ℤ) (1 : ℤ)) =
      leftRegularHom (res f (trivial ℤ G ℤ)) (1 : ℤ) := by
  apply hom_eq_at_regular_generator
  have h₀ : (periodicComparison f h g d n he hH hG).f 0 = evenComponent f := by
    simp [periodicComparison] <;> rfl
  rw [h₀]
  change (leftRegularHom (trivial ℤ G ℤ) (1 : ℤ)).hom
      ((evenComponent f).hom (MonoidAlgebra.single (1 : H) 1)) =
    (leftRegularHom (res f (trivial ℤ G ℤ)) (1 : ℤ)).hom (MonoidAlgebra.single (1 : H) 1)
  rw [evenComponent_single,map_one,leftRegularHom_hom_single,leftRegularHom_hom_single]
  simp

#print axioms periodicComparison
#print axioms periodicComparison_augmentation₀

end CasselsPeriodicRestrictionChainScratch
