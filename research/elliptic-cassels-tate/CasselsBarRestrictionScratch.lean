import CasselsPeriodicRestrictionChainScratch

open CategoryTheory Rep Finsupp
open scoped MonoidAlgebra

set_option autoImplicit false
noncomputable section

namespace CasselsBarRestrictionScratch

variable {k H G : Type} [CommRing k] [Group H] [Group G]

/-- Apply the group map to each entry of an inhomogeneous bar generator. -/
def barComponent (f : H →* G) (n : ℕ) :
    free k H (Fin n → H) ⟶ res f (free k G (Fin n → G)) :=
  freeLift k H _ (fun t => Finsupp.single (f ∘ t) (MonoidAlgebra.single 1 1))

theorem barComponent_single (f : H →* G) (n : ℕ) (x : Fin n → H) (s : H) (r : k) :
    (barComponent f n).hom (Finsupp.single x (MonoidAlgebra.single s r)) =
      Finsupp.single (f ∘ x) (MonoidAlgebra.single (f s) r) := by
  change Representation.freeLift (res f (free k G (Fin n → G))).ρ
      (fun t => Finsupp.single (f ∘ t) (MonoidAlgebra.single 1 1))
      (Finsupp.single x (MonoidAlgebra.single s r)) = _
  rw [Representation.freeLift_single_single]
  change r • (Representation.finsupp (leftRegular k G).ρ (Fin n → G) (f s))
      (Finsupp.single (f ∘ x) (MonoidAlgebra.single 1 1)) = _
  rw [Representation.finsupp_single]
  simp [Representation.ofMulAction_single]

theorem barComponent_d (f : H →* G) (n : ℕ) :
    barComponent (k := k) f (n + 1) ≫ (resFunctor f).map (Rep.barComplex.d k G n) =
      Rep.barComplex.d k H n ≫ barComponent f n := by
  apply Rep.free_ext
  intro x
  change (Rep.barComplex.d k G n).hom
      ((barComponent f (n+1)).hom (Finsupp.single x (MonoidAlgebra.single 1 1))) =
    (barComponent f n).hom
      ((Rep.barComplex.d k H n).hom (Finsupp.single x (MonoidAlgebra.single 1 1)))
  rw [barComponent_single,map_one,Rep.barComplex.d_single,Rep.barComplex.d_single,
    map_add,map_sum,barComponent_single]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [barComponent_single,map_one]
  simp only [Fin.comp_contractNth,map_mul]

/-- The actual bar complex comparison inducing cochains restriction. -/
def barComparison (f : H →* G) :
    barComplex k H ⟶
      ((resFunctor f).mapHomologicalComplex (ComplexShape.down ℕ)).obj (barComplex k G) where
  f n := barComponent f n
  comm' := by
    rintro _ j ⟨rfl⟩
    simpa [Rep.barComplex.d_def] using barComponent_d f j

#print axioms barComponent_single
#print axioms barComparison

end CasselsBarRestrictionScratch
