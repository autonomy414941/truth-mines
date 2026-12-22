import CasselsBrauerBocksteinScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBrauerBilinearityScratch

open CategoryTheory Rep groupCohomology
open CasselsRationalCircleTorsionScratch CasselsBrauerBocksteinScratch

variable (G : Type) [Group G] (A : Rep ℤ G)

private abbrev P := Rep.trivial ℤ G ℤ

private def scalarMap (a : A) (ha : ∀ g, A.ρ g a = a) :
    H2 (P G) ⟶ H2 A :=
  groupCohomology.map (MonoidHom.id G) (invariantScalar G A a ha) 2

private theorem cocycleScalarValue (a : A) (ha : ∀ g, A.ρ g a = a)
    (z : cocycles₂ (P G)) (s t : G) :
    mapCocycles₂ (MonoidHom.id G) (invariantScalar G A a ha) z (s,t) =
      (show ℤ from z (s,t)) • a := by
  change LinearMap.toSpanSingleton ℤ A a (show ℤ from z (s,t)) = _
  exact int_smul_eq_zsmul A.hV2 _ _

private theorem scalarMap_zero (z : H2 (P G)) (h0 : ∀ g, A.ρ g 0 = 0) :
    scalarMap G A 0 h0 z = 0 := by
  refine H2_induction_on z (fun c => ?_)
  rw [scalarMap,H2π_comp_map_apply]
  have hC : (mapCocycles₂ (MonoidHom.id G) (invariantScalar G A 0 h0) c) = 0 := by
    apply cocycles₂_ext
    intro s t
    rw [cocycleScalarValue]
    change (show ℤ from c (s,t)) • (0 : A) = 0
    exact zsmul_zero _
  rw [hC,map_zero]

private theorem scalarMap_add (z : H2 (P G))
    (a b : A) (ha : ∀ g, A.ρ g a = a) (hb : ∀ g, A.ρ g b = b)
    (hab : ∀ g, A.ρ g (a+b) = a+b) :
    scalarMap G A (a+b) hab z = scalarMap G A a ha z + scalarMap G A b hb z := by
  refine H2_induction_on z (fun c => ?_)
  simp only [scalarMap,H2π_comp_map_apply,← map_add]
  congr 1
  apply cocycles₂_ext
  intro s t
  rw [cocycleScalarValue]
  change (show ℤ from c (s,t)) • (a+b) =
    mapCocycles₂ _ (invariantScalar G A a ha) c (s,t) +
      mapCocycles₂ _ (invariantScalar G A b hb) c (s,t)
  rw [cocycleScalarValue,cocycleScalarValue]
  exact zsmul_add a b _

/-- At a fixed character the cyclic algebra map is a homomorphism on
the actual invariant scalars. This shares the same native coefficient
cohomology as the Bockstein and is not a second pairing model. -/
def brauerInScalar (χ : G →* Multiplicative rationalModIntegers) :
    ↥(Representation.invariants A.ρ) →+ H2 A where
  toFun a := (characterBrauer G A a.val a.prop χ).toAdd
  map_zero' := scalarMap_zero G A (characterBoundary G χ).toAdd _
  map_add' a b := scalarMap_add G A (characterBoundary G χ).toAdd
    a.val b.val a.prop b.prop (a+b).prop

theorem brauerInScalar_apply (χ : G →* Multiplicative rationalModIntegers)
    (a : A) (ha : ∀ g, A.ρ g a = a) :
    brauerInScalar G A χ ⟨a,ha⟩ = (characterBrauer G A a ha χ).toAdd := rfl

#print axioms brauerInScalar

end CasselsBrauerBilinearityScratch
