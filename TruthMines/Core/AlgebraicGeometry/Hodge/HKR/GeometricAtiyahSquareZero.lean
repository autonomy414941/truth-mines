module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahJetExact

/-! # Square-zero kernel of the geometric diagonal jets

In the ambient product the module epimorphism really has a square-zero
kernel. On an affine open, lift both sections to the ambient ring and use
the quotient by the square of the actual kernel. No splitting of the
extension as a bimodule is assumed.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem ambientJetOpens (U : (pullback f f).Opens) :
    diagonalToFirstNeighborhood f ⁻¹ᵁ (firstNeighborhoodι f ⁻¹ᵁ U) =
      pullback.diagonal f ⁻¹ᵁ U := by
  ext x
  have h := congrArg (fun t : X ⟶ pullback f f => t x) (diagonalToFirstNeighborhood_ι f)
  exact iff_of_eq (congrArg U.1 h)

/-- Reduction of sections of the first neighborhood on an arbitrary open
of the actual ambient square, with the genuine diagonal as its target. -/
def ambientJetReduction (U : (pullback f f).Opens) :
    Γ(geometricFirstNeighborhood f, firstNeighborhoodι f ⁻¹ᵁ U) ⟶ Γ(X, pullback.diagonal f ⁻¹ᵁ U) :=
  (diagonalToFirstNeighborhood f).appLE _ _ (ambientJetOpens f U).ge

private theorem triangle_appLE {T Z Y : Scheme.{u}} (s : T ⟶ Z) (i : Z ⟶ Y) (d : T ⟶ Y)
    (h : s ≫ i = d) (U : Y.Opens) (j : d ⁻¹ᵁ U ≤ s ⁻¹ᵁ (i ⁻¹ᵁ U)) :
    i.app U ≫ s.appLE (i ⁻¹ᵁ U) (d ⁻¹ᵁ U) j = d.app U := by
  subst d
  rw [i.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact (s ≫ i).appLE_eq_app

@[reassoc] theorem ambientJetReduction_comp (U : (pullback f f).Opens) :
    (firstNeighborhoodι f).app U ≫ ambientJetReduction f U = (pullback.diagonal f).app U :=
  triangle_appLE (diagonalToFirstNeighborhood f) (firstNeighborhoodι f) (pullback.diagonal f)
    (diagonalToFirstNeighborhood_ι f) U (ambientJetOpens f U).ge

/-- On every affine ambient open, two sections annihilated by the actual
diagonal restriction have zero product in the first neighborhood. -/
theorem ambientJetKernel_mul_eq_zero [IsSeparated f] (U : (pullback f f).affineOpens)
    (a b : Γ(geometricFirstNeighborhood f, firstNeighborhoodι f ⁻¹ᵁ U))
    (ha : ambientJetReduction f U a = 0) (hb : ambientJetReduction f U b = 0) :
    a * b = 0 := by
  obtain ⟨x, rfl⟩ := (firstNeighborhoodι f).app_surjective U U.2 a
  obtain ⟨y, rfl⟩ := (firstNeighborhoodι f).app_surjective U U.2 b
  have hx : x ∈ RingHom.ker ((pullback.diagonal f).app U).hom := by
    exact (ConcreteCategory.congr_hom (ambientJetReduction_comp f U) x).symm.trans ha
  have hy : y ∈ RingHom.ker ((pullback.diagonal f).app U).hom := by
    exact (ConcreteCategory.congr_hom (ambientJetReduction_comp f U) y).symm.trans hb
  let E := geometricPrincipalPartsAffineIso f U
  apply (ConcreteCategory.bijective_of_isIso E.hom).1
  rw [← map_mul, geometricPrincipalPartsAffineIso_ambient f U (x * y), map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_two]
  exact Ideal.mul_mem_mul hx hy

/-- Diagonal restriction commutes with ordinary restrictions on the ambient space. -/
theorem ambientJetReduction_natural {V U : (pullback f f).Opens} (i : V ≤ U) :
    (geometricFirstNeighborhood f).presheaf.map
        (homOfLE (show firstNeighborhoodι f ⁻¹ᵁ V ≤ firstNeighborhoodι f ⁻¹ᵁ U from
          fun _ hx => i hx)).op ≫ ambientJetReduction f V =
      ambientJetReduction f U ≫ X.presheaf.map
        (homOfLE (show pullback.diagonal f ⁻¹ᵁ V ≤ pullback.diagonal f ⁻¹ᵁ U from
          fun _ hx => i hx)).op := by
  simp only [ambientJetReduction, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- The square-zero conclusion holds on arbitrary opens, not only on affine
charts: use sheaf separatedness after restricting to a basis in the ambient square. -/
theorem ambientJetKernel_mul_eq_zero_on_open [IsSeparated f] (U : (pullback f f).Opens)
    (a b : Γ(geometricFirstNeighborhood f, firstNeighborhoodι f ⁻¹ᵁ U))
    (ha : ambientJetReduction f U a = 0) (hb : ambientJetReduction f U b = 0) :
    a * b = 0 := by
  apply (geometricFirstNeighborhood f).IsSheaf.section_ext
  intro z hz
  obtain ⟨_, ⟨V : (pullback f f).Opens, hV, rfl⟩, hzV, hVU⟩ :=
    (pullback f f).isBasis_affineOpens.exists_subset_of_mem_open
      (show firstNeighborhoodι f z ∈ U from hz) U.2
  let h : firstNeighborhoodι f ⁻¹ᵁ V ≤ firstNeighborhoodι f ⁻¹ᵁ U := fun _ hx => hVU hx
  refine ⟨firstNeighborhoodι f ⁻¹ᵁ V, h, hzV, ?_⟩
  rw [map_mul, map_zero]
  apply ambientJetKernel_mul_eq_zero f ⟨V, hV⟩
  · have e := ConcreteCategory.congr_hom (ambientJetReduction_natural f hVU) a
    simp only [ConcreteCategory.comp_apply] at e
    simpa only [ha, map_zero] using e
  · have e := ConcreteCategory.congr_hom (ambientJetReduction_natural f hVU) b
    simp only [ConcreteCategory.comp_apply] at e
    simpa only [hb, map_zero] using e

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
