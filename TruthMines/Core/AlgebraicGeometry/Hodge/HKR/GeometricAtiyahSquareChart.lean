module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahPrincipalParts
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalPrime
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahNeighborhood
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Cartesian affine-square coordinates for the first neighborhood
Restriction to the true open tensor square carries the scheme-theoretic
diagonal ideal to the ideal of the affine multiplication morphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
universe u
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  {X S : Scheme.{u}} (f : X ⟶ S) (e : Spec (.of R) ≅ S)
  (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e.hom)

/-- The tensor-square presentation of the diagonal is Cartesian, not merely
commutative at its points. -/
theorem affineDiagonal_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (multiplication R A))) j
      (diagonalSquareChart R A f e j hj) (pullback.diagonal f) := by
  let c := diagonalSquareChart R A f e j hj
  let d := Spec.map (CommRingCat.ofHom (multiplication R A))
  let p := Spec.map (CommRingCat.ofHom (S := Envelope R A)
    Algebra.TensorProduct.includeLeftRingHom)
  have dc : d ≫ c = j ≫ pullback.diagonal f := diagonalSquareChart_comm R A f e j hj
  have cp : c ≫ pullback.fst f f = p ≫ j := diagonalSquareChart_fst R A f e j hj
  apply IsPullback.of_isLimit (c := PullbackCone.mk d j dc)
  apply PullbackCone.isLimitAux'
  intro s
  have hs : s.fst ≫ c = s.snd ≫ pullback.diagonal f := s.condition
  have h₂ : (s.fst ≫ p) ≫ j = s.snd := by
    rw [Category.assoc, ← cp, ← Category.assoc, hs, Category.assoc]
    simp
  refine ⟨s.fst ≫ p, ?_, h₂, ?_⟩
  · change (s.fst ≫ p) ≫ d = s.fst
    apply (cancel_mono c).mp
    rw [Category.assoc, dc, ← Category.assoc, h₂, hs]
  · intro m _ h
    apply (cancel_mono j).mp
    exact h.trans h₂.symm

/-- On every affine open of the tensor square, the native diagonal ideal is
precisely the restriction of the global geometric ideal. -/
theorem affineDiagonal_ker [IsSeparated f] (W : (Spec (.of (Envelope R A))).affineOpens) :
    let c := diagonalSquareChart R A f e j hj
    (Spec.map (CommRingCat.ofHom (multiplication R A))).ker.ideal W =
      ((pullback.diagonal f).ker.ideal ⟨c ''ᵁ W, W.2.image_of_isOpenImmersion c⟩).comap
        (c.appIso W).inv.hom :=
  Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _
    (affineDiagonal_isPullback R A f e j hj) W

/-- The true multiplication ideal in the coordinates of the whole tensor square. -/
theorem chartMultiplicationKernel :
    (Spec.map (CommRingCat.ofHom (multiplication R A))).ker.ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    (KaehlerDifferential.ideal R A).comap (Scheme.ΓSpecIso (.of (Envelope R A))).hom.hom := by
  let μ := CommRingCat.ofHom (multiplication R A)
  have : IsAffineHom (Spec.map μ) := inferInstance
  rw [Scheme.Hom.ker_apply]
  ext x
  change (Spec.map μ).appTop x = 0 ↔ μ ((Scheme.ΓSpecIso _).hom x) = 0
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality μ) x
  change (Scheme.ΓSpecIso _).hom ((Spec.map μ).appTop x) = μ ((Scheme.ΓSpecIso _).hom x) at h
  rw [← h]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1).symm

/-- The open of the actual ambient product corresponding to the whole tensor chart. -/
def squareChartOpen : (pullback f f).affineOpens :=
  ⟨(diagonalSquareChart R A f e j hj) ''ᵁ ⊤,
    (isAffineOpen_top _).image_of_isOpenImmersion _⟩

/-- Pulling the square chart back along the true diagonal recovers the
original affine open of the source, without any rectangular-basis claim. -/
theorem diagonal_preimage_squareChart :
    pullback.diagonal f ⁻¹ᵁ (squareChartOpen R A f e j hj : (pullback f f).Opens) =
      j.opensRange := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (affineDiagonal_isPullback R A f e j hj) (⊤ : (Spec (.of (Envelope R A))).Opens)
  change pullback.diagonal f ⁻¹ᵁ ((diagonalSquareChart R A f e j hj) ''ᵁ ⊤) = j.opensRange
  simpa only [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange] using h.symm

/-- The restriction of the square to the first neighborhood agrees with the
inverse image through the right projection of the original affine chart. -/
theorem neighborhood_preimage_squareChart [IsSeparated f] :
    firstNeighborhoodι f ⁻¹ᵁ (squareChartOpen R A f e j hj : (pullback f f).Opens) =
      firstJetRight f ⁻¹ᵁ j.opensRange := by
  ext z
  obtain ⟨x, rfl⟩ := diagonalToFirstNeighborhood_surjective f z
  change (firstNeighborhoodι f (diagonalToFirstNeighborhood f x)) ∈
      (squareChartOpen R A f e j hj : (pullback f f).Opens) ↔
    (firstJetRight f (diagonalToFirstNeighborhood f x)) ∈ j.opensRange
  have h₁ := congrArg (fun t : X ⟶ pullback f f => t x) (diagonalToFirstNeighborhood_ι f)
  have h₂ := congrArg (fun t : X ⟶ X => t x) (diagonalToFirstNeighborhood_right f)
  change firstNeighborhoodι f (diagonalToFirstNeighborhood f x) = pullback.diagonal f x at h₁
  change firstJetRight f (diagonalToFirstNeighborhood f x) = x at h₂
  rw [h₁, h₂]
  exact SetLike.ext_iff.mp (diagonal_preimage_squareChart R A f e j hj) x

/-- The algebra of ambient coordinates on the chart is the tensor envelope
itself, via restriction followed by the actual affine global sections isomorphism. -/
def squareChartAlgebra : Γ(pullback f f, (squareChartOpen R A f e j hj : (pullback f f).Opens)) ≅
    CommRingCat.of (Envelope R A) :=
  (diagonalSquareChart R A f e j hj).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

theorem squareChartAlgebra_ideal [IsSeparated f] :
    KaehlerDifferential.ideal R A =
      ((pullback.diagonal f).ker.ideal (squareChartOpen R A f e j hj)).map
        (squareChartAlgebra R A f e j hj).hom.hom := by
  let c := diagonalSquareChart R A f e j hj
  let U := squareChartOpen R A f e j hj
  let E := squareChartAlgebra R A f e j hj
  have h := affineDiagonal_ker R A f e j hj ⟨⊤, isAffineOpen_top _⟩
  rw [chartMultiplicationKernel] at h
  trans ((pullback.diagonal f).ker.ideal U).comap E.inv.hom
  · ext z
    have hx := Ideal.ext_iff.mp h ((Scheme.ΓSpecIso (.of (Envelope R A))).inv z)
    change (Scheme.ΓSpecIso (.of (Envelope R A))).hom
      ((Scheme.ΓSpecIso (.of (Envelope R A))).inv z) ∈ KaehlerDifferential.ideal R A ↔
      (c.appIso ⊤).inv ((Scheme.ΓSpecIso (.of (Envelope R A))).inv z) ∈
        (pullback.diagonal f).ker.ideal U at hx
    rw [CommRingCat.hom_inv_apply] at hx
    exact hx
  · exact Ideal.comap_symm E.commRingCatIsoToRingEquiv

/-- The genuine first neighborhood on the open square has the independently
defined affine algebra of first principal parts. -/
def geometricToPrincipalParts [IsSeparated f] :
    Γ(geometricFirstNeighborhood f, firstNeighborhoodι f ⁻¹ᵁ (squareChartOpen R A f e j hj :
      (pullback f f).Opens)) ≅ CommRingCat.of (principalParts R A) := by
  let U := squareChartOpen R A f e j hj
  let E := squareChartAlgebra R A f e j hj
  refine geometricPrincipalPartsAffineIso f U ≪≫
    (Ideal.quotientEquiv _ _ E.commRingCatIsoToRingEquiv ?_).toCommRingCatIso
  change KaehlerDifferential.ideal R A ^ 2 =
    (RingHom.ker ((pullback.diagonal f).app U).hom ^ 2).map E.hom.hom
  rw [Ideal.map_pow, ← Scheme.Hom.ker_apply, ← squareChartAlgebra_ideal R A f e j hj]

/-- Under tensor coordinates, the ambient restriction is exactly reduction
modulo the square of the diagonal ideal. -/
theorem geometricToPrincipalParts_ambient [IsSeparated f]
    (a : Γ(pullback f f, (squareChartOpen R A f e j hj : (pullback f f).Opens))) :
    (geometricToPrincipalParts R A f e j hj).hom
      ((firstNeighborhoodι f).app (squareChartOpen R A f e j hj : (pullback f f).Opens) a) =
      Ideal.Quotient.mk _ ((squareChartAlgebra R A f e j hj).hom a) := by
  unfold geometricToPrincipalParts
  simp only [Iso.trans_hom, ConcreteCategory.comp_apply]
  rw [geometricPrincipalPartsAffineIso_ambient f (squareChartOpen R A f e j hj) a]
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
