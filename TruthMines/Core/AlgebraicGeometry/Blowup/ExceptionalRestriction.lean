/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalInitialNaturality

/-! # Restriction of the projectivized normal cone atlas -/
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
@[expose] public noncomputable section
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation Polynomial
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open _root_.AlgebraicGeometry CategoryTheory
open TruthMines.Core.AlgebraicGeometry.EtaleMotives HomogeneousIdeal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (I : Ideal R) (J : Ideal S)

def mapReesPieces (h : I.map f ≤ J) : reesPiece I →+*ᵍ reesPiece J where
  __ := ((Polynomial.mapRingHom f).comp (reesAlgebra I).val.toRingHom).codRestrict
    (reesAlgebra J).toSubring (fun p n ↦ by
      change (p.val.map f).coeff n ∈ J^n
      rw [Polynomial.coeff_map]
      exact (mapPowerMember f I J h n ⟨_,p.property n⟩).property)
  map_mem := by
    intro n p hp
    obtain ⟨c,hc⟩ := (mem_reesPiece I p).mp hp
    exact (mem_reesPiece J _).mpr ⟨f c,by change monomial n (f c) = p.val.map f; rw [←hc,Polynomial.map_monomial]⟩

def mapNormalPieces (h : I.map f ≤ J) : normalHomogeneous I →+*ᵍ normalHomogeneous J where
  __ := normalMap f I J h
  map_mem := by
    rintro n _ ⟨p,rfl⟩
    exact ⟨mapPowerMember f I J h n p,(normalMap_monomial f I J h n p).symm⟩

private def reesMonomialLinear (n : ℕ) : ↥(J^n : Ideal S) →ₗ[S] reesAlgebra J :=
  ((Polynomial.monomial n).comp (J^n : Ideal S).subtype).codRestrict
    (reesAlgebra J).toSubmodule (fun p ↦ reesAlgebra.monomial_mem.mpr p.property)

private theorem powerImage {A : Type u} [CommRing A] [Algebra S A] (e : I.map f = J)
    (n : ℕ) (l : ↥(J^n : Ideal S) →ₗ[S] A) (K : Ideal A)
    (gen : ∀ p : ↥(I^n : Ideal R), l (mapPowerMember f I J e.le n p) ∈ K)
    (p : ↥(J^n : Ideal S)) : l p ∈ K := by
  let L : Ideal S := ((K.restrictScalars S).comap l).map (J^n : Ideal S).subtype
  have incl : J^n ≤ L := by
    rw [← e,←Ideal.map_pow,Ideal.map_le_iff_le_comap]
    intro r hr
    exact ⟨mapPowerMember f I J e.le n ⟨r,hr⟩,gen ⟨r,hr⟩,rfl⟩
  obtain ⟨b,hb,eb⟩ := incl p.property
  exact (Subtype.ext eb : b = p) ▸ hb

theorem mapReesPieces_irrelevant (e : I.map f = J) :
    irrelevant (reesPiece J) ≤ (irrelevant (reesPiece I)).map (mapReesPieces f I J e.le) := by
  apply (irrelevant_le _).mpr
  intro n hn x hx
  obtain ⟨s,hs⟩ := (mem_reesPiece J x).mp hx
  have hs' : s ∈ J^n := reesAlgebra.monomial_mem.mp (hs.symm ▸ x.property)
  have hr : reesMonomialLinear J n ⟨s,hs'⟩ = x := Subtype.ext hs
  rw [←hr]
  apply powerImage f I J e n (reesMonomialLinear J n) ((irrelevant (reesPiece I)).map (mapReesPieces f I J e.le)).toIdeal
  intro p
  have eq : mapReesPieces f I J e.le (reesMonomial I n p.val p.property) =
      reesMonomialLinear J n (mapPowerMember f I J e.le n p) := by
    apply Subtype.ext
    exact Polynomial.map_monomial f
  rw [←eq]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem (reesPiece I) hn
    (show reesMonomial I n p.val p.property ∈ reesPiece I n from ⟨p.val,rfl⟩))

theorem mapNormalPieces_irrelevant (e : I.map f = J) :
    irrelevant (normalHomogeneous J) ≤ (irrelevant (normalHomogeneous I)).map (mapNormalPieces f I J e.le) := by
  apply (irrelevant_le _).mpr
  rintro n hn _ ⟨s,rfl⟩
  refine powerImage f I J (A := normalRing J) e n (coneMonomialLinear J n)
    ((irrelevant (normalHomogeneous I)).map (mapNormalPieces f I J e.le)).toIdeal ?_ s
  intro p
  rw [coneMonomialLinear_apply,←normalMap_monomial]
  exact Ideal.mem_map_of_mem (mapNormalPieces f I J e.le).toRingHom
    (mem_irrelevant_of_mem (normalHomogeneous I) hn
      (show coneMonomial I n p ∈ normalHomogeneous I n from ⟨p,rfl⟩))

private theorem graded_square (h : I.map f ≤ J) :
    (initialFormMap J).comp (mapReesPieces f I J h) =
      (mapNormalPieces f I J h).comp (initialFormMap I) := by
  apply DFunLike.ext
  intro p
  rw [reesAlgebra.as_sum_support p,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  let a : ↥(I^n : Ideal R) := ⟨p.val.coeff n,p.property n⟩
  change initialFormMap J (mapReesPieces f I J h (reesMonomial I n a.val a.property)) =
    normalMap f I J h (coneMonomial I n a)
  rw [normalMap_monomial]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  exact Polynomial.map_monomial f

/-- The transition induced by coefficient restriction on the entire associated graded algebra. -/
def projectivizedNormalMap (e : I.map f = J) : projectivizedNormal J ⟶ projectivizedNormal I :=
  Proj.map (mapNormalPieces f I J e.le) (mapNormalPieces_irrelevant f I J e)

private theorem rees_proj_projection (e : I.map f = J) :
    Proj.map (mapReesPieces f I J e.le) (mapReesPieces_irrelevant f I J e) ≫ blowupProjection I =
      blowupProjection J ≫ Spec.map (CommRingCat.ofHom f) := by
  unfold blowupProjection
  rw [Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
  apply ProjectiveSpace.projMap_over_scalars
  intro r
  apply Subtype.ext
  exact Polynomial.map_C f

/-- The genuine coefficientwise map on the Rees Proj is the morphism
characterized by the exceptional Cartier universal property. -/
theorem reesProjMap_eq_compareTo (e : I.map f = J) :
    Proj.map (mapReesPieces f I J e.le) (mapReesPieces_irrelevant f I J e) = compareTo I f J e :=
  ext_of_cartier I (compareTo_cartier I f J e) (rees_proj_projection f I J e) (compareTo_projection I f J e)

/-- The projectivized associated-graded map is compatible with the
actual functorial map of blowups; even the base ring map need not be flat. -/
@[reassoc] theorem projectivizedNormalMap_embedding (e : I.map f = J) :
    projectivizedNormalMap f I J e ≫ exceptionalEmbedding I =
      exceptionalEmbedding J ≫ compareTo I f J e := by
  rw [←reesProjMap_eq_compareTo f I J e]
  simp only [projectivizedNormalMap,exceptionalEmbedding,←Proj.map_comp,graded_square]

variable {X : Scheme.{u}} (𝓘 : X.IdealSheafData)

/-- On an arbitrary scheme, the transition of the exceptional-divisor atlas along
every inclusion of affine opens is induced by the genuine map on all graded pieces. -/
@[reassoc] theorem exceptionalChartInclusion_naturality {U V : X.affineOpens} (i : U ≤ V) :
    projectivizedNormalMap (affineRestriction i).hom (𝓘.ideal V) (𝓘.ideal U) (𝓘.map_ideal i) ≫
        exceptionalChartInclusion 𝓘 V = exceptionalChartInclusion 𝓘 U := by
  apply (cancel_mono (divisorInBlowup 𝓘)).mp
  rw [Category.assoc,exceptionalChartInclusion_toBlowup,exceptionalChartInclusion_toBlowup,
    projectivizedNormalMap_embedding_assoc]
  exact congrArg (exceptionalEmbedding (𝓘.ideal U) ≫ ·) ((relativeReesData 𝓘).cover.trans_map (show U ⟶ V from homOfLE i))

end TruthMines.Core.AlgebraicGeometry.Blowup
