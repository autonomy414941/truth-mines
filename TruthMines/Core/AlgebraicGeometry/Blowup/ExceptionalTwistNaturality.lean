/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalLineCharts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistDirectImage

/-! # Naturality of the exceptional ideal comparison under Rees base change -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (I : Ideal R) (J : Ideal S)
variable (eqI : I.map f = J)
local notation "Φ" => mapReesPieces f I J eqI.le
local notation "hΦ" => mapReesPieces_irrelevant f I J eqI
local notation "π" => Proj.map Φ hΦ
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def mappedParameter (a : I) : J := ⟨f a,eqI ▸ Ideal.mem_map_of_mem f a.property⟩

private theorem map_parameter (a : I) :
    Φ (parameter I a) = parameter J (mappedParameter f I J eqI a) := by
  apply Subtype.ext
  exact Polynomial.map_monomial f

private theorem map_constant (a : R) :
    Φ (algebraMap R (reesAlgebra I) a) = algebraMap S (reesAlgebra J) (f a) := by
  apply Subtype.ext
  exact Polynomial.map_C f

/-- Restriction of the actual regular function defined by a twist section is
the regular function defined by the restricted section. No flatness is needed. -/
theorem positiveTwistToStructure_map (U : (overAffine I).Opens)
    (z : ProjTwist.sections (reesPiece I) 1 (op U)) :
    ((π).app U) ((positiveTwistToStructure I).app U z) =
      (positiveTwistToStructure J).app (π ⁻¹ᵁ U) (ProjTwist.mapTwistSection Φ hΦ 1 U z) := by
  apply Subtype.ext
  funext y
  apply HomogeneousLocalization.val_injective
  let x : U := ⟨ProjectiveSpectrum.comap Φ hΦ y.val,y.prop⟩
  obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((affineCharts_cover I).ge (Set.mem_univ x.val))
  let b := mappedParameter f I J eqI a
  have hb : y.val ∈ Proj.basicOpen (reesPiece J) (parameter J b) := by
    rw [←map_parameter f I J eqI a]
    exact ha
  change (HomogeneousLocalization.localRingHom Φ _ _ rfl
    (((positiveTwistToStructure I).app U z).val x)).val = _
  rw [HomogeneousLocalization.val_localRingHom,positiveTwistToStructure_value_on_chart I U z x a ha,
    positiveTwistToStructure_value_on_chart J _ _ y b hb,map_mul]
  congr 1
  let : y.val.asHomogeneousIdeal.toIdeal.IsPrime := y.val.isPrime
  rw [Localization.localRingHom_mk]
  apply congrArg₂ Localization.mk (map_constant f I J eqI a.val)
  exact Subtype.ext (map_parameter f I J eqI a)

end TruthMines.Core.AlgebraicGeometry.Blowup
