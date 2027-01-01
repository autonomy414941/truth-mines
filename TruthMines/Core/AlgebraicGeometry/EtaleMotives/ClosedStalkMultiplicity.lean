/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointCycleExpansion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Localization.Algebra

/-! # Local multiplicity of a scheme-theoretic closed immersion
On any affine neighbourhood the kernel of a closed immersion on stalks
is the localization of the actual scheme-theoretic ideal, with all
nilpotents retained. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem closed_stalk_kernel (i : Y ⟶ X) [IsClosedImmersion i] (y : Y)
    (U : X.Opens) (hU : IsAffineOpen U) (hx : i y ∈ U) :
    RingHom.ker (i.stalkMap y).hom = (i.ker.ideal ⟨U,hU⟩).map (X.presheaf.germ U (i y) hx).hom := by
  let V := i ⁻¹ᵁ U
  have hy : y ∈ V := hx
  have hV : IsAffineOpen V := hU.preimage i
  let α := (i.app U).hom
  let P := (hU.primeIdealOf ⟨i y,hx⟩).asIdeal
  let Q := (hV.primeIdealOf ⟨y,hy⟩).asIdeal
  have hp : Ideal.comap α Q = P := by
    have ht := congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE (f := i) U hU V hV le_rfl hy)
    rw [show i.appLE U V le_rfl = i.app U from i.appLE_eq_app] at ht
    exact ht
  have hPQ : Submonoid.map α P.primeCompl = Q.primeCompl := by
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      change α a ∉ Q
      change a ∉ P at ha
      rw [← hp] at ha
      exact ha
    · intro hb
      obtain ⟨a,ha⟩ := i.app_surjective U hU b
      refine ⟨a,?_,ha⟩
      change a ∉ P
      rw [← hp]
      change α a ∉ Q
      change b ∉ Q at hb
      change α a = b at ha
      rwa [ha]
  let := X.presheaf.algebra_section_stalk (⟨i y,hx⟩ : U)
  let := Y.presheaf.algebra_section_stalk (⟨y,hy⟩ : V)
  let : IsLocalization.AtPrime (X.presheaf.stalk (i y)) P := hU.isLocalization_stalk ⟨i y,hx⟩
  let : IsLocalization.AtPrime (Y.presheaf.stalk y) Q := hV.isLocalization_stalk ⟨y,hy⟩
  let l : X.presheaf.stalk (i y) →+* Y.presheaf.stalk y :=
    IsLocalization.map (Y.presheaf.stalk y) α (hPQ.symm ▸ P.primeCompl.le_comap_map)
  have hl : (i.stalkMap y).hom = l := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext a
    change (i.stalkMap y) (X.presheaf.germ U (i y) hx a) = l (algebraMap _ _ a)
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact (IsLocalization.map_eq _ _).symm
  rw [hl,i.ker_apply]
  exact IsLocalization.ker_map (Y.presheaf.stalk y) α hPQ

theorem closed_stalk_length (i : Y ⟶ X) [IsClosedImmersion i] (y : Y)
    (U : X.Opens) (hU : IsAffineOpen U) (hx : i y ∈ U) :
    length (Y.presheaf.stalk y) (Y.presheaf.stalk y) =
      length (X.presheaf.stalk (i y)) (X.presheaf.stalk (i y) ⧸
        (i.ker.ideal ⟨U,hU⟩).map (X.presheaf.germ U (i y) hx).hom) := by
  rw [← closed_stalk_kernel i y U hU hx]
  let e := RingHom.quotientKerEquivOfSurjective (f := (i.stalkMap y).hom) (i.stalkMap_surjective y)
  exact (length_of_ringEquiv e).symm.trans
    (Module.length_eq_of_surjective (S := X.presheaf.stalk (i y))
      (R := X.presheaf.stalk (i y) ⧸ RingHom.ker (i.stalkMap y).hom)
      (M := X.presheaf.stalk (i y) ⧸ RingHom.ker (i.stalkMap y).hom) Ideal.Quotient.mk_surjective).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
