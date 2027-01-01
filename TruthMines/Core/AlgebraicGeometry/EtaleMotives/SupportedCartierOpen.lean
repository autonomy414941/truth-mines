/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SupportedCartierSelf
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowLocalization

/-! # Specializing integral cycles on the open complement

Here the source is cycles, not Chow. The value on the closed fibre is independent of the
chosen ambient cycle lifting the open cycle. Descent through principal divisors is a
separate mathematical assertion. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {U X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (j : U ⟶ X) [IsOpenImmersion j] {M : X.Modules}
variable (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
local notation "D" => sectionZeroScheme hM s
local notation "ιD" => sectionZeroImmersion hM s

/-- Take the closures of the irreducible cycles on the open before intersecting with the
true zero fibre. -/
def openSectionCycleSpecialization (δ : CycleDimensionFunction X) (k : ℤ) :
    degreeCycles (δ.onOpen j) (k+1) →+ ChowGroup (δ.onClosed ιD) k :=
  (zeroSupportCycleCap hM s δ k).comp (extendGraded (δ.onOpen j) δ (k+1)
    ⟨j,j.isOpenEmbedding.injective⟩ (fun _ ↦ rfl))

/-- In the principal (or more generally trivial normal line) case, *every* lift agrees
already in the Chow group of the support. -/
theorem openSectionCycleSpecialization_restrict
    (hc : Set.range ιD = (Set.range j)ᶜ)
    (t : SheafOfModules.unit (D).ringCatSheaf ≅
      ((Scheme.Modules.pullback ιD).obj M : SheafOfModules (D).ringCatSheaf))
    (δ : CycleDimensionFunction X) (k : ℤ) (a : degreeCycles δ (k+1)) :
    openSectionCycleSpecialization j hM s δ k (openGradedRestrict j δ (k+1) a) =
      zeroSupportCycleCap hM s δ k a := by
  let e : U ↪ X := ⟨j,j.isOpenEmbedding.injective⟩
  let a' := extendGraded (δ.onOpen j) δ (k+1) e (fun _ ↦ rfl) (openGradedRestrict j δ (k+1) a)
  have h : openGradedRestrict j δ (k+1) (a'-a) = 0 := by
    rw [map_sub]
    change restrictGraded (δ.onOpen j) δ (k+1) e _ (extendGraded _ _ _ e _ _) - _ = 0
    apply sub_eq_zero.mpr
    exact restrictGraded_extendGraded e (fun _ ↦ rfl) (openGradedRestrict j δ (k+1) a)
  obtain ⟨z,hz⟩ := closedCycleLiftOfZero ιD j hc δ (k+1) h
  have vanish : zeroSupportCycleCap hM s δ k (a'-a) = 0 := by
    rw [← hz]
    exact DFunLike.congr_fun (zeroSupportCycleCap_self_of_frame hM s δ k t) z
  exact sub_eq_zero.mp ((map_sub (zeroSupportCycleCap hM s δ k) a' a).symm.trans vanish)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
