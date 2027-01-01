module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalLineBundleTrivial
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TopChowPrincipal

/-! # The canonical Picard map into codimension-one Chow
The existing line-bundle first Chern class on the fundamental
cycle yields an additive homomorphism on the actual Picard group.
On a normal integral Noetherian scheme its kernel is zero. -/
@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (δ : CycleDimensionFunction X)

abbrev TopMinusOneChow := ChowGroup δ (δ.dim (genericPoint X)-1)

def picardChowFun : SitePicardClasses X.sheaf → TopMinusOneChow δ :=
  Quotient.lift
    (fun M => lineBundleChowClass δ ((locallyInhabited_frame_iff_scheme M.1).1 M.2))
    (fun M N ⟨e⟩ => (lineBundleChowClass_iso δ e ((locallyInhabited_frame_iff_scheme M.1).1 M.2)).symm)

theorem picardChowFun_mk (M : SiteLineBundle X.sheaf) :
    picardChowFun δ (sitePicardGroupMk X.sheaf M) =
      lineBundleChowClass δ ((locallyInhabited_frame_iff_scheme M.1).1 M.2) := rfl

theorem picardChowFun_add (a b : sitePicardGroup X.sheaf) :
    picardChowFun δ (a+b) = picardChowFun δ a + picardChowFun δ b := by
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf a
  obtain ⟨N,rfl⟩ := sitePicardMk_surjective X.sheaf b
  change picardChowFun δ (sitePicardGroupMk X.sheaf M + sitePicardGroupMk X.sheaf N) = _
  rw [sitePicard_add_mk]
  exact lineBundleChowClass_tensor δ ((locallyInhabited_frame_iff_scheme M.1).1 M.2)
    ((locallyInhabited_frame_iff_scheme N.1).1 N.2)

/-- The divisor-class homomorphism on the existing geometric Picard
group, with codimension-one integral Chow as target. -/
def picardChowHom : (sitePicardGroup X.sheaf : Type _) →+ TopMinusOneChow δ where
  toFun := picardChowFun δ
  map_add' := picardChowFun_add δ
  map_zero' := by
    change picardChowFun δ (0 : sitePicardGroup X.sheaf) = 0
    rw [sitePicard_zero]
    exact lineBundleChowClass_of_globalFrame δ (Iso.refl _)

/-- The actual class map is injective for a normal integral
Noetherian scheme (Stacks, Lemma 31.28.6). -/
theorem picardChowHom_injective (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    Function.Injective (picardChowHom δ) := by
  apply (injective_iff_map_eq_zero (picardChowHom δ)).2
  intro a ha
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf a
  let hM := (locallyInhabited_frame_iff_scheme M.1).1 M.2
  let f := pointFrame hM (genericPoint X)
  change lineBundleChowClass δ hM = 0 at ha
  rw [lineBundleChowClass_eq_frame δ hM f] at ha
  let c := cartierGradedCycle X δ (.ofMul (frameSectionCartier hM f))
  change (QuotientAddGroup.mk' _) c = 0 at ha
  have hc := (QuotientAddGroup.eq_zero_iff _).1 ha
  rw [rationalEquivalences_top_sub_one] at hc
  obtain ⟨q,hq⟩ := hc
  have hdiv : cartierWeilCycle X (frameSectionCartier hM f) = principalCycle q.toMul.val := by
    exact (congrArg Subtype.val hq).symm.trans (principalGradedHom_val δ q.toMul)
  obtain ⟨p⟩ := exists_topFrame_of_principal_divisor hn hM f q.toMul hdiv
  apply (sitePicardAddEquivH1 X.sheaf).injective
  rw [map_zero]
  exact lineBundleClass_zero_of_topFrame hM p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
