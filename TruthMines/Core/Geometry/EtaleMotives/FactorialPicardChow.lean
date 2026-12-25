module

public import TruthMines.Core.Geometry.EtaleMotives.PrimeDivisorChowClass
public import TruthMines.Core.Geometry.EtaleMotives.EtalePicardH1

/-! # The Picard--Chow isomorphism on locally factorial schemes
Actual prime-divisor ideal line modules give the negative of each
codimension-one generator. The existing integral Chow homomorphism
is therefore surjective, and normality gives injectivity. The
canonical small-étale Picard isomorphism then identifies this entire
Chow group with first multiplicative-group cohomology. -/
@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Order
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.PicardChow
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
variable (δ : CycleDimensionFunction X)

/-- A point of degree one less than the generic dimension has actual
Krull codimension one. -/
theorem coheight_of_topSubOne (y : X)
    (hy : δ.dim y = δ.dim (genericPoint X)-1) : coheight y = 1 := by
  have hneq : y ≠ genericPoint X := by
    intro he
    rw [he] at hy
    omega
  have hle : y ≤ genericPoint X := Scheme.le_iff_specializes.mpr
    ((genericPoint_spec X).specializes (Set.mem_univ y))
  have hlt : y < genericPoint X := lt_of_le_not_ge hle
    (fun h => hneq ((Scheme.le_iff_specializes.mp h).antisymm (Scheme.le_iff_specializes.mp hle)).eq)
  have hlow := Order.coheight_add_one_le hlt
  rw [generic_coheight_zero,zero_add] at hlow
  refine le_antisymm ?_ hlow
  apply Order.coheight_le_coe_iff.mpr
  intro z hz
  have hgen : z = genericPoint X := by
    by_contra h
    have H := δ.dim_lt_generic z h
    have H' := δ.strictMono hz
    omega
  rw [hgen,generic_coheight_zero]
  norm_num

variable (hUF : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))

/-- The actual prime ideal line has Chow class minus the marked
prime, so its inverse gives the positive generator. -/
theorem primeDivisorIdeal_chowClass (y : X) (hy : coheight y = 1)
    (hdy : δ.dim y = δ.dim (genericPoint X)-1) :
    lineBundleChowClass δ (primeDivisorIdeal_rankOne hUF y hy) =
      -(QuotientAddGroup.mk' (rationalEquivalences δ (δ.dim (genericPoint X)-1))
        ⟨pointBasisOne X y,pointBasisOne_mem_degree δ _ _ hdy⟩) := by
  rw [lineBundleChowClass_eq_frame δ _ (primeIdealDenseFrame y hy),← map_neg]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact primeIdeal_denseFrame_cycle hUF y hy

include hUF in
theorem picardChowHom_surjective : Function.Surjective (picardChowHom δ) := by
  let p := δ.dim (genericPoint X)-1
  let F := QuotientAddGroup.mk' (rationalEquivalences δ p)
  let H := ((picardChowHom δ).range.comap F).map (degreeCycles δ p).subtype
  intro c
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  change degreeCycles δ p at a
  have ha : a.val ∈ H := cycle_mem_of_pointBasisOne H a.val (by
    intro y hy
    have hdy := (mem_degreeCycles δ p a.val).mp a.prop y hy
    have hy1 := coheight_of_topSubOne δ y hdy
    let M := primeDivisorIdealModule y
    let L : SiteLineBundle X.sheaf := ⟨M,(locallyInhabited_frame_iff_scheme M).2
      (primeDivisorIdeal_rankOne hUF y hy1)⟩
    let b : degreeCycles δ p := ⟨pointBasisOne X y,pointBasisOne_mem_degree δ _ _ hdy⟩
    refine ⟨b,?_,rfl⟩
    change F b ∈ (picardChowHom δ).range
    refine ⟨-sitePicardGroupMk X.sheaf L,?_⟩
    rw [map_neg]
    change -lineBundleChowClass δ (primeDivisorIdeal_rankOne hUF y hy1) = _
    rw [primeDivisorIdeal_chowClass δ hUF y hy1 hdy,neg_neg])
  obtain ⟨b,hb,he⟩ := ha
  have e : b = a := Subtype.ext he
  subst b
  exact hb

/-- Stacks, Lemma 31.28.7 (forward implication), with the genuine
codimension-one Chow group as the Weil class group. -/
def picardChowAddEquiv : (sitePicardGroup X.sheaf : Type _) ≃+ TopMinusOneChow δ :=
  AddEquiv.ofBijective (picardChowHom δ)
    ⟨picardChowHom_injective δ (fun x => by letI := hUF x; infer_instance),
     picardChowHom_surjective δ hUF⟩

/-- Canonical comparison of the codimension-one integral Chow
group with actual first small-étale multiplicative cohomology. -/
def chowAddEquivEtaleH1 : TopMinusOneChow δ ≃+ (gmSheaf X).H 1 :=
  (picardChowAddEquiv δ hUF).symm.trans (PicardDescent.picardAddEquivEtaleH1 X)

theorem chowAddEquivEtaleH1_lineBundle (M : SiteLineBundle X.sheaf) :
    chowAddEquivEtaleH1 δ hUF
      (lineBundleChowClass δ ((locallyInhabited_frame_iff_scheme M.1).1 M.2)) =
        PicardDescent.lineBundleEtaleClass M := by
  change (PicardDescent.picardAddEquivEtaleH1 X)
    ((picardChowAddEquiv δ hUF).symm ((picardChowAddEquiv δ hUF) (sitePicardGroupMk X.sheaf M))) = _
  rw [AddEquiv.symm_apply_apply, PicardDescent.picardAddEquivEtaleH1_mk]

end TruthMines.Core.Geometry.EtaleMotives.PicardChow
