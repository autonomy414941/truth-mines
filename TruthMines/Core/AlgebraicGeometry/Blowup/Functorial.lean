/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Effective

/-! # Comparison under arbitrary base change and the complement of the centre -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors
namespace TruthMines.Core.AlgebraicGeometry.Blowup
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (I : X.IdealSheafData)

/-- The canonical comparison for arbitrary morphisms of base schemes.
Only its flat case is asserted to be a fibre-product square. -/
def baseChangeMap (f : Y ⟶ X) : scheme (I.comap f) ⟶ scheme I :=
  (lift_unique I (projection (I.comap f) ≫ f)
    (by rw [Scheme.IdealSheafData.comap_comp]; exact exceptional_ideal_effective _)).choose

@[reassoc (attr := simp)]
theorem baseChangeMap_projection (f : Y ⟶ X) : baseChangeMap I f ≫ projection I =
    projection (I.comap f) ≫ f :=
  (lift_unique I _ (by rw [Scheme.IdealSheafData.comap_comp]; exact exceptional_ideal_effective _)).choose_spec.1

/-- Stacks 31.33.3 without an affine-base restriction. The centre on
the new base is the actual inverse image as a closed subscheme. -/
theorem flat_base_change (f : Y ⟶ X) [Flat f] : IsPullback (baseChangeMap I f)
    (projection (I.comap f)) (projection I) f := by
  let π := projection I
  let q := pullback.fst π f
  let p := pullback.snd π f
  have h : IsEffectiveCartierIdeal (I.comap (q ≫ π)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact (exceptional_ideal_effective I).comap_flat q
  have e : q ≫ π = p ≫ f := pullback.condition
  have h' : IsEffectiveCartierIdeal ((I.comap f).comap p) := by
    rw [←Scheme.IdealSheafData.comap_comp,←e]; exact h
  apply cartesian_of_terminal_lifts (baseChangeMap_projection I f) (lift_unique _ p h').exists
  · exact (lift_unique I _ h).unique
  · intro g hg
    exact (lift_unique (I.comap f) _ (exceptional_ideal_effective _)).unique hg (Category.id_comp _)

/-- Stacks 31.33.7: blowing up an effective Cartier divisor is the identity, up to the canonical isomorphism. -/
theorem projection_isIso_of_effective (hi : IsEffectiveCartierIdeal I) : IsIso (projection I) := by
  obtain ⟨s,hs,-⟩ := lift_unique I (𝟙 X) (by simpa using hi)
  have eq : projection I ≫ s = 𝟙 _ := (lift_unique I _ (exceptional_ideal_effective I)).unique
    (by rw [Category.assoc,hs,Category.comp_id]) (Category.id_comp _)
  exact ⟨⟨s,eq,hs⟩⟩

/-- The empty closed subscheme is an effective Cartier divisor, with local equation 1. -/
theorem effective_top (X : Scheme.{u}) : IsEffectiveCartierIdeal (⊤ : X.IdealSheafData) := by
  refine ⟨X.affineOpenCover,fun i ↦ ⟨1,one_mem _,?_⟩⟩
  simp [centerOnSpec,Scheme.IdealSheafData.comap_top,Ideal.map_top]

/-- On *every* open disjoint from the support of the centre the actual
pullback of the blowup projection is an isomorphism, including the whole
complement. This is Stacks 31.33.4(1). -/
theorem isIso_off_center (U : X.Opens) (hU : ∀ x : U, (x:X) ∉ I.support) :
    IsIso (pullback.snd (projection I) U.ι) := by
  have he : I.comap U.ι = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff (I.comap U.ι)).mp
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    change x.val ∈ I.support ↔ False
    exact iff_false_intro (hU x)
  have : IsIso (projection (I.comap U.ι)) := projection_isIso_of_effective _ (he ▸ effective_top _)
  rw [←(flat_base_change I U.ι).isoPullback_inv_snd]
  infer_instance

end TruthMines.Core.AlgebraicGeometry.Blowup
