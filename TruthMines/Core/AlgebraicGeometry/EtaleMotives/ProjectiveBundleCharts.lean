/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpaceChowPowers

/-! # Genuine polarized projective-space charts and arbitrary base change

A chart identifies the scheme over the base with the actual projective
space and identifies the line bundle with the positive O(1). There are no
Chow-theoretic assumptions in the local geometric datum. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable (n : ℕ) (k : Type u) [Field k] {T X U Z W : Scheme.{u}}
  (π : T ⟶ X) (s : X ⟶ Spec (.of k)) (M : T.Modules)

/-- A common Cartesian presentation of the restriction and standard projective
space. The isomorphism of line bundles is taken on that very same scheme. -/
def HasPolarizedChart (j : U ⟶ X) : Prop :=
  ∃ (V : Scheme.{u}) (l : V ⟶ T) (q : V ⟶ U) (v : V ⟶ scheme (StandardFlag.Index n) k),
    IsPullback l q π j ∧ IsPullback v q (projection (StandardFlag.Index n) k) (j ≫ s) ∧
      Nonempty ((Scheme.Modules.pullback l).obj M ≅ (Scheme.Modules.pullback v).obj (twistOne (StandardFlag.Index n) k))

/-- The positive line admits local Cartesian identifications with true
projective space and its true degree-one sheaf. -/
def IsPolarizedBundle : Prop := ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ HasPolarizedChart n k π s M U.ι

/-- A polarized chart stays a chart after arbitrary change of base, including
closed, nonreduced and nonflat bases; the map between the chart bases need
only commute with the prescribed structure maps. -/
theorem HasPolarizedChart.baseChange (j : U ⟶ X) (h : HasPolarizedChart n k π s M j)
    (i : Z ⟶ X) (j' : W ⟶ Z) (g : W ⟶ U) (e : g ≫ j = j' ≫ i) :
    HasPolarizedChart n k (pullback.snd π i) (i ≫ s) ((Scheme.Modules.pullback (pullback.fst π i)).obj M) j' := by
  obtain ⟨V,l,q,v,H,S,⟨E⟩⟩ := h
  let t := pullback.fst q g
  let b := pullback.snd q g
  let a := t ≫ l
  let d := t ≫ v
  have Hp : IsPullback a b π (j' ≫ i) := e ▸ (IsPullback.of_hasPullback q g).paste_horiz H
  have Hs : IsPullback d b (projection (StandardFlag.Index n) k) (j' ≫ i ≫ s) := by
    have hc := (IsPullback.of_hasPullback q g).paste_horiz S
    simpa only [← Category.assoc,e] using hc
  let L := pullback.lift a (b ≫ j') (Hp.w.trans (Category.assoc ..).symm)
  have HL : L ≫ pullback.fst π i = t ≫ l := pullback.lift_fst ..
  refine ⟨_,L,b,d,?_,Hs,⟨?_⟩⟩
  · apply IsPullback.of_right (h₁₂ := pullback.fst π i) _ (pullback.lift_snd ..) (IsPullback.of_hasPullback π i)
    rw [HL]; exact Hp
  · exact (Scheme.Modules.pullbackComp _ _).app M ≪≫ (Scheme.Modules.pullbackCongr HL).app M ≪≫
      ((Scheme.Modules.pullbackComp t l).app M).symm ≪≫ (Scheme.Modules.pullback t).mapIso E ≪≫
      (Scheme.Modules.pullbackComp t v).app _

/-- The standard space has the prescribed charts on every change of base,
with precisely its intrinsic tautological quotient. -/
theorem standard_hasPolarizedChart (j : U ⟶ X) :
    HasPolarizedChart n k (overProjection (StandardFlag.Index n) k s) s
      (relativeTwist (StandardFlag.Index n) k s) j := by
  let p := projection (StandardFlag.Index n) k
  let v := pullback.fst p (j ≫ s)
  let l := productBaseChange p s j
  refine ⟨_,l,pullback.snd p (j ≫ s),v,productBaseChange_square p s j,IsPullback.of_hasPullback ..,⟨?_⟩⟩
  exact (Scheme.Modules.pullbackComp l (pullback.fst p s)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (productBaseChange_fst p s j)).app _

/-- Free projective bundles satisfy the geometric hypothesis for the positive
tautological line, over every base. -/
theorem standard_isPolarizedBundle :
    IsPolarizedBundle n k (overProjection (StandardFlag.Index n) k s) s
      (relativeTwist (StandardFlag.Index n) k s) :=
  fun _ ↦ ⟨⊤,trivial,standard_hasPolarizedChart n k s (⊤ : X.Opens).ι⟩

/-- The local geometric trivializations force the true relative dimension
on all components over all residue fields. -/
theorem polarized_pureDimension [LocallyOfFiniteType π]
    (charts : IsPolarizedBundle n k π s M) :
    FibersOfPureDimension π n := by
  intro x w
  obtain ⟨U,hx,V,l,q,v,H,S,_⟩ := charts x
  obtain ⟨y,hy⟩ : x ∈ Set.range U.ι := U.range_ι.symm ▸ hx
  subst x
  let F := fiberComparison H y
  have : IsIso F := fiberComparison_isIso H y
  let e := asIso F
  let z := e.inv w.val
  have hf : F z = w.val := congrArg (fun m : π.fiber (U.ι y) ⟶ _ ↦ m w.val) e.inv_hom_id
  have hz : z ∈ genericPoints _ := (mem_genericPoints_iff_coheight_zero _).mpr
    ((coheight_zero_image_iff e.inv w.val).mpr (coheight_eq_zero_of_component_generic w.prop))
  have : LocallyOfFiniteType q := MorphismProperty.of_isPullback S (inferInstance : LocallyOfFiniteType (projection (StandardFlag.Index n) k))
  have D := ChowPush.pureDimension_of_cartesian S (pureDimension (StandardFlag.Index n) k)
  have h := fieldDimension_fiber_square H y z
  rw [hf] at h
  exact h.trans (by simpa only [StandardFlag.card_index,Nat.add_sub_cancel] using D y ⟨z,hz⟩)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
