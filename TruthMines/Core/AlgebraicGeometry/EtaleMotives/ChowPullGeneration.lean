/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPullImage
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullComposition

/-! # Functorial generation by flat Chow pullback

We work uniformly with representatives in the actual cycle groups, so
the degree changes under composition are justified without choosing any
splitting of the quotient by rational equivalence.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {T X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

theorem fiberPullCycle_relation (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {r : ℕ} (hr : FibersOfPureDimension j r)
    (p : ℤ) {a : AlgebraicCycle X ℤ} (ha : a ∈ relationCycles (.ofField f) p) :
    fiberPullCycle j a ∈ relationCycles (.ofField (j ≫ f)) (p+r) := by
  obtain ⟨b,hb,rfl⟩ := ha
  change (fiberPullGraded j f hr p b).val ∈ _
  apply (mem_relationCycles_iff _ _ _).mpr
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change chowFlatPull j f hr p ((QuotientAddGroup.mk' _) b) = 0
  have hz : (QuotientAddGroup.mk' _) b = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hb
  rw [hz,map_zero]

/-- A cycle formulation of surjectivity in every Chow degree. The witness
is a cycle of the correct degree downstairs, not a real or rational multiple. -/
def ChowGenerated (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (r : ℕ) : Prop :=
  ∀ (p : ℤ) (a : AlgebraicCycle T ℤ), a ∈ degreeCycles (.ofField (j ≫ f)) (p+r) →
    ∃ b : degreeCycles (.ofField f) p, a - fiberPullCycle j b.val ∈ relationCycles (.ofField (j ≫ f)) (p+r)

theorem chowGenerated_iff_surjective (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {r : ℕ} (hr : FibersOfPureDimension j r) :
    ChowGenerated j f r ↔ ∀ p : ℤ, Function.Surjective (chowFlatPull j f hr p) := by
  constructor
  · intro h p
    apply chowFlatPull_surjective_of_pointBasisOne
    intro z hz
    let a := pointBasisOne T z
    obtain ⟨b,hb⟩ := h p a (pointBasisOne_mem_degree _ _ _ hz)
    have e := (pullImageCycles j f p (p+r)).add_mem
      (relation_mem_pullImage j f p (p+r) hb) (fiberPull_mem_image j f p (p+r) b)
    simpa [a] using e
  · intro h p a ha
    let b : degreeCycles (.ofField (j ≫ f)) (p+r) := ⟨a,ha⟩
    obtain ⟨c,hc⟩ := h p (QuotientAddGroup.mk' _ b)
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
    rw [chowFlatPull_mk] at hc
    have hz : (QuotientAddGroup.mk' (rationalEquivalences (.ofField (j ≫ f)) (p+r))) (b-fiberPullGraded j f hr p d) = 0 := by rw [map_sub,hc,sub_self]
    exact ⟨d,(mem_relationCycles_iff _ _ _).mpr ((QuotientAddGroup.eq_zero_iff _).mp hz)⟩

/-- Genuine surjectivity composes, counting both degree shifts. -/
theorem ChowGenerated.comp (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (g : X ⟶ Y) [LocallyOfFiniteType g] [QuasiCompact g]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] {r s : ℕ} (hs : FibersOfPureDimension j s)
    (hg : ChowGenerated g f r) (hj : ChowGenerated j (g ≫ f) s) :
    ChowGenerated (j ≫ g) f (r+s) := by
  intro p a ha
  have e := ofField_congr (Category.assoc j g f)
  have hdim : p+(r+s : ℕ) = (p+r)+s := by push_cast; abel
  rw [e,hdim] at ha ⊢
  obtain ⟨b,hb⟩ := hj (p+r) a ha
  obtain ⟨c,hc⟩ := hg p b.val b.property
  have h := fiberPullCycle_relation j (g ≫ f) hs (p+r) hc
  rw [map_sub] at h
  refine ⟨c,?_⟩
  rw [fiberPullCycle_comp]
  convert (relationCycles _ _).add_mem hb h using 1; abel

/-- An isomorphism has fibre length one at every point, even over a
nonreduced scheme. -/
theorem fiberPullCycle_apply_open (i : X ⟶ Y) [IsOpenImmersion i] (a : AlgebraicCycle Y ℤ) (x : X) :
    fiberPullCycle i a x = a (i x) := by
  rw [fiberPullCycle_stalk, map_maximalIdeal_of_surjective _
    ((ConcreteCategory.isIso_iff_bijective (i.stalkMap x)).mp inferInstance).surjective]
  have h : length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x)) = 1 := by
    exact length_residue_one _
  rw [h]; simp

theorem ChowGenerated.iso (e : T ≅ X) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ChowGenerated e.hom f 0 := by
  intro p a ha
  have hdim := ofField_onOpen e.hom f
  let i : T ↪ X := ⟨e.hom,e.hom.isEmbedding.injective⟩
  let hpt (t : T) := congrArg (fun d : CycleDimensionFunction T ↦ d.dim t) hdim
  let b := extendGraded (.ofField (e.hom ≫ f)) (.ofField f) p i hpt ⟨a,by simpa using ha⟩
  refine ⟨b,?_⟩
  have he : fiberPullCycle e.hom b.val = a := by
    ext t
    rw [fiberPullCycle_apply_open]
    exact cycleExtend_apply_image i a t
  rw [he,sub_self]
  exact AddSubgroup.zero_mem _

/-- Point fibres of an open immersion over a field have dimension zero
whenever nonempty. This is also valid at nonclosed points of the base. -/
theorem pureDimension_openOverField (j : T ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : FibersOfPureDimension j 0 := by
  intro y w
  let x := j.fiberι y w.val
  have he : j x = y := (j.fiberHomeo y w.val).property
  have hh := congrArg (fun d : CycleDimensionFunction T ↦ d.dim x) (ofField_onOpen j f)
  change (CycleDimensionFunction.ofField f).dim (j x) = _ at hh
  rw [he] at hh
  have hf := fieldDimension_fiber j f y w.val
  change (CycleDimensionFunction.ofField (j ≫ f)).dim x = _ at hf
  rw [← hh] at hf
  omega

theorem ChowGenerated.iso_comp (e : T ≅ X) (g : X ⟶ Y) [LocallyOfFiniteType g] [QuasiCompact g]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] {r : ℕ} (hg : ChowGenerated g f r) :
    ChowGenerated (e.hom ≫ g) f r := by
  simpa using ChowGenerated.comp e.hom g f (pureDimension_openOverField e.hom (g ≫ f)) hg
    (ChowGenerated.iso e (g ≫ f))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
