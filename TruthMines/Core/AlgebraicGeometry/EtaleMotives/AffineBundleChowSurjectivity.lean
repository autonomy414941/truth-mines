/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineBundleCharts

/-! # Affine bundles generate Chow groups by flat inverse image

This is the finite-type-over-a-field form of Stacks, Lemma 42.32.1.
Only local affine-space triviality is assumed, with no global chosen
coordinates, no prescribed linear transition maps, no smoothness of the
base, and no separability restriction on residue fields.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {Y T : Scheme.{u}} (n : Type u) [Finite n]

theorem chowGenerated_of_finite_affineCharts (m : ℕ)
    {Y T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (j : T ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hr : FibersOfPureDimension j (Nat.card n))
    (U : Fin m → Y.Opens) (cover : ∀ y : Y, ∃ a, y ∈ U a)
    (h : ∀ a, HasAffineSpaceChart n j (U a)) : ChowGenerated j f (Nat.card n) := by
  classical
  induction m generalizing Y T with
  | zero =>
    intro p a ha
    have h0 : a = 0 := by
      ext t; obtain ⟨v,_⟩ := cover (j t); exact Fin.elim0 v
    exact ⟨0,by simp [h0]⟩
  | succ m ih =>
    let O := U 0
    let I := Scheme.IdealSheafData.vanishingIdeal O.compl
    let Z := I.subscheme
    let i := I.subschemeι
    have hcompl : Set.range i = (Set.range O.ι)ᶜ := by
      rw [Scheme.Opens.range_ι,I.range_subschemeι]
      rfl
    haveI := noetherian_of_immersion i
    haveI := noetherian_of_immersion O.ι
    haveI := noetherian_of_immersion (pullback.fst j i)
    haveI := noetherian_of_immersion (pullback.fst j O.ι)
    have hC (z : Z) : ∃ a : Fin m, z ∈ i ⁻¹ᵁ U a.succ := by
      obtain ⟨v,hv⟩ := cover (i z)
      refine Fin.cases ?_ (fun a hmem ↦ ⟨a,hmem⟩) v hv
      intro hn
      have hx : i z ∈ Set.range i := ⟨z,rfl⟩
      rw [hcompl,Scheme.Opens.range_ι] at hx
      exact (hx hn).elim
    let s := pullback.snd j i
    have hZ : ChowGenerated s (i ≫ f) (Nat.card n) :=
      ih s (i ≫ f) (FibersOfPureDimension.of_closed_square (IsPullback.of_hasPullback j i) hr)
        (fun a ↦ i ⁻¹ᵁ U a.succ) hC
        (fun a ↦ HasAffineSpaceChart.baseChange n j i _ (h a.succ))
    have hU := HasAffineSpaceChart.generated n j O (h 0) (O.ι ≫ f)
    exact ChowGenerated.closed_open (IsPullback.of_hasPullback j i) (IsPullback.of_hasPullback j O.ι) f hcompl hr hZ hU

/-- The local affine-space charts themselves force the asserted dimension
of every generic component over its real residue field. -/
theorem pureDimension_affineBundle (j : T ⟶ Y) [LocallyOfFiniteType j]
    (charts : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ HasAffineSpaceChart n j U) :
    FibersOfPureDimension j (Nat.card n) := by
  intro y v
  obtain ⟨U,hy,l,H⟩ := charts y
  obtain ⟨z,hz⟩ : y ∈ Set.range U.ι := U.range_ι.symm ▸ hy
  subst y
  let F := fiberComparison H z
  have hF : IsIso F := fiberComparison_isIso H z
  let e := asIso F
  let w := e.inv v.val
  have he : F w = v.val := congrArg (fun a : j.fiber (U.ι z) ⟶ _ ↦ a v.val) e.inv_hom_id
  have hgen : w ∈ genericPoints _ := (mem_genericPoints_iff_coheight_zero _).mpr
    ((coheight_zero_image_iff e.inv v.val).mpr (coheight_eq_zero_of_component_generic v.property))
  have h := fieldDimension_fiber_square H z w
  rw [show fiberComparison H z w = v.val from he] at h
  exact h.trans (affineBundle_pureDimension n U.toScheme z ⟨w,hgen⟩)

/-- Stacks 42.32.1: in every integer dimension, true flat inverse image
on integral Chow groups is surjective for Zariski-locally trivial affine
space bundles over finite-type schemes over any field. -/
theorem chowAffineBundlePull_surjective [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (j : T ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (charts : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ HasAffineSpaceChart n j U) (p : ℤ) :
    Function.Surjective (chowFlatPull j f (pureDimension_affineBundle n j charts) p) := by
  classical
  let hr := pureDimension_affineBundle n j charts
  have ch := charts
  choose U hy h using ch
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ (U y : Set Y))
    (fun y ↦ (U y).isOpen) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y,hy y⟩)
  let E := Fintype.equivFin s
  have hc (y : Y) : ∃ a : Fin (Fintype.card s), y ∈ U (E.symm a).val := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
    obtain ⟨hzs,hm⟩ := Set.mem_iUnion.mp hz
    exact ⟨E ⟨z,hzs⟩,by simpa using hm⟩
  have hh := chowGenerated_of_finite_affineCharts n (Fintype.card s) j f hr
    (fun a ↦ U (E.symm a).val) hc (fun a ↦ h _)
  exact (chowGenerated_iff_surjective j f hr).mp hh p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
