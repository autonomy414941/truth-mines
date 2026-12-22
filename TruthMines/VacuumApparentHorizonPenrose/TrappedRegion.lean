module

public import TruthMines.VacuumApparentHorizonPenrose.MaximumPrinciple

/-!
# The region defined from local weak outer boundaries

For the chosen asymptotic end, one may take the union of the closed sides
of weak outer boundaries, allowing sets disjoint from the other end. A single
weak boundary whose closed side contains all such sets computes that union
and its relative frontier.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


def localTrappedRegion (g k : Sym2Field3) : Set Vec3 :=
  ⋃ (D : Set Vec3) (_ : WeakOuterDomain g k D), D

lemma interior_closedSide (S : BoundingSurfaceP3) :
    interior (closedSide S) = S.interiorRegion := by
  apply Subset.antisymm
  · intro x hx
    have hmem := interior_subset hx
    have hle : S.definingFn x ≤ 0 := hmem.2
    refine ⟨hmem.1, hle.lt_of_ne fun he => ?_⟩
    have hl : IsLocalMax S.definingFn x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
      exact (show S.definingFn z ≤ 0 from hz.2).trans he.ge
    have hfd : fderiv ℝ S.definingFn x = 0 := hl.fderiv_eq_zero
    exact S.regular_carrier x he (by simp [pderiv3,hfd])
  · exact interior_maximal (fun x hx => ⟨hx.1, hx.2.le⟩)
      (isOpen_boundingSurface_interiorRegion S)

lemma frontier_closedSide (S : BoundingSurfaceP3) :
    S.carrier = puncturedSpace3 ∩ frontier (closedSide S) := by
  rw [frontier,interior_closedSide]
  ext x
  constructor
  · intro hx
    have hp := S.subset_punctured hx
    exact ⟨hp,subset_closure (show x ∈ closedSide S from
      ⟨hp, (show S.definingFn x = 0 from hx).le⟩),fun hi => hi.2.ne hx⟩
  · rintro ⟨hp,hcl,hn⟩
    have hge : 0 ≤ S.definingFn x := le_of_not_gt fun hl => hn ⟨hp,hl⟩
    apply le_antisymm _ hge
    by_contra! hpos
    have hext : S.exteriorRegion ∈ 𝓝 x :=
      (isOpen_boundingSurface_exteriorRegion S).mem_nhds ⟨hp,hpos⟩
    obtain ⟨y,hy,hmem⟩ := mem_closure_iff_nhds.mp hcl _ hext
    exact not_lt_of_ge (show S.definingFn y ≤ 0 from hmem.2) hy.2

/-- The two conventions for trapped regions have the same relative frontier. -/
theorem outermost_of_local_confinement {g k : Sym2Field3} {S : BoundingSurfaceP3}
    (hm : IsFutureMOTSP3 g k S)
    (hc : ∀ D : Set Vec3, WeakOuterDomain g k D → D ⊆ closedSide S) :
    IsOutermostFutureMOTSP3 g k S ∧
      localTrappedRegion g k = closedSide S ∧
      S.carrier = puncturedSpace3 ∩ frontier (localTrappedRegion g k) := by
  have hweak : IsWeaklyFutureOuterTrappedP3 g k S := fun x hx => (hm x hx).le
  have he : localTrappedRegion g k = closedSide S := by
    unfold localTrappedRegion
    exact Subset.antisymm (iUnion₂_subset hc)
      (fun _ hx => mem_iUnion₂.mpr ⟨closedSide S,closedSide_weakOuterDomain hweak,hx⟩)
  refine ⟨isOutermostFutureMOTSP3_of_confinement hm ?_,he,by rw [he,frontier_closedSide]⟩
  intro T ht x hx hle
  exact (hc (closedSide T) (closedSide_weakOuterDomain ht) (show x ∈ closedSide T from
    ⟨hx,hle⟩)).2

end TruthMines.VacuumApparentHorizonPenrose
