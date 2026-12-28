module

public import TruthMines.Results.VacuumPastContinuation.FutureTrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Optical paths lift to causal predecessors in the original development -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)
  {a b : ℝ} {z x : Space} {D : Set X}

include H

theorem Slice.connect {u : ℝ → V} (hab : a < b) (hu : MapsTo u (Icc a b) c.target)
    (hl : ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b))
    (hv : ∀ᵐ r : ℝ, r ∈ Ioo a b → ∃ v : V, HasDerivAt u v r ∧
      0 < v 0 ∧ quad (form P c.symm (u r)) v ≤ 0) :
    reaches P (c.symm (u a)) (c.symm (u b)) := by
  let γ := c.symm ∘ u
  have he : EqOn (c ∘ γ) u (Icc a b) := fun _ ht => c.right_inv (hu ht)
  obtain ⟨K,hK⟩ := hl
  have hK' : LipschitzOnWith K (c ∘ γ) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    rw [he hr,he hs]
    exact hK.dist_le_mul r hr s hs
  apply (reaches_iff P H.marked).mpr
  refine ⟨a,b,γ,hab,?_,rfl,rfl⟩
  refine isFutureCausalSegment_of_compatible_chart (asDevelopment P H.marked)
    ((compatible_iff P).mp H.ok) hab.le (fun t _ => H.source (γ t)) hK' ?_
  filter_upwards [hv] with t ht hm
  obtain ⟨v,hd,hp,hq⟩ := ht hm
  have hev : (c ∘ γ) =ᶠ[𝓝 t] u :=
    Filter.eventually_of_mem (Icc_mem_nhds hm.1 hm.2) (fun _ hr => he hr)
  have heq : (fun i => deriv (fun r => c (γ r) i) t) = (fun i => v i) := by
    funext i
    exact ((EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hd.congr_of_eventuallyEq hev)).deriv
  dsimp only
  rw [heq,show c (γ t) = u t from hev.self_of_nhds]
  exact ⟨hq,(H.oriented (hu (Ioo_subset_Icc_self hm)) hq).mpr hp⟩

theorem Slice.path (ha : 0 < a) (hab : a < b) (h : Hits (H.sound z) a b x) :
    reaches P (c.symm (atLabel z b x)) (c.symm (event (-a) z)) := by
  obtain ⟨v,hv,rfl⟩ := h
  have hu : MapsTo (track z a v) (Icc (-b) (-a)) c.target := by
    intro t ht
    exact H.point (by linarith [ht.2] : 0 < -t) _
  have he : track z a v (-b) = atLabel z b (walk a v b) := by simp [track]
  have hs : track z a v (-a) = event (-a) z := by simp [track,atLabel]
  rw [← he,← hs]
  refine H.connect (neg_lt_neg hab) hu (track_lipschitz z hv.1) ?_
  filter_upwards [track_slope z hv.1] with t ht hm
  have hp : -t ∈ Icc a b := ⟨by linarith [hm.2],by linarith [hm.1]⟩
  refine ⟨_,ht hm,zero_lt_one,?_⟩
  rw [(H.block (H.target.mp (hu (Ioo_subset_Icc_self hm)))).test _ zero_lt_one]
  simp only [event_time,space_event,inv_neg,inv_one,neg_one_smul,neg_neg]
  exact hv.2 _ hp

theorem Slice.predecessor (hD : past P D) (ha : 0 < a) (h : Hits (H.sound z) a b x)
    (hz : c.symm (event (-a) z) ∈ D) : c.symm (atLabel z b x) ∈ D := by
  rcases h.le.eq_or_lt with e|e
  · obtain ⟨v,_,rfl⟩ := h
    simpa [← e,atLabel] using hz
  exact hD _ _ (H.path ha e h) hz

end Geometry

end TruthMines.Results.VacuumPastContinuation
