module

public import TruthMines.Results.VacuumPastContinuation.Reachability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Openness of a backward travel step on a fixed regular strip -/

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

theorem compact_tube {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {s : Set E} (hs : IsCompact s) {z : F} {p : E → F → Prop}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 (x,z), p y.1 y.2) :
    ∀ᶠ y in 𝓝 z, ∀ x ∈ s, p x y := by
  have hp : s ×ˢ {z} ⊆ interior {q : E × F | p q.1 q.2} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = z at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨u,v,_,ho,hu,hv,hi⟩ := generalized_tube_lemma hs isCompact_singleton isOpen_interior hp
  filter_upwards [ho.mem_nhds (hv (mem_singleton z))] with y hy x hx
  exact interior_subset (s := {q : E × F | p q.1 q.2}) (hi (show (x,y) ∈ u ×ˢ v from ⟨hu hx,hy⟩))

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

def labels (c : Chart X) (D : Set X) (s : ℝ) := {x : Space | c.symm (event (-s) x) ∈ D}

include H

theorem Slice.nearby {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : Space) :
    ∀ᶠ y in 𝓝 z, reaches P (c.symm (event (-b) z)) (c.symm (event (-a) y)) := by
  let v (y : Space) := (b-a)⁻¹ • (z-y)
  let g (p : ℝ × Space) := (p.1,(p.1-a) • v p.2 + p.2,v p.2)
  let f (p : ℝ × Space × Space) := (H.sound 0).F p.1 p.2.1 p.2.2
  have hu : ∀ᶠ y in 𝓝 z, ∀ s ∈ Icc a b, f (g (s,y)) ≤ 1 := by
    apply compact_tube isCompact_Icc
    intro s hs
    have hp := ha.trans_le hs.1
    have hg : ContinuousAt g (s,z) := by unfold g v; fun_prop
    have hf : ContinuousAt f (g (s,z)) :=
      ((H.sound 0).smooth s hp _ _).continuousAt
    have h0 : f (g (s,z)) = 0 := by simp [f,g,v,Optics.zero _ hp]
    exact ((hf.comp hg).eventually (gt_mem_nhds (show (f ∘ g) (s,z) < 1 by
      rw [Function.comp_apply,h0]; exact zero_lt_one))).mono fun _ h => h.le
  filter_upwards [hu] with y hy
  have e : atLabel y b (z-y) = event (-b) z := by simp [atLabel]
  rw [← e]
  apply H.path ha hab
  have he (s) : walk a (fun _ => v y) s = (s-a) • v y := intervalIntegral.integral_const _
  refine ⟨fun _ => v y,⟨⟨hab.le,intervalIntegrable_const,⟨‖v y‖,fun _ _ => le_rfl⟩,
    Eventually.of_forall fun _ _ => continuousAt_const⟩,?_⟩,?_⟩
  · intro s hs
    rw [he]
    simpa only [f,g,Slice.sound,atLabel,add_zero] using hy s hs
  rw [he]
  exact smul_inv_smul₀ (sub_pos.mpr hab).ne' _

theorem Slice.nested {D : Set X} (hD : past P D) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    closure (labels c D a) ⊆ labels c D b := by
  intro z hz
  obtain ⟨y,hy,hr⟩ := (mem_closure_iff_frequently.mp hz).and_eventually
    (H.nearby ha hab z) |>.exists
  exact hD _ _ hr hy

end Geometry

end TruthMines.Results.VacuumPastContinuation
