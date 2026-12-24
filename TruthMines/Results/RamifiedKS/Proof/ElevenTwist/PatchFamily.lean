module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Patches

/-!
# The two-parameter sphere with simultaneous gluing on a finite disk system
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

variable {ι : Type} [Fintype ι] {h g : Germ ι} {H G : Ends ι} {r : ℂ}
  {N : Loops ι →L[ℂ] Loops ι} {c : ι → ℂ}
variable {ε : ℝ}

theorem make_patches (hr : r ≠ 0) (hε : 0 < ε) (hs : ‖r‖ < ε)
    (d : Decomposition c r N) (a : Axes h g H G r) :
    ∃ X Y P Q, Patches c h g r ε X Y P Q := by
  obtain ⟨u,hu,h₀,he⟩ := two_modes a c N hr
  have hf (i : ι) := ((atIndex i).analyticAt _).comp hu
  have ht (i : ι) : Tendsto (atIndex i ∘ u) (𝓝 0) (𝓝 (ringPoint r,0)) := by
    have hi := (hf i).continuousAt.tendsto
    rw [Function.comp_apply,h₀] at hi
    exact hi
  refine ⟨fun i b => polar ((u b).1 i), fun i b => polar ((u b).1 i*(u b).2 i),
    inside H u,inside G u,
    fun i => (polar.analyticAt _).comp (analyticAt_fst.comp (hf i)),
    fun i => (polar.analyticAt _).comp
      ((analyticAt_fst.comp (hf i)).mul (analyticAt_snd.comp (hf i))),
    analytic_inside (fun i => (a i).left.1) hu h₀,
    analytic_inside (fun i => (a i).right.1) hu h₀,?_,?_,?_,?_,motion_inside a hu h₀ he,?_⟩
  · intro i
    rw [h₀]
    exact polar_ring _
  · intro i
    simp [h₀]
  · intro i
    unfold inside assemble
    rw [h₀]
    change regular (H i (ringPoint r,0)) = _
    rw [(a i).zero₁,regular_ring]
  · intro i
    unfold inside assemble
    rw [h₀]
    change regular (G i (ringPoint r,0)) = _
    rw [(a i).zero₂,map_zero]
  · refine eventually_all.mpr fun i => ?_
    filter_upwards [he,(ht i).eventually (small_product hr hε hs),
      (ht i).eventually (a i).left.2,(ht i).eventually (a i).right.2] with b hb hv hH hG k
    obtain ⟨hn,hs',hy⟩ := hv k
    obtain ⟨et,ed,ep,eq⟩ := all_values d hb i k
    change ev L k ((u b).1 i) ≠ 0 at hn
    dsimp only [inside]
    rw [← et,← ed,mul_div_cancel_left₀ _ hn,← ep,← eq]
    exact ⟨hn,hs',hy,hH k,hG k⟩

theorem patch_family (hc : Function.Injective c) (e : ∀ i, Normalized (h i) (g i))
    (hε : 0 < ε) : ∀ᶠ r : ℂ in 𝓝[≠] 0, ∃ X Y P Q, Patches c h g r ε X Y P Q := by
  obtain ⟨H,G,ha⟩ := axes e
  filter_upwards [decomposition hc,self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hε)] with r hd hr hb hs
  obtain ⟨N,d⟩ := hd
  exact make_patches hr hε (mem_ball_zero_iff.mp hs) d hb

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
