module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SmallSeam

/-!
# Moving spheres in the two coordinate charts

The matching holds on the full compact annulus. The last coordinate
of the interior has nonzero parameter derivative even at its center.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

structure Charts (h g : ℂ × ℂ → ℂ) (r : ℂ) (ε : ℝ) (X Y P Q : ℂ → A) : Prop where
  hX : AnalyticAt ℂ X 0
  hY : AnalyticAt ℂ Y 0
  hP : AnalyticAt ℂ P 0
  hQ : AnalyticAt ℂ Q 0
  initX : X 0 = 0
  initY : Y 0 = 0
  initP : P 0 = r • Z
  initQ : Q 0 = 0
  tangent : HasDerivAt Q 1 0
  seam : ∀ᶠ b in 𝓝 0, ∀ k : Band,
    let t := outerT r (X b) k
    let y := outerD b (Y b) k / t
    t ≠ 0 ∧ ‖t‖ < ε ∧ ‖y‖ < ε ∧
    (P b).val (left k) = h (t,y) ∧ (Q b).val (left k) = g (t,y)

variable {h g : ℂ × ℂ → ℂ} {H G : L × L → L} {r : ℂ} {ε : ℝ}

theorem make_charts (hr : r ≠ 0) (hε : 0 < ε) (hs : ‖r‖ < ε)
    (a : Axis h g H G (ringPoint r)) :
    ∃ X Y P Q, Charts h g r ε X Y P Q := by
  obtain ⟨u,hu,hu₀,he⟩ := solution hr a
  have hh := a.left.1
  have hg := a.right.1
  rw [← hu₀] at hh hg
  have hf := analyticAt_fst.comp hu
  have hd := hf.mul (analyticAt_snd.comp hu)
  have hder := (tangent_solution a hu hu₀ he).1
  have hreg : regular 1 = 1 := by rw [← inc_one,reg_inc]
  refine ⟨fun b => polar (u b).1, fun b => polar ((u b).1*(u b).2),
    regular ∘ H ∘ u, regular ∘ G ∘ u,
    (polar.analyticAt _).comp hf,(polar.analyticAt _).comp hd,
    (regular.analyticAt _).comp (hh.comp hu),(regular.analyticAt _).comp (hg.comp hu),
    by rw [hu₀];exact polar_ring r, by simp [hu₀],
    by simp [hu₀,a.zero₁,regular_ring],by simp [hu₀,a.zero₂],?_,?_⟩
  · simpa only [hreg] using regular.hasFDerivAt.comp_hasDerivAt (0:ℂ) hder
  · have ht : Tendsto u (𝓝 0) (𝓝 (ringPoint r,0)) := hu₀ ▸ hu.continuousAt.tendsto
    filter_upwards [he,ht.eventually (small_product hr hε hs),
      ht.eventually a.left.2,ht.eventually a.right.2] with b hb hv hH hG k
    obtain ⟨hn,hs',hy⟩ := hv k
    obtain ⟨et,ed,ep,eq⟩ := matching_values hb k
    dsimp only [Function.comp_apply]
    rw [← et,← ed,mul_div_cancel_left₀ _ hn,← ep,← eq,hH k,hG k]
    exact ⟨hn,hs',hy,rfl,rfl⟩

theorem chart_family (e : Normalized h g) (hε : 0 < ε) :
    ∀ᶠ r : ℂ in 𝓝[≠] 0, ∃ X Y P Q, Charts h g r ε X Y P Q := by
  obtain ⟨H,G,ha⟩ := center_loops e
  have ht : Tendsto ringPoint (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.continuousAt.tendsto (x:=(0:ℂ))).smul
      (tendsto_const_nhds (x:=positiveCoord))
  filter_upwards [self_mem_nhdsWithin,(ht.eventually ha).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hε)] with r hr hb hs
  exact make_charts hr hε (mem_ball_zero_iff.mp hs) hb

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
