module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SimultaneousSplitting

/-!
# Open sets of tangents with all four new and all old points simple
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

variable {ι : Type} [Fintype ι] {h g : Germ ι} {r : ℂ} {c : ι → ℂ} {ε : ℝ}
  {X Y P Q : Pieces ι} {a t : ℂ} {R T : ℂ × ℂ → ℂ} {m n : ℂ → ℂ}

def SimpleAt (P : Pieces ι) (b : Params) : Prop :=
  ∀ i, Single (extend (P i b).val)

def PointSlope (P Q : Params → A) (p : Frame) : Prop :=
  p.1 ∈ coreDisk ∧ speed P p ≠ 0 ∧
    HasDerivAt (extend (P p.2).val) (speed P p) p.1 ∧
    HasDerivAt (extend (Q p.2).val) (speed Q p) p.1

def Sweep (P Q : Params → A) (V : Set Params) : Prop :=
  (_root_.interior (tangentMap P Q '' {p | PointSlope P Q p ∧ p.2 ∈ V})).Nonempty

theorem Patches.sweep (u : Patches c h g r ε X Y P Q) (hr : r ≠ 0)
    (i j k : ι) (hne : c i ≠ c j) (hi : Opens (c i) a R m (P i) (Q i))
    (hj : Opens (c j) t T n (P j) (Q j)) (V : Set Params) (hv : V ∈ 𝓝 0) :
    Sweep (P k) (Q k) {b | b ∈ V ∧ SimpleAt P b ∧
      Branches (branchEquation a R m (P i) (Q i) b) ∧
      Branches (branchEquation t T n (P j) (Q j) b)} := by
  have hs : ∀ᶠ b in 𝓝 0, SimpleAt P b :=
    eventually_all.mpr fun l => old_root hr (u.hP l) (u.initP l)
  have ht : ∀ᶠ p in 𝓝 0, PointSlope (P k) (Q k) p ∧
      ∀ s ∈ 𝓝 p, tangentMap (P k) (Q k) '' s ∈ 𝓝 (tangentMap (P k) (Q k) p) := by
    have hp : ∀ᶠ p : Frame in 𝓝 0, p.1 ∈ coreDisk :=
      continuous_fst.continuousAt.eventually (ball_mem_nhds _ (by norm_num))
    filter_upwards [hp,(u.variation k).open_tangents hr] with p hz he
    exact ⟨⟨hz,he.1,he.2.1,he.2.2.1⟩,he.2.2.2⟩
  have hb : Tendsto (fun b : Params => ((0:ℂ),b)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hw := hb.eventually (eventually_eventually_nhds.mpr ht)
  obtain ⟨b,⟨hh,hb'⟩,h₁⟩ := paired_open hi hj hne _
    (inter_mem hw (eventually_eventually_nhds.mpr (Eventually.and hv hs)))
  refine ⟨_,mem_interior_iff_mem_nhds.mpr (hh.self_of_nhds.2 _ ?_)⟩
  have hf : Tendsto (fun p : Frame => p.2) (𝓝 (0,b)) (𝓝 b) :=
    continuous_snd.continuousAt.tendsto
  filter_upwards [hh,hf.eventually hb',hf.eventually h₁] with p hp h' h''
  exact ⟨hp.1,h'.1,h'.2,h''⟩

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
