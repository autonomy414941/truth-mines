module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.FullDisk

/-!
# The two new points and coverage of the open period germ

The range contains every sufficiently small pair of unfolded
coordinates. The count of the two new points is on the closed disk.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {u : ℝ}

def Sweeps (u : ℝ) (I : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∀ᶠ w : ℂ × ℂ in 𝓝 0, GoodPeriod u w ∧
    ∃ z ∈ U, ∃ b ∈ U, I (z,b) = sheet u w.1 w.2

theorem sweeps {I F : ℂ × ℂ → ℂ × ℂ} (hu : u^2 = u+1) (hp : 1 < u) (h : Parameter I F) :
    Sweeps u I := by
  have hs : Tendsto (fun w : ℂ × ℂ => sheet u w.1 w.2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ × ℂ => sheet u w.1 w.2) := by unfold sheet folded;fun_prop
    simpa [sheet,folded] using! hc.continuousAt.tendsto (x:=0)
  have hb : ∀ᶠ p in 𝓝 0, (F p).2 ∈ U := by
    have ht : ContinuousAt (fun p => (F p).2) 0 := h.inv.continuousAt.snd
    apply ht.eventually
    exact isOpen_ball.mem_nhds (by change (F 0).2 ∈ U;rw [parameter_zero h];exact mem_ball_self one_pos)
  filter_upwards [good_period hu hp,hs.eventually (covers h),hs.eventually hb] with w hw hc hb'
  exact ⟨hw,_,hc.1,_,hb',hc.2⟩

theorem inserted_disk (hu : u^2 = u+1) (hp : 1 < u)
    {R D : ℂ × ℂ → ℂ} (e : OldChart R D) :
    let a := c (u:ℂ)
    ∃ j m ε, Normalizer a R D j m ∧ 0 < ε ∧
      ∀ᶠ r : ℂ in 𝓝[≠] 0, ∃ X Y P Q F,
        let I := inner R m (evaluation P Q)
        Charts (localAxis R j) (localNormal a R D j m) r ε X Y P Q ∧
        Agrees a r R D X Y I ∧ Parameter I F ∧ Sweeps u I ∧
        BranchPair u I F ∧ ∀ᶠ b in 𝓝[≠] 0, FullPair u I b := by
  obtain ⟨j,m,ε,n,hε,h⟩ := moving_periods hu hp e
  refine ⟨j,m,ε,n,hε,?_⟩
  filter_upwards [h,central_disk (ε:=ε) e n (slope_ne hu hp)] with r hr hc
  obtain ⟨X,Y,P,Q,F,he,hg,hF,hb⟩ := hr
  exact ⟨X,Y,P,Q,F,he,hg,hF,sweeps hu hp hF,hb,full_pair hF (hc he) hb⟩

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
