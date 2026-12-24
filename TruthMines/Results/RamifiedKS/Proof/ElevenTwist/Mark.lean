module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Outer

/-!
# All finite marks on the exterior disk are simple

Each fixed nonzero base value has just one preimage. This uses
compactness of the closed disk after solving for the local zero.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {r a : ℂ} {X : ℂ → A}

def Mark (T : ℂ × ℂ → ℂ) (a x : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = x ∧
  ∀ᶠ b in 𝓝 0, g b ∈ ball (0:ℂ) (1/4) ∧ g b ≠ 0 ∧ T (g b,b) = a⁻¹ ∧
    deriv (fun z => T (z,b)) (g b) ≠ 0 ∧
    ∀ z ∈ closedBall (0:ℂ) 1, T (z,b) = a⁻¹ → z = g b

theorem simple_moves {T : ℂ × ℂ → ℂ} {x : ℂ} (ht : AnalyticAt ℂ T (x,0))
    (hd : deriv (fun z => T (z,0)) x ≠ 0) :
    ∀ᶠ p in 𝓝 (x,(0:ℂ)), deriv (fun z => T (z,p.2)) p.1 ≠ 0 := by
  let j := ContinuousLinearMap.apply ℂ ℂ ((1,0):ℂ × ℂ)
  have he : ∀ p : ℂ × ℂ, AnalyticAt ℂ T p →
      deriv (fun z => T (z,p.2)) p.1 = j (fderiv ℂ T p) := by
    rintro ⟨s,t⟩ h
    have hh := (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
    exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt s hh).deriv
  have hn : j (fderiv ℂ T (x,0)) ≠ 0 := by rw [← he _ ht];exact hd
  filter_upwards [ht.eventually_analyticAt,
    ((j.analyticAt _).comp ht.fderiv).continuousAt.eventually_ne hn] with p hp hh
  rwa [he p hp]

theorem move_mark {T : ℂ × ℂ → ℂ} {x : ℂ} (hx : x ∈ ball (0:ℂ) (1/4)) (hn : x ≠ 0)
    (ht : AnalyticAt ℂ T (x,0)) (hd : deriv (fun z => T (z,0)) x ≠ 0)
    (hc : ∀ z : D, ContinuousAt (fun w : ℂ × D => T (w.2.val,w.1)) (0,z))
    (he : ∀ z, T (z,0) = a⁻¹ ↔ z = x) : Mark T a x := by
  obtain ⟨g,hg,h₀,h₁,h₂⟩ := solve_first ht hd
  rw [(he x).mpr rfl] at h₁ h₂
  have ht' : Tendsto g (𝓝 0) (𝓝 x) := by simpa only [h₀] using hg.continuousAt.tendsto
  have hs : ∀ᶠ b in 𝓝 0, ∀ z : D, T (z.val,b) = a⁻¹ → z.val = g b := by
    apply on_closed
    intro z
    by_cases hz : z.val = x
    · have hj : ContinuousAt (fun w : ℂ × D => (w.2.val,w.1)) (0,z) := by fun_prop
      rw [← hz] at h₂
      exact hj.eventually h₂
    · have he' : T (z.val,0) - a⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (fun h => hz ((he _).mp h))
      exact ((hc z).sub continuousAt_const).eventually_ne he' |>.mono
        fun p hp h => (hp (sub_eq_zero.mpr h)).elim
  have hk := (ht'.prodMk_nhds tendsto_id).eventually (simple_moves ht hd)
  refine ⟨g,hg,h₀,?_⟩
  filter_upwards [hs,ht'.eventually (isOpen_ball.mem_nhds hx),h₁,hk,
    hg.continuousAt.eventually_ne (by rwa [h₀] : g 0 ≠ 0)] with b hb hg' he' hd' hn'
  exact ⟨hg',hn',he',hd',fun z hz => hb ⟨z,hz⟩⟩

def initial (r a : ℂ) := a⁻¹*(r/4)

theorem marked (hr : r ≠ 0) (ha : a ≠ 0) (hs : initial r a ∈ ball (0:ℂ) (1/4))
    (hx : AnalyticAt ℂ X 0) (h : X 0 = 0) :
    Mark (reciprocal r X) a (initial r a) := by
  have hn : r/4 ≠ 0 := div_ne_zero hr (by norm_num)
  have h₀ (z : ℂ) : reciprocal r X (z,0) = z/(r/4) := by
    rw [reciprocal,numerator_zero h]
  apply move_mark hs (mul_ne_zero (inv_ne_zero ha) hn)
  · exact analyticAt_fst.div (numerator_analytic r hx (ball_subset_ball (by norm_num) hs)) (by rw [numerator_zero h];exact hn)
  · simp only [h₀]
    rw [((hasDerivAt_id' (initial r a)).div_const _).deriv]
    exact div_ne_zero one_ne_zero hn
  · intro z
    exact (continuous_subtype_val.comp continuous_snd).continuousAt.div (numerator_cont hx r z)
      (by dsimp;rw [numerator_zero h];exact hn)
  · intro z
    rw [h₀,div_eq_iff hn];rfl

theorem small_initial (a : ℂ) : ∀ᶠ r in 𝓝 (0:ℂ), initial r a ∈ ball (0:ℂ) (1/4) := by
  have ht : Continuous (fun r => initial r a) := by unfold initial;fun_prop
  exact (ht.continuousAt (x:=0)).eventually (isOpen_ball.mem_nhds
    (by simp [initial]))

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
