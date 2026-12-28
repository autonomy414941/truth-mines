module

public import TruthMines.Results.FiveBody.PassControl
public import TruthMines.Results.FiveBody.Propagation

/-!
# Continuation of a fast reference configuration through an entire visit

The energy and force estimates are required only while the original
two labels form a closest pair. There is no assumption that the pair
remains closest, or that the momentum direction persists.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real

variable {m : PairMass} {s : Set ℝ} {w L A F ρ t₀ : ℝ} {x y z p : ℝ → Space}

theorem fast_pass (hs : s.OrdConnected) (h₀ : t₀ ∈ s)
    (hw : 0 < w) (hρ : 0 < ρ) (hA : 0 ≤ A) (hF : 0 ≤ F) (hL : 0 < L)
    (hK : 32*A < w*L) (hK' : 32*π*F < ρ*w*L)
    (hw₀ : ‖p t₀‖ = w) (hc₀ : margin m (x t₀) (y t₀) ≤ 0)
    (hcx : ContinuousOn x s) (hcp : ContinuousOn p s)
    (hy : ∀ t ∈ s, HasDerivAt y (ρ • p t) t)
    (hspin : ∀ t ∈ s, L ≤ ‖spin (x t) (z t) + spin (y t) (p t)‖)
    (he : ∀ t ∈ s, margin m (x t) (y t) ≤ 0 →
      ‖x t‖*‖p t‖^2 ≤ A ∧ ‖x t‖*‖z t‖^2 ≤ A)
    (hf : ∀ t ∈ s, margin m (x t) (y t) ≤ 0 →
      ∃ d, HasDerivAt p d t ∧ ‖d‖ ≤ F/‖y t‖^2) :
    ∀ t ∈ s, margin m (x t) (y t) < 0 ∧ ‖p t-p t₀‖ < w/2 ∧
      L/(4*w) ≤ ‖y t‖ ∧ ‖x t‖ ≤ 4*A/w^2 := by
  let g (t : ℝ) := max (margin m (x t) (y t)) (‖p t-p t₀‖ - w/2)
  have hcy : ContinuousOn y s := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn g s := by
    exact (hcx.norm.sub (((hcy.add (hcx.const_smul m.l)).norm).inf
      (hcy.add (hcx.const_smul m.r)).norm)).sup
        ((hcp.sub continuousOn_const).norm.sub continuousOn_const)
  have hg₀ : g t₀ ≤ 0 := max_le hc₀ (by simp; linarith)
  have himp t (ht : t ∈ s) (hg : g t ≤ 0) : L/(4*w) ≤ ‖y t‖ ∧ margin m (x t) (y t) < 0 := by
    obtain ⟨hl,hr⟩ := max_le_iff.mp hg
    obtain ⟨h₁,h₂⟩ := he t ht hl
    exact fast_gap m hw hA hw₀ (sub_nonpos.mp hr) h₁ h₂ (hspin t ht) hK
  have hg : ∀ t ∈ s, g t < 0 := by
    apply propagate hs h₀ hc hg₀
    intro t ht hb
    have hi := hs.uIcc_subset h₀ ht
    have hm := segment_impulse_both (a := t₀) (b := t) hw hρ hF hL hw₀
      (fun r hr => hy r (hi hr))
      (fun r hr => hf r (hi hr) (max_le_iff.mp (hb r hr)).1)
      (fun r hr => (himp r (hi hr) (hb r hr)).1)
      (fun r hr => sub_nonpos.mp (max_le_iff.mp (hb r hr)).2)
    apply max_lt (himp t ht (hb _ right_mem_uIcc)).2
    exact sub_neg.mpr (hm.trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith))
  intro t ht
  obtain ⟨hl,hr⟩ := max_lt_iff.mp (hg t ht)
  obtain ⟨h₁,h₂⟩ := he t ht hl.le
  exact ⟨hl,sub_neg.mp hr,(himp t ht (hg t ht).le).1,
    (fast_radius hw hA (fast_momentum hw₀ (sub_neg.mp hr).le).1 h₁ h₂).1⟩

/-- Uniform duration and work bounds for arbitrary subintervals.
Neither endpoint needs to be the original observation time. -/
theorem fast_segment {a b Y : ℝ} (hab : a ≤ b) (hw : 0 < w)
    (hρ : 0 < ρ) (hL : 0 < L) (hw₀ : ‖p t₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hY : ∀ t ∈ Icc a b, ‖y t‖ ≤ Y)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (hp : ∀ t ∈ Icc a b, ‖p t - p t₀‖ ≤ w/2) :
    b - a ≤ 4*Y/(ρ*w) ∧ (∫ t in a..b, 1/‖y t‖^4) ≤ 256*π*w^2/(ρ*L^3) := by
  refine ⟨?_,segment_work hab hw hρ hL hw₀ hy hg hp⟩
  refine (pass_duration hab (show 0 < ρ*w/2 by positivity)
    (fun t ht => (projection_bound hw hw₀ (y t)).trans (hY t ht))
    (fun t ht => along_reference hw hρ hw₀ (hy t ht) (hp t ht))).trans_eq ?_
  ring

end TruthMines.FiveBody
