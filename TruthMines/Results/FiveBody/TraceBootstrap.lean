module

public import TruthMines.Results.FiveBody.HardEnergy
public import TruthMines.Results.FiveBody.Propagation

/-!
# Continuation of the hard binary and outward messenger

Trace time increases backwards from the slab. The interval ends on
the first exterior event or at the original initial data. The choice
of the endpoint is independent of the two conditions proved here.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

variable {X : System} {m : Masses} {d D δ E T τ : ℝ} {e : Space}

lemma energyRate_nonneg (m : Masses) (hd : 0 < d) : 0 ≤ energyRate m d := by
  have := m.pair.μ_pos
  have := m.pair.total_pos
  have := m.total_pos
  unfold energyRate
  positivity

lemma trace_stable (ht : τ ∈ Icc 0 T) (hn : ∀ t ∈ Icc 0 τ, X.Newton m t)
    (hx : ∀ t ∈ Icc 0 τ, X.x.q t ≠ 0) (ha : ∀ t ∈ Icc 0 τ, X.Apart m D δ t)
    (hd : 0 < d) (hD : d ≤ D) (hE : 0 < E)
    (h₁ : m.pair.a*m.pair.b/E ≤ d/2) (h₂ : m.pair.a*m.pair.b/E ≤ 1)
    (hsize : T * energyRate m d < E)
    (he : ‖e‖ = 1) (hq : d < ⟪e,(X.y m).q 0⟫)
    (hu : T * (8*m.total/d^2) ≤ ⟪e,(X.y m).u 0⟫) (hb : X.energy m 0 ≤ -(2*E)) :
    ∀ t ∈ Icc 0 τ, X.energy m t < -E ∧ d < ‖(X.y m).q t‖ ∧ ‖X.x.q t‖ ≤ d/2 := by
  let g (t : ℝ) := max (X.energy m t + E) (d - ‖(X.y m).q t‖)
  have hc₁ : ContinuousOn (X.energy m) (Icc 0 τ) :=
    fun t h => ((hn t h).energy_deriv (hx t h)).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn (X.y m).q (Icc 0 τ) :=
    fun t h => (hn t h).relative.continuous.continuousWithinAt
  have hc : ContinuousOn g (Icc 0 τ) :=
    (hc₁.add continuousOn_const).sup (continuousOn_const.sub hc₂.norm)
  have h₀ : g 0 ≤ 0 := max_le (by linarith)
    (sub_nonpos.mpr (hq.le.trans ((le_abs_self _).trans (inner_bound he _))))
  have hweak t (h : g t ≤ 0) : X.energy m t ≤ -E ∧ d ≤ ‖(X.y m).q t‖ ∧
      ‖X.x.q t‖ ≤ m.pair.a*m.pair.b/E := by
    obtain ⟨hl,hr⟩ := max_le_iff.mp h
    have hu' : X.energy m t ≤ -E := by linarith
    exact ⟨hu',sub_nonpos.mp hr,m.pair.radius_of_binding hE hu'⟩
  have hg : ∀ t ∈ Icc 0 τ, g t < 0 := by
    apply propagate ordConnected_Icc (left_mem_Icc.mpr ht.1) hc h₀
    intro t hts ht'
    rw [uIcc_of_le hts.1] at ht'
    have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc_right hts.2
    have htt : t ∈ Icc 0 T := ⟨hts.1,hts.2.trans ht.2⟩
    refine max_lt ?_ (sub_neg.mpr ?_)
    · have hctrl : ‖X.energy m t - X.energy m 0‖ ≤ (t-0)*energyRate m d := by
        apply change_le_const hts.1
        intro s hs
        obtain ⟨h₃,h₄,h₅⟩ := hweak s (ht' s hs)
        exact (ha s (hsub hs)).energy_rate (hn s (hsub hs)) (hx s (hsub hs)) hd hD
          (h₅.trans h₁) (h₅.trans h₂) h₄ (h₃.trans (neg_nonpos.mpr hE.le))
      rw [Real.norm_eq_abs, sub_zero t] at hctrl
      linarith [(abs_le.mp hctrl).2, mul_le_mul_of_nonneg_right htt.2 (energyRate_nonneg m hd)]
    · have hm := m.total_pos
      apply hq.trans_le (Motion.outward he (by positivity) htt hu ?_)
      intro s hs
      obtain ⟨_,h₄,h₅⟩ := hweak s (ht' s hs)
      exact (ha s (hsub hs)).relative (hn s (hsub hs)) hd hD (h₅.trans h₁) h₄
  intro t h
  obtain ⟨hl,hr⟩ := max_lt_iff.mp (hg t h)
  exact ⟨by linarith,sub_neg.mp hr, (hweak t (hg t h).le).2.2.trans h₁⟩

end System
end TruthMines.FiveBody
