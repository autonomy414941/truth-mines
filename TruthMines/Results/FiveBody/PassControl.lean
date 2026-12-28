module

public import TruthMines.Results.FiveBody.PassGeometry
public import TruthMines.Results.FiveBody.Impulse

/-!
# Momentum control on a fast segment
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace Real

variable {a b L w ρ F : ℝ} {p₀ : Space} {y p : ℝ → Space}

lemma along_reference (hw : 0 < w) (hρ : 0 < ρ) (h₀ : ‖p₀‖ = w)
    {t : ℝ} (hy : HasDerivAt y (ρ • p t) t) (h : ‖p t - p₀‖ ≤ w/2) :
    ∃ d, HasDerivAt (fun u => ⟪normalize p₀,y u⟫) d t ∧ ρ*w/2 ≤ d := by
  refine ⟨_,(hasDerivAt_const t (normalize p₀)).inner ℝ hy,?_⟩
  rw [inner_zero_left, add_zero]
  exact fast_projection hw hρ h₀ h

lemma projection_bound (hw : 0 < w) (h₀ : ‖p₀‖ = w) (z : Space) :
    |⟪normalize p₀,z⟫| ≤ ‖z‖ :=
  inner_bound (norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (by rwa [h₀]))) z

lemma segment_impulse (hab : a ≤ b) (hw : 0 < w) (hρ : 0 < ρ) (hF : 0 ≤ F)
    (hL : 0 < L) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hp : ∀ t ∈ Icc a b, ∃ d, HasDerivAt p d t ∧ ‖d‖ ≤ F/‖y t‖^2)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (h : ∀ t ∈ Icc a b, ‖p t - p₀‖ ≤ w/2) :
    ‖p b - p a‖ ≤ 16*π*F/(ρ*L) := by
  have hc : ContinuousOn (fun t => ‖y t‖) (Icc a b) :=
    fun t ht => (hy t ht).continuousAt.norm.continuousWithinAt
  have hn : ∀ t ∈ Icc a b, ‖y t‖^2 ≠ 0 :=
    fun t ht => pow_ne_zero _ (lt_of_lt_of_le (by positivity) (hg t ht)).ne'
  have he : ‖p b - p a‖ ≤ ∫ t in a..b, F*(1/‖y t‖^2) := by
    refine change_le_integral hab
      (continuousOn_const.mul (continuousOn_const.div (hc.pow 2) hn)) ?_
    intro t ht
    simpa only [mul_one_div] using hp t ht
  rw [intervalIntegral.integral_const_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (impulse_integral hab
    (by positivity) (show 0 < ρ*w/2 by positivity) hc hg
    (fun t _ => projection_bound hw h₀ (y t))
    (fun t ht => along_reference hw hρ h₀ (hy t ht) (h t ht))) hF).trans_eq ?_)
  field_simp
  ring

lemma segment_impulse_both (hw : 0 < w) (hρ : 0 < ρ) (hF : 0 ≤ F)
    (hL : 0 < L) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ uIcc a b, HasDerivAt y (ρ • p t) t)
    (hp : ∀ t ∈ uIcc a b, ∃ d, HasDerivAt p d t ∧ ‖d‖ ≤ F/‖y t‖^2)
    (hg : ∀ t ∈ uIcc a b, L/(4*w) ≤ ‖y t‖)
    (h : ∀ t ∈ uIcc a b, ‖p t - p₀‖ ≤ w/2) :
    ‖p b - p a‖ ≤ 16*π*F/(ρ*L) := by
  rcases le_total a b with hab|hab
  · rw [uIcc_of_le hab] at hy hp hg h
    exact segment_impulse hab hw hρ hF hL h₀ hy hp hg h
  · rw [uIcc_of_ge hab] at hy hp hg h
    rw [norm_sub_rev]
    exact segment_impulse hab hw hρ hF hL h₀ hy hp hg h

lemma segment_work (hab : a ≤ b) (hw : 0 < w) (hρ : 0 < ρ)
    (hL : 0 < L) (h₀ : ‖p₀‖ = w)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (ρ • p t) t)
    (hg : ∀ t ∈ Icc a b, L/(4*w) ≤ ‖y t‖)
    (h : ∀ t ∈ Icc a b, ‖p t - p₀‖ ≤ w/2) :
    (∫ t in a..b, 1/‖y t‖^4) ≤ 256*π*w^2/(ρ*L^3) := by
  have hc : ContinuousOn (fun t => ‖y t‖) (Icc a b) :=
    fun t ht => (hy t ht).continuousAt.norm.continuousWithinAt
  refine (pass_work_integral hab (by positivity) (show 0 < ρ*w/2 by positivity) hc hg
    (fun t _ => projection_bound hw h₀ (y t))
    (fun t ht => along_reference hw hρ h₀ (hy t ht) (h t ht))).trans_eq ?_
  field_simp
  ring

end TruthMines.FiveBody
