module

public import TruthMines.Results.HyperDeck.Kernels

/-!
# Approximation on the unit circle
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open Finset Real

variable {B a q : ℝ} {w z u v : ℂ}

variable {f : ℂ → ℂ}

lemma remainder (ha : 0 < a) (ha' : a < 1) (hq : 0 < q)
    (hd : q*(1-a) ≤ ‖w-u‖) (hz : ‖z‖ ≤ B) (hv : ‖v‖ = a) (K : ℕ) :
    q*‖z*v^K/(w-u)‖ ≤ B*a^K/(1-a) := by
  rw [norm_div,norm_mul,norm_pow,hv,← mul_div_assoc]
  have hb := (norm_nonneg _).trans hz
  have hp := sub_pos.mpr ha'
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ a^K)) hq.le)
      (by positivity : 0 < q*(1-a)) hd).trans_eq ?_
  field_simp

lemma outer_small (K : ℕ) (hf : Smooth f) (ha : 0 < a) (ha' : a < 1)
    (hb : ∀ w, ‖w‖ = a⁻¹ → ‖f w‖ ≤ B) (hu : ‖u‖ = 1) :
    ‖contour a⁻¹ (cauchy f u) -
      ∑ i ∈ range K, u^i * contour a⁻¹ (fun w => f w*(w⁻¹)^(i+1))‖ ≤ B*a^K/(1-a) := by
  have hq := inv_pos.mpr ha
  have ht := (one_lt_inv₀ ha).mpr ha'
  refine truncate hq (hf.cauchy hu hq ht.ne') ?_ ?_
  · intro i _
    refine (hf.on_circle hq).mul ((continuousOn_id.inv₀ ?_).pow _)
    intro w hw
    exact norm_pos_iff.mp (hq.trans_eq (mem_sphere_zero_iff_norm.mp hw).symm)
  intro w hw
  have hw' := norm_pos_iff.mp (hq.trans_eq hw.symm)
  have he : a⁻¹*(1-a) ≤ ‖w-u‖ :=
    le_trans (by rw [hw,hu,mul_sub,mul_one,inv_mul_cancel₀ ha.ne']) (norm_sub_norm_le w u)
  have hn := sub_ne_zero.mp (norm_pos_iff.mp ((mul_pos hq (sub_pos.mpr ha')).trans_le he))
  rw [outer_expansion K _ hw' hn]
  exact remainder ha ha' hq he (hb w hw) (by rw [norm_mul,hu,norm_inv,hw,inv_inv,one_mul]) K

lemma inner_small (K : ℕ) (hf : Smooth f) (ha : 0 < a) (ha' : a < 1)
    (hb : ∀ w, ‖w‖ = a → ‖f w‖ ≤ B) (hu : ‖u‖ = 1) :
    ‖contour a (cauchy f u) -
      ∑ i ∈ range K, (u⁻¹)^(i+1) * contour a (fun w => -(f w*w^i))‖ ≤ B*a^K/(1-a) := by
  refine truncate ha (hf.cauchy hu ha ha'.ne) ?_ ?_
  · intro i _
    exact ((hf.on_circle ha).mul (continuousOn_id.pow _)).neg
  intro w hw
  have hu' := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have he : a*(1-a) ≤ ‖w-u‖ := by
    rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le u w)
    rw [hw,hu]
    exact mul_le_of_le_one_left (sub_nonneg.mpr ha'.le) ha'.le
  have hn := sub_ne_zero.mp (norm_pos_iff.mp ((mul_pos ha (sub_pos.mpr ha')).trans_le he))
  rw [inner_expansion K _ hu' hn]
  exact remainder ha ha' ha he (hb w hw) (by rw [norm_mul,hw,norm_inv,hu,inv_one,mul_one]) K

lemma series (K : ℕ) (hf : Smooth f) (ha : 0 < a) (ha' : a < 1)
    (hb : ∀ w, ‖w‖ = a ∨ ‖w‖ = a⁻¹ → ‖f w‖ ≤ B) :
    ∃ c e : ℕ → ℂ, ∀ u : ℂ, ‖u‖ = 1 →
      ‖f u - ((∑ i ∈ range K, u^i*c i) - ∑ i ∈ range K, (u⁻¹)^(i+1)*e i)‖ ≤
        2*(B*a^K/(1-a)) := by
  refine ⟨fun i => contour a⁻¹ (fun w => f w*(w⁻¹)^(i+1)),
    fun i => contour a (fun w => -(f w*w^i)),fun u hu => ?_⟩
  have h := norm_sub_le_of_le (outer_small K hf ha ha' (fun w hw => hb w (.inr hw)) hu)
    (inner_small K hf ha ha' (fun w hw => hb w (.inl hw)) hu)
  rw [sub_sub_sub_comm,← annulus hf hu ha ha' ((one_lt_inv₀ ha).mpr ha'),← two_mul] at h
  exact h

end

end TruthMines.Results.HyperDeck
