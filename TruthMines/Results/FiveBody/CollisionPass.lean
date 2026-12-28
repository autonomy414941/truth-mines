module

public import TruthMines.Results.FiveBody.CollisionCover
public import TruthMines.Results.FiveBody.WorkSelection

/-!
# Occupation of a shell on the way to a collision
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma shell_duration {a b K r : ℝ} {x : ℝ → Space} (hab : a ≤ b) (hk : 0 < K) (hr : 0 < r)
    (ha : ‖x a‖ = 2*r^2) (hb : ‖x b‖ = r^2)
    (h : ∀ t ∈ Icc a b, ∃ v, HasDerivAt x v t ∧ ‖v‖^2 * r^2 ≤ K^2) :
    r^3/K ≤ b-a := by
  have he : ‖x b-x a‖ ≤ (b-a)*(K/r) := by
    apply change_le_const hab
    intro t ht
    obtain ⟨v,hv,hu⟩ := h t ht
    refine ⟨v,hv,le_of_sq_le_sq ?_ (by positivity)⟩
    rwa [div_pow,le_div_iff₀ (by positivity)]
  have hh := norm_le_norm_sub_add (x a) (x b)
  rw [ha,hb,norm_sub_rev] at hh
  field_simp at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hh hr.le]

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B U D K r T : ℝ} {q u : ℝ → Config ι} {i j : ι}

def dwell (hm : ∀ i, 0 < m i) (K r : ℝ) :=
  (collisionCover hm K (2*r^2)).indicator (fun _ => (1 : ENNReal))

theorem Regular.collision_pass (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T)
    (hg : ∀ t ∈ Icc 0 T, Guard hm d B (q t) (u t)) (hu : SpeedCap m B U)
    (hD : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ D) (hf : Fit hm d B U D K) (e : Fin 5 ≃ ι)
    (hij : i ≠ j) (hr : 0 < r) (hd : 2*r^2 ≤ d) (h₀ : 2*r^2 ≤ ‖q 0 j-q 0 i‖)
    (ht : ‖q T j-q T i‖ ≤ r^2) :
    ENNReal.ofReal (r^3/K) ≤ ∫⁻ t in Icc 0 T, dwell hm K r (q t,u t) := by
  let x (t : ℝ) := q t j-q t i
  have hc : ContinuousOn (fun t => ‖x t‖) (Icc 0 T) :=
    ((h.position_cont j).sub (h.position_cont i)).norm
  obtain ⟨b,hb,hb',hlo⟩ := first_descent hT hc (by linarith [sq_nonneg r] : r^2 ≤ ‖x 0‖) ht
  have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  obtain ⟨a,ha,ha',hhi⟩ := last_descent hb.1 (hc.mono hsub) h₀
    (by linarith [sq_nonneg r] : ‖x b‖ ≤ 2*r^2)
  have hu' : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.1
  have hs : Icc a b ⊆ Icc 0 T := hu'.trans hsub
  have hcell t (hz : t ∈ Icc a b) :=
    (hg t (hs hz)).collision hu (hD t (hs hz)) hf e hij (hhi t hz) hd
  have hel : r^3/K ≤ b-a := by
    apply shell_duration ha.2 (by linarith [hf.size]) hr ha' hb'
    intro t hz
    refine ⟨u t j-u t i,(hasDerivAt_pi.mp (h.position t (hs hz)) j).sub
      (hasDerivAt_pi.mp (h.position t (hs hz)) i),?_⟩
    exact (mul_le_mul_of_nonneg_left (hlo t (hu' hz)) (sq_nonneg _)).trans (hcell t hz).2
  refine le_trans (b := ∫⁻ _t in Icc a b, (1 : ENNReal)) ?_ ?_
  · rw [setLIntegral_const,one_mul,Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal hel
  · refine (setLIntegral_mono' measurableSet_Icc ?_).trans (lintegral_mono_set hs)
    intro t hz
    rw [dwell,indicator_of_mem (hcell t hz).1]

end TruthMines.FiveBody
