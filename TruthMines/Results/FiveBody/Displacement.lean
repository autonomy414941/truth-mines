module

public import TruthMines.Results.FiveBody.Tracking
public import TruthMines.Results.FiveBody.Propagation

/-!
# Displacement bounds independent of the smallest pair separation
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B a b U : ℝ} {q u : ℝ → Config ι}

namespace Regular

theorem short_motion (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) (hs : (b-a)*U ≤ d) :
    ‖q b-q a‖ ≤ 3*d := by
  have ha := left_mem_Icc.mpr hab
  have hd := (hg a ha).positive
  have hstep (t : ℝ) (ht : t ∈ Icc a b) (hu : ∀ s ∈ Icc a t, ‖q s-q a‖ ≤ 10*d) :
      ‖q t-q a‖ ≤ 3*d := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply ((h.mono hsub).tracked ht.1 hc (fun _ hz => hg _ (hsub hz)) hu i).trans
    linarith only [hs,mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 a) hc.1]
  have hg' : ContinuousOn (fun t => ‖q t-q a‖-10*d) (Icc a b) :=
    ((show ContinuousOn q (Icc a b) from fun t ht =>
      (h.position t ht).continuousAt.continuousWithinAt).sub continuousOn_const).norm.sub
        continuousOn_const
  have he := propagate ordConnected_Icc ha hg' (by simp; positivity) (by
    intro t ht hb
    rw [uIcc_of_le ht.1] at hb
    have hh := hstep t ht fun s hu => sub_nonpos.mp (hb s hu)
    linarith)
  exact hstep b (right_mem_Icc.mpr hab) fun t ht => (sub_neg.mp (he t ht)).le

private lemma iterate_motion (hc : SpeedCap m B U) (n : ℕ)
    (h : Regular m q u (Icc a b)) (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) (hn : (b-a)*U ≤ n*d) :
    ‖q b-q a‖ ≤ 3*(d+(b-a)*U) := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    have hd := (hg a (left_mem_Icc.mpr hab)).positive
    exact (h.short_motion hab hc hg (hn.trans hd.le)).trans
      (by linarith [mul_nonneg (sub_nonneg.mpr hab) hc.1])
  | succ n ih =>
    by_cases hs : (b-a)*U ≤ d
    · exact (h.short_motion hab hc hg hs).trans
        (by linarith [mul_nonneg (sub_nonneg.mpr hab) hc.1])
    have hd := (hg a (left_mem_Icc.mpr hab)).positive
    have hp : 0 < U := hc.1.lt_of_ne (by rintro rfl; simp [hd.le] at hs)
    let t := b - d/U
    have hat : a ≤ t := le_sub_iff_add_le'.mpr
      (le_sub_iff_add_le.mp ((div_le_iff₀ hp).mpr (le_of_not_ge hs)))
    have htb : t ≤ b := sub_le_self _ (by positivity)
    have he : (b-t)*U = d := by rw [show b-t = d/U by unfold t; ring,div_mul_cancel₀ _ hp.ne']
    have h₁ : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htb
    have h₂ : Icc t b ⊆ Icc a b := Icc_subset_Icc_left hat
    have h₃ := (h.mono h₂).short_motion htb hc (fun _ ht => hg _ (h₂ ht)) he.le
    rw [Nat.cast_succ] at hn
    have h₄ := ih (h.mono h₁) hat (fun _ ht => hg _ (h₁ ht)) (by linarith only [he,hn])
    linarith only [he,h₃,h₄,norm_sub_le_norm_sub_add_norm_sub (q b) (q t) (q a)]

theorem displacement (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t)) :
    ‖q b-q a‖ ≤ 3*(d+(b-a)*U) := by
  have hd := (hg a (left_mem_Icc.mpr hab)).positive
  exact iterate_motion hc _ h hab hg ((div_le_iff₀ hd).mp (Nat.le_ceil ((b-a)*U/d)))

end Regular
end TruthMines.FiveBody
