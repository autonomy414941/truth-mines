module

public import TruthMines.Results.FiveBody.Excursion
public import TruthMines.Results.FiveBody.Grouping

/-!
# Tracking a fixed partner through a short piece of trajectory
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B a b U : ℝ} {q u : ℝ → Config ι}

def SpeedCap (m : ι → ℝ) (B U : ℝ) : Prop :=
  0 ≤ U ∧ ∀ i, 2*allowance ι B ≤ m i * U^2

lemma SpeedCap.single (hc : SpeedCap m B U) {x y : Config ι} (h : Guard hm d B x y)
    (i : ι) (hi : ∀ j, i ≠ j → d ≤ ‖x j-x i‖) : ‖y i‖ ≤ U := by
  apply le_of_sq_le_sq _ hc.1
  apply le_of_mul_le_mul_left _ (hm i)
  have he := h.free_speed hi
  linarith only [he,hc.2 i,mul_nonneg (hm i).le (sq_nonneg ‖y i‖)]

lemma SpeedCap.group (hc : SpeedCap m B U) {x y : Config ι} (h : Guard hm d B x y)
    (i j : ι) (hij : i ≠ j) (hi : ‖x j-x i‖ < 42*d) :
    ‖(massesAt hm i j).center (y i) (y j)‖ ≤ U := by
  apply le_of_sq_le_sq _ hc.1
  apply le_of_mul_le_mul_left _ (massesAt hm i j).total_pos
  have he := h.pair_speed hij hi
  have ht : m i*U^2 ≤ (massesAt hm i j).total*U^2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hm j).le) (sq_nonneg _)
  linarith only [he,ht,hc.2 i]

lemma partner_near (hd : 0 < d) (ht : ∀ t ∈ Icc a b, ‖q t-q a‖ ≤ 10*d)
    {i j : ι} {s : ℝ} (hs : s ∈ Icc a b) (h : ‖q s j-q s i‖ ≤ d) :
    ∀ t ∈ Icc a b, ‖q t j-q t i‖ < 42*d := by
  intro t hu
  have he (k : ι) : ‖q t k - q s k‖ ≤ 20*d := by
    have h₁ : ‖q t k - q a k‖ ≤ 10*d := (norm_le_pi_norm _ k).trans (ht t hu)
    have h₂ : ‖q s k - q a k‖ ≤ 10*d := (norm_le_pi_norm _ k).trans (ht s hs)
    rw [norm_sub_rev] at h₂
    linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (q t k) (q a k) (q s k)]
  have hi := he i
  rw [norm_sub_rev] at hi
  linarith only [hi,he j,h,hd,norm_sub_le_norm_sub_add_norm_sub (q t j) (q s j) (q t i),
    norm_sub_le_norm_sub_add_norm_sub (q s j) (q s i) (q t i)]

lemma Regular.tracked (h : Regular m q u (Icc a b)) (hab : a ≤ b) (hc : SpeedCap m B U)
    (hg : ∀ t ∈ Icc a b, Guard hm d B (q t) (u t))
    (ht : ∀ t ∈ Icc a b, ‖q t-q a‖ ≤ 10*d) (i : ι) :
    ‖q b i-q a i‖ ≤ 2*d + (b-a)*U := by
  have hd := (hg a (left_mem_Icc.mpr hab)).positive
  have hx (k : ι) : ContinuousOn (fun t => q t k) (Icc a b) :=
    fun t hu => (hasDerivAt_pi.mp (h.position t hu) k).continuousAt.continuousWithinAt
  by_cases hn : ∀ t ∈ Icc a b, ∀ j, i ≠ j → d ≤ ‖q t j-q t i‖
  · have he := change_le_const hab (f := fun t => q t i) (C := U) fun t hu =>
      ⟨_,hasDerivAt_pi.mp (h.position t hu) i,hc.single (hg t hu) i (hn t hu)⟩
    exact he.trans (le_add_of_nonneg_left (by positivity))
  push Not at hn
  obtain ⟨s,hs,j,hij,hn⟩ := hn
  have hp := partner_near hd ht hs hn.le
  let p := massesAt hm i j
  let K := {t | t ∈ Icc a b ∧ ‖q t j-q t i‖ ≤ d}
  apply excursion hab hd.le (hx i) (K := K) (y := fun t => p.center (q t i) (q t j))
  · intro t hu
    exact ⟨_,p.center_deriv (hasDerivAt_pi.mp (h.position t hu) i)
      (hasDerivAt_pi.mp (h.position t hu) j),hc.group (hg t hu) i j hij (hp t hu)⟩
  · exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le ((hx j).sub (hx i)).norm continuousOn_const) fun _ hu => hu.1
  · exact fun _ hu => hu.1
  · intro t hu
    rw [PairMass.center,add_sub_cancel_left]
    exact (p.left_norm _).trans hu.2
  · intro t hu hk
    have hu' := Ioo_subset_Icc_self hu
    refine ⟨_,hasDerivAt_pi.mp (h.position t hu') i,hc.single (hg t hu') i ?_⟩
    intro k hik
    by_contra! hne
    obtain rfl := (hg t hu').unique hij hik (hp t hu').le (by linarith)
    exact hk ⟨hu',hne.le⟩

end TruthMines.FiveBody
