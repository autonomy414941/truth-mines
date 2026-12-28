module

public import TruthMines.Results.FiveBody.Entry

/-!
# The cost of traversing a slab

The test density g only has to dominate inward speed on the relevant
part of the trajectory. The path can cross a slab arbitrarily often.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {a b c L : ℝ} {S d : ℝ → ℝ}

lemma first_descent (hab : a ≤ b) (hs : ContinuousOn S (Icc a b))
    (ha : L ≤ S a) (hb : S b ≤ L) :
    ∃ c ∈ Icc a b, S c = L ∧ ∀ t ∈ Icc a c, L ≤ S t := by
  let s := {t | t ∈ Icc a b ∧ S t = L}
  have hc : IsCompact s := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hs continuousOn_const) fun _ h => h.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hs (show L ∈ Icc _ _ from ⟨hb,ha⟩)
  obtain ⟨c,hh⟩ := hc.exists_isLeast ⟨t,ht,he⟩
  refine ⟨c,hh.1.1,hh.1.2,?_⟩
  intro u hu
  by_contra! h
  have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right (hu.2.trans hh.1.1.2)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hu.1 (hs.mono hsub)
    (show L ∈ Icc _ _ from ⟨h.le,ha⟩)
  have heq : v = u := le_antisymm hv.2 (hu.2.trans (hh.2 ⟨hsub hv,hv'⟩))
  exact h.ne (heq ▸ hv')

lemma ofReal_interval (hab : a ≤ b) (hs : ContinuousOn S (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 ≤ S t) :
    ENNReal.ofReal (∫ t in a..b, S t) = ∫⁻ t in Icc a b, ENNReal.ofReal (S t) := by
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact ofReal_integral_eq_lintegral_ofReal hs.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono hp)

lemma descent_cost {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ENNReal)
    (_hab : a ≤ b) (hc : c ∈ Icc a b) (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t)
    (hd : ContinuousOn d (Icc a b)) (ha : L ≤ S a) (hl : S c ≤ L)
    (hg : ∀ t ∈ Icc a b, L ≤ S t → d t < 0 → ENNReal.ofReal (r * (-d t)) ≤ g t) :
    ENNReal.ofReal (r * (S a - L)) ≤ ∫⁻ t in Icc a b, g t := by
  have hcont : ContinuousOn S (Icc a b) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he,hz'⟩ := first_descent hc.1 (hcont.mono (Icc_subset_Icc_right hc.2)) ha hl
  have hsub : Icc a z ⊆ Icc a b := Icc_subset_Icc_right (hz.2.trans hc.2)
  let f (t : ℝ) := r * max (-d t) 0
  have hf : ContinuousOn f (Icc a z) :=
    continuousOn_const.mul ((hd.mono hsub).neg.sup continuousOn_const)
  have hp : ∀ t ∈ Icc a z, 0 ≤ f t := fun _ _ => mul_nonneg hr (le_max_right _ _)
  have hlow : r*(S a - L) ≤ ∫ t in a..z, f t := by
    have hu := change_from_below (p := fun t => r * S t) hz.1 hf.neg (by
      intro t ht
      refine ⟨_,(hs t (hsub ht)).const_mul r,?_⟩
      change -(r * max (-d t) 0) ≤ r * d t
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le.mpr (le_max_left _ _)) hr)
    simp only [Pi.neg_apply,intervalIntegral.integral_neg,he] at hu
    linarith
  refine (ENNReal.ofReal_le_ofReal hlow).trans ?_
  rw [ofReal_interval hz.1 hf hp]
  refine le_trans (setLIntegral_mono' measurableSet_Icc ?_) (lintegral_mono_set hsub)
  intro t ht
  rcases lt_or_ge (d t) 0 with h|h
  · simpa only [f,max_eq_left (neg_nonneg.mpr h.le)] using hg t (hsub ht) (hz' t ht) h
  · simp [f,max_eq_right (neg_nonpos.mpr h)]

lemma unit_slab_cost {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ENNReal)
    (hc : c ∈ Icc a b) (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t)
    (hd : ContinuousOn d (Icc a b)) (ha : S a = 2) (hl : S c ≤ 1)
    (hg : ∀ t ∈ Icc a b, 1 ≤ S t → d t < 0 → ENNReal.ofReal (r * (-d t)) ≤ g t) :
    ENNReal.ofReal r ≤ ∫⁻ t in Icc a b, g t := by
  have he := descent_cost hr g (hc.1.trans hc.2) hc hs hd (by linarith : 1 ≤ S a) hl hg
  rwa [ha,show (2:ℝ)-1=1 by norm_num,mul_one] at he

/-- At exterior entry, follow just one pair of centers realizing the
minimum separation q at entry. This avoids differentiating a minimum. -/
lemma exterior_slab_cost {q : ℝ} (hq : 0 < q) (g : ℝ → ENNReal)
    (hc : c ∈ Icc a b) (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t)
    (hd : ContinuousOn d (Icc a b)) (ha : S a = q) (hl : 2*q ≤ S c)
    (hg : ∀ t ∈ Icc a b, S t ≤ 2*q → 0 < d t → ENNReal.ofReal (d t / q) ≤ g t) :
    1 ≤ ∫⁻ t in Icc a b, g t := by
  have he := descent_cost (S := fun t => -S t) (d := fun t => -d t) (L := -(2*q))
    (r := 1/q) (by positivity) g (hc.1.trans hc.2) hc (fun t ht => (hs t ht).neg)
    hd.neg (by linarith) (neg_le_neg hl) (by
      intro t ht hs' hd'
      simpa only [neg_neg, one_div, inv_mul_eq_div] using
        hg t ht (neg_le_neg_iff.mp hs') (neg_neg_iff_pos.mp hd'))
  rwa [ha,show 1/q * (-q - -(2*q)) = 1 by field_simp; ring, ENNReal.ofReal_one] at he

end TruthMines.FiveBody
