module

public import TruthMines.Results.HadwigerNelson.ArcExcess

/-!
# Supporting lines for overlap

Arc coverage has decreasing increments. The excess over coverage is
therefore convex, independently of the size and distribution of the
angular gaps. A supporting line lets us compare a collection of window
lengths with a single length even when some windows are shorter.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson

theorem overlap_zero (S : Finset ℝ) : overlap S 0 = 0 := by
  refine le_antisymm ?_ (overlap_nonneg _ le_rfl)
  rw [overlap, mul_zero, zero_sub]
  exact neg_nonpos.mpr (sweep_nonneg _)

theorem overlap_step (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b) :
    overlap S b - overlap S a ≤ S.card * (b - a) := by
  have he := sweep_mono (hit_meas S 0 a) (hit_meas S 0 b) (fun _ h => h.sub le_rfl hab)
  unfold overlap
  linarith

@[fun_prop] theorem continuous_overlap (S : Finset ℝ) : Continuous (overlap S) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨S.card, Nat.cast_nonneg _⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (overlap_mono S h)),
      neg_sub, neg_sub]
    exact overlap_step S h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (overlap_mono S h))]
    exact overlap_step S h

theorem overlap_increments (S : Finset ℝ) {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) :
    overlap S (a+d) - overlap S a ≤ overlap S (b+d) - overlap S b := by
  have he := sweep_union_inter (hit_meas S (-a) d) (hit_meas S (-b) 0)
  have hu := sweep_mono (hit_meas S (-b) d) ((hit_meas S (-a) d).or (hit_meas S (-b) 0))
    (fun θ h => by
      rcases h.split 0 with h | h
      · exact Or.inr h
      · exact Or.inl (h.sub (by linarith) le_rfl))
  have hi := sweep_mono (hit_meas S (-a) 0) ((hit_meas S (-a) d).and (hit_meas S (-b) 0))
    (fun _ h => ⟨h.sub le_rfl hd, h.sub (neg_le_neg hab) le_rfl⟩)
  have h := (add_le_add hu hi).trans_eq he
  rw [sweep_hit_eq S (-a) d, sweep_hit_eq S (-b) d, sweep_hit_eq S (-a) 0, sweep_hit_eq S (-b) 0] at h
  simp only [sub_neg_eq_add, zero_add, add_comm d a, add_comm d b] at h
  unfold overlap
  linarith

theorem overlap_mid (S : Finset ℝ) {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (he : a + b = 2 * t) :
    2 * overlap S t ≤ overlap S a + overlap S b := by
  have h := overlap_increments S ha hat (sub_nonneg.mpr hat)
  rw [add_sub_cancel, show t + (t - a) = b by linarith] at h
  linarith

theorem overlap_slopes (S : Finset ℝ) {a t b : ℝ} (ha : 0 ≤ a) (hat : a < t) (htb : t < b) :
    (overlap S t - overlap S a) / (t - a) ≤ (overlap S b - overlap S t) / (b - t) := by
  let f (u : ℝ) := (b - a) * overlap S u - ((b - u) * overlap S a + (u - a) * overlap S b)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨u, ⟨hl, hr⟩, hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
    (hat.le.trans htb.le)) hf.continuousOn
  have hm {x y : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (he : x + y = 2 * u) :
      2 * f u ≤ f x + f y := by
    have hh := mul_le_mul_of_nonneg_left (overlap_mid S hx hxu he)
      (sub_nonneg.mpr (hl.trans hr))
    unfold f
    linarith [congrArg (fun z => z * overlap S a) he, congrArg (fun z => z * overlap S b) he]
  have hz : f u ≤ 0 := by
    rcases le_total (u - a) (b - u) with h | h
    · have hy : 2 * u - a ∈ Icc a b := ⟨by linarith, by linarith⟩
      have he : f a = 0 := by unfold f; ring
      linarith [hm ha hl (show a + (2 * u - a) = 2 * u by ring), show f (2*u-a) ≤ f u from hu hy]
    · have hx : 2 * u - b ∈ Icc a b := ⟨by linarith, by linarith⟩
      have he : f b = 0 := by unfold f; ring
      linarith [hm (ha.trans hx.1) (by linarith : 2 * u - b ≤ u) (by ring : 2 * u - b + b = 2 * u),
        show f (2*u-b) ≤ f u from hu hx]
  have ht := (hu (show t ∈ Icc a b from ⟨hat.le, htb.le⟩)).trans hz
  rw [div_le_div_iff₀ (sub_pos.mpr hat) (sub_pos.mpr htb)]
  unfold f at ht
  linarith

/-- A common, bounded slope for all the lengths in a comparison. -/
theorem overlap_support (S : Finset ℝ) (L : ℝ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ S.card ∧ ∀ x : ℝ, 0 ≤ x →
      overlap S L + γ * (x - L) ≤ overlap S x := by
  let slopes := {s : ℝ | ∃ a : ℝ, 0 ≤ a ∧ a < L ∧ s = (overlap S L - overlap S a) / (L - a)}
  have hb : ∀ s ∈ slopes, s ≤ ↑S.card := by
    rintro s ⟨a, _, ha, rfl⟩
    exact (div_le_iff₀ (sub_pos.mpr ha)).mpr (overlap_step S ha.le)
  refine ⟨sSup slopes, Real.sSup_nonneg ?_, Real.sSup_le hb (Nat.cast_nonneg _), ?_⟩
  · rintro s ⟨a, _, ha, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (overlap_mono S ha.le)) (sub_nonneg.mpr ha.le)
  intro x hx
  rcases lt_trichotomy x L with h | rfl | h
  · have hh := le_csSup (show BddAbove slopes from ⟨S.card, hb⟩)
      (show (overlap S L - overlap S x) / (L - x) ∈ slopes from ⟨x, hx, h, rfl⟩)
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hh]
  · simp
  · have hh : sSup slopes ≤ (overlap S x - overlap S L) / (x - L) := by
      refine Real.sSup_le ?_ (div_nonneg (sub_nonneg.mpr (overlap_mono S h.le)) (sub_nonneg.mpr h.le))
      rintro s ⟨a, ha, hl, rfl⟩
      exact overlap_slopes S ha hl h
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hh]

end TruthMines.Results.HadwigerNelson
