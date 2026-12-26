module

public import Mathlib.Algebra.Order.Ring.Pow
public import TruthMines.Results.FourRendezvous.FractionalCover

/-!
# Increasing fees with excluded levels

Both uses of the cover argument need a price with an arbitrary cap
and with a prescribed set of levels exempted. We also bound the change
under a whole word of length at most half the rate parameter.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.FourRendezvous.Cover

/-- An increasing fee, zero through the lower cutoff and reaching
twice the base cost at the upper cutoff. -/
structure Fee (b lo hi : ℕ) (E : Finset ℕ) (L : ℝ) where
  val : ℕ → ℝ
  mono : Monotone val
  bounds : ∀ t, 0 ≤ val t ∧ val t ≤ 2*L
  cheap : ∀ {t}, t ≤ lo → val t = 0
  full : ∀ {t}, hi ≤ t → val t = 2*L
  step : ∀ {s t}, t ≤ s+1 → val s < val t →
    b * (val t - val s) ≤ 1 + val s ∧ s ∉ E
  grow : ∀ {s t h}, t ≤ s+h → 2*h ≤ b → 1 + val t ≤ 2 * (1 + val s)

variable {b lo hi h k : ℕ} {E : Finset ℕ} {L : ℝ}

/-- Bernoulli's inequality applied to the reciprocal estimate. -/
lemma modest_power {x : ℝ} (hx : 0 ≤ x) (hb : h*x ≤ 1/2) : (1+x)^h ≤ 2 := by
  by_cases hh : h = 0
  · simp [hh]
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast Nat.pos_of_ne_zero hh
  have hx1 : x ≤ 1 := by linarith [le_mul_of_one_le_left hx hh']
  have low : (1/2:ℝ) ≤ (1 + -x)^h :=
    le_trans (by linarith) (one_add_mul_le_pow (a := -x) (by linarith) h)
  have both : (1+x)^h * (1 + -x)^h ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])
  have hpos : 0 ≤ (1+x)^h := by positivity
  linarith [mul_le_mul_of_nonneg_left low hpos]

private lemma level_le {s t : ℕ} (ht : t ≤ s+h) (E : Finset ℕ) :
    #(range t \ E) ≤ #(range s \ E) + h := by
  have sub : range t \ E ⊆ (range s \ E) ∪ Ico s (s+h) := by
    intro i hi
    obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
    by_cases he : i < s
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr he,hne⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt he,(mem_range.mp hi).trans_le ht⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  simpa using hc

private lemma not_skipped {s t : ℕ} (ht : t ≤ s+1)
    (hl : #(range s \ E) < #(range t \ E)) : s ∉ E := by
  intro hs
  apply hl.not_ge
  apply card_le_card
  intro i hi
  obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
  have := mem_range.mp hi
  have hne' : i ≠ s := fun he => hne (he ▸ hs)
  exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),hne⟩

lemma fee_exists (hb : 0 < b) (hL : 0 < L) (hk : L ≤ 2^k)
    (hsize : lo + E.card + b*(k+2) ≤ hi) :
    Nonempty (Fee b lo hi E L) := by
  let S := range lo ∪ E
  let r (t : ℕ) := #(range t \ S)
  let q := 1 + 1/(b:ℝ)
  let g (t : ℕ) := q ^ r t - 1
  let f (t : ℕ) := min (2*L) (g t)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hq : 1 ≤ q := by simp [q]
  have hg (t : ℕ) : 0 ≤ g t := sub_nonneg.mpr (one_le_pow₀ hq)
  have hf (t : ℕ) : 0 ≤ f t := le_min (by positivity) (hg t)
  refine ⟨⟨f,?_,fun t => ⟨hf t,min_le_left _ _⟩,?_,?_,?_,?_⟩⟩
  · intro s t hst
    exact min_le_min le_rfl (sub_le_sub (pow_le_pow_right₀ hq
      (card_le_card (sdiff_subset_sdiff (range_subset_range.mpr hst) (Subset.refl _)))) le_rfl)
  · intro t ht
    have he : range t ⊆ S := (range_subset_range.mpr ht).trans subset_union_left
    have hz : r t = 0 := card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr he)
    simp [f,g,hz,min_eq_right (by positivity : 0 ≤ 2*L)]
  · intro t ht
    apply min_eq_left
    have hp : (2 : ℝ) ≤ q ^ b := by
      refine le_trans ?_ (one_add_mul_le_pow (a := 1/(b:ℝ)) (by linarith [show 0 ≤ 1/(b:ℝ) by positivity]) b)
      rw [mul_one_div,div_self hb'.ne']
      norm_num
    have hr : b * (k+2) ≤ r t := by
      have he : S.card ≤ lo + E.card := by simpa using card_union_le (range lo) E
      have hc := card_le_card_sdiff_add_card (s := range t) (t := S)
      rw [card_range] at hc
      unfold r
      omega
    have ht' := pow_le_pow_right₀ hq hr
    rw [pow_mul] at ht'
    have h := (pow_le_pow_left₀ (by norm_num) hp (k+2)).trans ht'
    rw [pow_add] at h
    unfold g
    linarith [one_le_pow₀ (n := k) (show (1 : ℝ) ≤ 2 by norm_num)]
  · intro s t ht hlt
    have hr : r s < r t := by
      by_contra! h
      exact hlt.not_ge (min_le_min le_rfl (sub_le_sub (pow_le_pow_right₀ hq h) le_rfl))
    have hsmall : g s < 2*L := by
      by_contra! h'
      exact hlt.not_ge ((min_le_left _ _).trans (min_eq_left h').ge)
    refine ⟨?_,fun h => not_skipped ht hr (mem_union_right _ h)⟩
    have he : f s = g s := min_eq_right hsmall.le
    rw [he]
    have hpow : q^r t ≤ q^(r s + 1) := pow_le_pow_right₀ hq (level_le ht S)
    have hh : f t ≤ q^(r s + 1) - 1 :=
      (min_le_right _ _).trans (sub_le_sub hpow le_rfl)
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hh le_rfl) hb'.le) ?_
    unfold g
    rw [pow_succ]
    unfold q
    field_simp
    linarith
  · intro s t h ht hl
    by_cases he : 2*L ≤ g s
    · have hfs : f s = 2*L := min_eq_left he
      rw [hfs]
      linarith [show f t ≤ 2*L from min_le_left _ _]
    have hfs : f s = g s := min_eq_right (le_of_not_ge he)
    have hpow : q^r t ≤ q^(r s + h) := pow_le_pow_right₀ hq (level_le ht S)
    have hmod : q ^ h ≤ 2 := by
      apply modest_power (by positivity)
      rw [mul_one_div,div_le_div_iff₀ hb' (by norm_num)]
      have hh : (2:ℝ)*h ≤ b := by exact_mod_cast hl
      linarith
    rw [pow_add] at hpow
    have hq' := hpow.trans (mul_le_mul_of_nonneg_left hmod
      (zero_le_one.trans (one_le_pow₀ hq)))
    rw [hfs]
    have hft : f t ≤ g t := min_le_right _ _
    unfold g at hft ⊢
    linarith

end TruthMines.Results.FourRendezvous.Cover
