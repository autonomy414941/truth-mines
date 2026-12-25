module

public import TruthMines.Results.AbcDensity.OptimizedTilt

/-!
# Tilting the three individual radical bounds

The three tilt parameters are free. We retain the smaller coefficient
for asymmetric exponents by optimizing them separately.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c u v w X H σ r K : ℝ} {n : ℕ} {t : RawTriple}

def individual (a b c : ℝ) (t : RawTriple) :=
  (ABC.radical t.1:ℝ) ≤ (t.1:ℝ)^a ∧ (ABC.radical t.2.1:ℝ) ≤ (t.2.1:ℝ)^b ∧
  (ABC.radical t.2.2:ℝ) ≤ (t.2.2:ℝ)^c

lemma individual_tilt (ha : 0 ≤ a) (hn : 0 < n) (hH : (n:ℝ) ≤ H) (hs : 0 ≤ σ)
    (hs' : σ ≤ 1) (hr : (ABC.radical n:ℝ) ≤ (n:ℝ)^a) :
    (n:ℝ) ≤ H^(a + (1-a)*σ) * (excess n:ℝ)^(1-σ) := by
  have hp := Nat.cast_pos.mpr hn |>.trans_le hH
  apply interpolate (by positivity) hp (Nat.cast_nonneg _) hs hs'
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (hr.trans (rpow_le_rpow (by positivity) hH ha)) (Nat.cast_nonneg _))
    rw [mul_comm,← Nat.cast_mul,excess_radical]
  · rwa [rpow_one]

lemma area_individual (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 1 ≤ a+b+c) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hx : 0 < X) (hl : 1 < log X)
    (hu' : tilt u (log X) ≤ 1) (hv' : tilt v (log X) ≤ 1) (hw' : tilt w (log X) ≤ 1)
    (ht : Admissible t) (hX : (t.2.2:ℝ) ≤ X) (hi : individual a b c t) :
    area t ≤ budget (a+b+c-1) (shift a b c u v w) u v w X (repeats t) := by
  let H : ℝ := t.2.2
  have hp : 0 < H := Nat.cast_pos.mpr (sum_pos ht)
  have he := ht.2.2.1
  have h₁ := individual_tilt ha.le ht.1
    (Nat.cast_le.mpr (show t.1 ≤ t.2.2 by omega) : (t.1:ℝ) ≤ H) (tilt_pos hu hl).le hu' hi.1
  have h₂ := individual_tilt hb.le ht.2.1
    (Nat.cast_le.mpr (show t.2.1 ≤ t.2.2 by omega) : (t.2.1:ℝ) ≤ H) (tilt_pos hv hl).le hv' hi.2.1
  have h₃ := individual_tilt hc.le (sum_pos ht) (le_refl H) (tilt_pos hw hl).le hw' hi.2.2
  let A := a+(1-a)*tilt u (log X)
  let B := b+(1-b)*tilt v (log X)
  let C := c+(1-c)*tilt w (log X)
  have hpos : 0 ≤ A+B+C-1 := by
    unfold A B C
    linarith only [hD,mul_nonneg (sub_nonneg.mpr ha') (tilt_pos hu hl).le,
      mul_nonneg (sub_nonneg.mpr hb') (tilt_pos hv hl).le,
      mul_nonneg (sub_nonneg.mpr hc') (tilt_pos hw hl).le]
  have hshift : A+B+C-1 = a+b+c-1 + tilt (shift a b c u v w) (log X) := by
    unfold A B C tilt shift
    ring
  have he' : H^A * H^B * H^C ≤ estimate (a+b+c-1) (shift a b c u v w) X * H := by
    rw [← rpow_add hp,← rpow_add hp,← div_le_iff₀ hp,
      estimate_eq _ _ hx hl,← hshift]
    simpa only [rpow_sub hp,rpow_one] using rpow_le_rpow hp.le hX hpos
  apply le_of_mul_le_mul_right _ hp
  unfold budget allowance repeats
  dsimp only
  refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    h₃ hp.le (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤
    (excess t.1:ℝ)^(1-tilt u (log X)) * (excess t.2.1:ℝ)^(1-tilt v (log X)) *
      (excess t.2.2:ℝ)^(1-tilt w (log X))) using 1
  · unfold A B C
    ring
  · ring

theorem individual_bound (h : Coverage (a+b+c-1))
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 1 ≤ a+b+c) (hr : exponent a b c < r) (hK : 0 < K) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ (t.2.2:ℝ) ≤ X ∧ individual a b c t) →
      K * (#s:ℝ) < estimate (a+b+c-1) r X := by
  obtain ⟨u,v,w,hu,hv,hw,hh⟩ := choose_three ha' hb' hc' hr
  have hs : 0 ≤ shift a b c u v w := add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') hu.le)
      (mul_nonneg (sub_nonneg.mpr hb') hv.le)) (mul_nonneg (sub_nonneg.mpr hc') hw.le)
  filter_upwards [tilted_count h hs hu hv hw hh hK,tendsto_log_atTop.eventually (tilt_le u),
    tendsto_log_atTop.eventually (tilt_le v),tendsto_log_atTop.eventually (tilt_le w),
    tendsto_log_atTop.eventually_gt_atTop 1,eventually_gt_atTop (0:ℝ)]
    with X he hu' hv' hw' hl hx
  intro s h'
  apply he
  intro t ht
  obtain ⟨ht,hX,hi⟩ := h' t ht
  exact ⟨ht,hX,area_individual ha ha' hb hb' hc hc' hD hu hv hw hx hl hu' hv' hw' ht hX hi⟩

end TruthMines.Results.AbcDensity
