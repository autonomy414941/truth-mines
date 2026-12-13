import TruthMines.AbcCounting.Parameters
import TruthMines.AbcSpectrum.Tail

/-!
# Counting by the exponent of the product radical

The convention of Bernert, Browning, Lichtman and Teräväinen is the strict
inequality `rad(abc) < c^r`, with both orderings of the positive addends.
At `r = 1` we retain a quantitative lower bound from the packing argument.
-/

open Filter Real Finset TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace AbcCounting

def hits (r : ℝ) : Set RawTriple :=
  {t | Admissible t ∧ (rad t : ℝ) < (t.2.2 : ℝ) ^ r}

def box (r X : ℝ) : Set RawTriple := {t | t ∈ hits r ∧ (t.2.2 : ℝ) ≤ X}

lemma box_finite (r X : ℝ) : (box r X).Finite := by
  let N := ⌈X⌉₊
  apply (Set.finite_Iic (N,N,N)).subset
  rintro ⟨a,b,c⟩ ⟨⟨ht,_⟩,hX⟩
  have hc : c ≤ N := Nat.cast_le (α := ℝ) |>.mp (hX.trans (Nat.le_ceil X))
  have he : a + b = c := ht.2.2.1
  exact ⟨show a ≤ N by omega, show b ≤ N by omega, hc⟩

lemma height_gt_one {t : RawTriple} (ht : Admissible t) : 1 < (t.2.2 : ℝ) := by
  obtain ⟨ha,hb,hc,_⟩ := ht
  exact_mod_cast (show 1 < t.2.2 by omega)

lemma hits_mono {r s : ℝ} (h : r ≤ s) : hits r ⊆ hits s := by
  rintro t ⟨ht,hr⟩
  exact ⟨ht, hr.trans_le (rpow_le_rpow_of_exponent_le (height_gt_one ht).le h)⟩

lemma cube {t : RawTriple} (ht : Admissible t) : (rad t : ℝ) < (t.2.2 : ℝ) ^ (3:ℝ) := by
  obtain ⟨ha,hb,hs,_⟩ := ht
  have hc : 0 < t.2.2 := by omega
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  have h : rad t ≤ t.1 * t.2.1 * t.2.2 := by
    rw [rad, ABC.radical_eq]
    exact Nat.radical_le_self_iff.mpr (by positivity)
  have h' : t.1 * t.2.1 * t.2.2 < t.2.2 ^ 3 := by
    rw [pow_succ, sq]
    have h₁ : t.1 < t.2.2 := by omega
    have h₂ : t.2.1 < t.2.2 := by omega
    gcongr
  exact_mod_cast h.trans_lt h'

/-- The upper bound is uniform across the entire range of exponents. -/
theorem RatioBound.box_upper {ε : ℝ} (hb : RatioBound ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r X : ℝ}, 1 ≤ r → 1 ≤ X →
      ((box r X).ncard : ℝ) ≤ C * X ^ (min r 3 - 1 + ε) := by
  obtain ⟨C,hC,h⟩ := hb
  refine ⟨C,hC,?_⟩
  intro r X hr hX
  have hp := zero_lt_one.trans_le hX
  have hf := box_finite r X
  rw [Set.ncard_eq_toFinset_card _ hf, rpow_add hp, mul_comm (X ^ _), ← mul_assoc]
  refine h X _ hX (by positivity) _ ?_
  intro t ht
  obtain ⟨⟨ha,hb⟩,hc⟩ := hf.mem_toFinset.mp ht
  refine ⟨ha,hc,ratio_of_power (le_min hr (by norm_num))
    (Nat.cast_pos.mpr (sum_pos ha)) hc ?_⟩
  rcases min_choice r 3 with he|he
  · rw [he]; exact hb.le
  · rw [he]; exact (cube ha).le

lemma count_image {a b c X r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : a+b+c < r) : (mazur a b c X).ncard ≤ 6 * (box r X).ncard := by
  have hf := mazur_finite a b c X
  have hg := box_finite r X
  rw [Set.ncard_eq_toFinset_card _ hf, Set.ncard_eq_toFinset_card _ hg]
  apply (signed_card _ fun i hi => (hf.mem_toFinset.mp hi).1.1).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  have hm := hf.mem_toFinset.mp hu
  have ht := unsigned_ok hm.1
  apply hg.mem_toFinset.mpr
  refine ⟨⟨ht,?_⟩,?_⟩
  · apply lt_of_le_of_lt _ (rpow_lt_rpow_of_exponent_lt (height_gt_one ht) hr)
    rw [unsigned_height hm.1.1, unsigned_rad]
    exact mazur_rad ha hb hc hm
  · rw [unsigned_height hm.1.1]
    exact hm.2.1

theorem box_lower {r ε : ℝ} (h : ∀ δ : ℝ, 0 < δ → SignedBound δ)
    (hr : 1 < r) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (min r 3 - 1 - ε) < ((box r X).ncard : ℝ) := by
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt (lt_min hr (by norm_num : (1:ℝ)<3))
    (sub_lt_self (min r 3) (half_pos he)))
  have hs₁ := (le_max_left ..).trans_lt hs
  have hs₂ := (le_max_right ..).trans_lt hs
  have hs₃ := hs'.trans_le (min_le_right ..)
  have ha : 0 < s/3 := by linarith
  have ha' : s/3 ≤ 1 := by linarith
  have hd : 1 < s/3+s/3+s/3 := by linarith
  have hr' : s/3+s/3+s/3 < r := by linarith [hs'.trans_le (min_le_left ..)]
  filter_upwards [Moduli.mazur_lower h ha ha' ha ha' ha ha' hd (half_pos he),
    power_gap (show min r 3 - 1 - ε < s/3+s/3+s/3-1-ε/2 by linarith) 6] with X hl hg
  have hu : ((mazur (s/3) (s/3) (s/3) X).ncard : ℝ) ≤ 6 * (box r X).ncard := by
    exact_mod_cast count_image ha.le ha.le ha.le hr'
  exact lt_of_mul_lt_mul_left ((hg.trans hl).trans_le hu) (by norm_num)

/-- For positive exponents the strict power count is precisely a tail of
the multiplier distribution. -/
theorem hits_eq_tail {r : ℝ} (hr : 0 < r) : hits r = AbcSpectrum.tail (r⁻¹ - 1) 0 := by
  ext t
  change Admissible t ∧ (rad t : ℝ) < (t.2.2 : ℝ) ^ r ↔
    Admissible t ∧ exp 0 < (t.2.2 : ℝ) / (rad t : ℝ) ^ (1 + (r⁻¹ - 1))
  apply and_congr_right
  intro ht
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (rad_pos t)
  have hh := Nat.cast_pos (α := ℝ) |>.mpr (sum_pos ht)
  rw [exp_zero, show (1:ℝ) + (r⁻¹ - 1) = r⁻¹ by ring, one_lt_div (by positivity),
    ← rpow_lt_rpow_iff (by positivity : 0 ≤ (rad t : ℝ) ^ r⁻¹) hh.le hr,
    ← rpow_mul hp.le, inv_mul_cancel₀ hr.ne', rpow_one]

/-- At the transition `r = 1` we retain the lower bound on the number of
new hits between `√X` and `X`, hence also on the cumulative count. -/
theorem hits_lower {k : ℝ} (hk : 0 < k) (hc : AbcSpectrum.coefficient * k^2 < 16) :
    ∀ᶠ X : ℝ in atTop, exp (k * (√(log X) / log (log X))) < ((box 1 X).ncard : ℝ) := by
  filter_upwards [tendsto_log_atTop.eventually (AbcSpectrum.height_count hk hc),
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hw hX hl
  have hX' := zero_lt_one.trans hX
  have hu : 0 ≤ k * (√(log X) / log (log X)) :=
    mul_nonneg hk.le (div_nonneg (sqrt_nonneg _) (Real.log_nonneg hl))
  have hb := hw le_rfl hu (by rw [zero_add])
  apply hb.trans_le
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ (box_finite _ _)
  rintro t ⟨ha,hb,hs,hg,_,hH,hR⟩
  have ht : Admissible t := ⟨ha,hb,hs,hg⟩
  have hh := Nat.cast_pos (α := ℝ) |>.mpr (sum_pos ht)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (rad_pos t)
  refine ⟨⟨ht,?_⟩, (log_le_log_iff hh hX').mp hH⟩
  rw [rpow_one, ← log_lt_log_iff hp hh, rad, ABC.radical_eq]
  rwa [add_zero] at hR

end AbcCounting
