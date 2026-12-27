module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalTwoMode

/-!
# A joint time and spatial-axis estimate

The ratio of time lengths is given by two positive integers, so finite
scalar tests can be performed entirely in ordered fields. The estimate
on traces uses the old transfer for the new denominator. Isotropy is
only needed when applying this estimate to a spatial enlargement.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {i : T.Index} {k l m n : ℕ} {x : ℝ}

theorem twoMode_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    twoMode x ≤ twoMode y := by
  rw [twoMode, twoMode, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : x*y ≤ 1 := (mul_le_of_le_one_right hx hy).trans (h.trans hy)
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp)]

theorem one_add_twoMode (x : ℝ) : (1+twoMode x)*(1+x^2) = (1+x)^2 := by
  rw [twoMode, add_mul, div_mul_cancel₀ _ (by positivity)]
  ring

private theorem root_interpolate {a : ℝ} (ha : 0 ≤ a) (hk : 0 < k)
    (he : m*k = n*l) : (a^n)^((l:ℝ)/k) = a^m := by
  apply (pow_left_inj₀ (by positivity) (by positivity) hk.ne').mp
  rw [← Real.rpow_mul_natCast (pow_nonneg ha n), div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_natCast, ← pow_mul, ← pow_mul, he]

private theorem excitation_square [DecidableEq T.Index] (hi : 0 < T.value i) (hn : 0 < n) :
    HasSum (fun j => (if j = i then 0 else (T.value j / T.value i)^n)^2)
      (T.excitation i (2*n)) := by
  refine (T.hasSum_excitation hi (by omega : 0 < 2*n)).congr_fun fun j => ?_
  split
  · norm_num
  rw [← pow_mul, Nat.mul_comm]

private theorem growth_aux (hi : 0 < T.value i) (hn : 0 < n) (hm : 0 < m)
    (hk : 0 < k) (hkl : k ≤ l) (he : m*k = n*l)
    (hx : 0 < x) (hx' : x ≤ 1/4) (hu : T.excitation i n ≤ x) :
    ∃ c : ℝ, 0 ≤ c ∧ (x*c)^k = x^l ∧
      (1+T.excitation i (2*n)) * (1+(x*c)^2) ≤ (1+x^2) * (1+T.excitation i (2*m)) ∧
      T.defect m * (1+T.excitation i (2*m)) ≤ c * (T.defect n * (1+T.excitation i (2*n))) := by
  classical
  let f (p : ℕ) (j : T.Index) := if j = i then 0 else (T.value j / T.value i)^p
  have hfn (p) (j) : 0 ≤ f p j := by
    unfold f
    split
    · exact le_rfl
    exact pow_nonneg (div_nonneg (T.nonneg _) hi.le) _
  let e : ℝ := (l:ℝ)/k - 1
  have he' : 1 + e = (l:ℝ)/k := add_sub_cancel _ _
  have he₀ : 0 ≤ e := sub_nonneg.mpr ((one_le_div (by positivity : (0:ℝ) < k)).mpr
    (by exact_mod_cast hkl))
  have hv (j) : f m j = (f n j)^(1+e) := by
    unfold f
    split
    · rw [Real.zero_rpow (by positivity : (1:ℝ)+e ≠ 0)]
    rw [he', root_interpolate (div_nonneg (T.nonneg _) hi.le) hk he]
  have ha : HasSum (f n) (T.excitation i n) := T.hasSum_excitation hi hn
  have hb : HasSum (f m) (T.excitation i m) := T.hasSum_excitation hi hm
  have hf (j) : f m j ≤ x^e * f n j := by
    have hs := (le_hasSum ha j fun a _ => hfn n a).trans hu
    rw [hv, Real.rpow_add_of_nonneg (hfn _ _) (by norm_num) he₀, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hfn _ _) hs he₀) (hfn _ _)
  refine ⟨x^e, Real.rpow_nonneg hx.le _, ?_, ?_, ?_⟩
  · have hr : x*x^e = x^((l:ℝ)/k) := by
      rw [← he', Real.rpow_add hx, Real.rpow_one]
    rw [hr, ← Real.rpow_mul_natCast hx.le, div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
      Real.rpow_natCast]
  · exact denominatorComparison ha (T.excitation_square hi hn) (T.excitation_square hi hm)
      (hfn n) he₀ hv hx hx' hu
  · have h := crossComparison ha hb (T.excitation_square hi hn) (T.excitation_square hi hm)
      (hfn n) (hfn m) (Real.rpow_nonneg hx.le _)
      (Real.rpow_le_one hx.le (hx'.trans (by norm_num)) he₀) hf
    rw [T.excitation_defect hi hm, T.excitation_defect hi hn] at h
    linarith only [h]

private theorem mixed_powers {r s a b : ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : r^2 * a ≤ s^2 * b) (hrs : r ≤ s)
    (hkl : k ≤ l) : r^(2*l) * a^k ≤ s^(2*l) * b^k := by
  have h1 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) ha) h k
  have h2 := pow_le_pow_left₀ hr hrs (2*(l-k))
  have h3 := mul_le_mul h1 h2 (pow_nonneg hr _) (pow_nonneg (mul_nonneg (sq_nonneg s) hb) _)
  rw [mul_pow, mul_pow, mul_right_comm, mul_right_comm ((s^2)^k), ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hkl] at h3
  exact h3

/-- The two output estimates are simultaneously sharp for the
two-element list with relative weights 1 and x at the old period. -/
theorem axis_bound (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (hkl : k ≤ l)
    (he : m*k = n*l) (hx : 0 < x) (hx' : x ≤ 1/4) (hd : T.defect n ≤ twoMode x) :
    ∃ y : ℝ, 0 ≤ y ∧ y^k = x^l ∧ T.defect m ≤ twoMode y ∧
      T.Z n ^ (2*l) * (1+y^2)^k ≤ (1+x)^(2*l) * T.Z (2*m)^k := by
  obtain ⟨i, hi, hu⟩ := T.excitation_of_defect hn (hx'.trans_lt (by norm_num)) hd
  obtain ⟨c, hc, hpow, hden, hcross⟩ := T.growth_aux hi hn hm hk hkl he hx hx' hu
  have ha := T.excitation_nonneg hi (show 0 < 2*n by omega)
  have hb := T.excitation_nonneg hi (show 0 < 2*m by omega)
  have hz : T.defect n * (1+x^2) ≤ 2*x :=
    (le_div_iff₀ (by positivity)).mp hd
  refine ⟨x*c, mul_nonneg hx.le hc, hpow, ?_, ?_⟩
  · rw [twoMode, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < 1+T.excitation i (2*m) by positivity)
    have h1 := mul_le_mul_of_nonneg_right hcross (show 0 ≤ 1+(x*c)^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hden (mul_nonneg hc (T.defect_nonneg hn))
    have h3 := mul_le_mul_of_nonneg_right hz
      (show 0 ≤ c * (1+T.excitation i (2*m)) by positivity)
    linarith only [h1, h2, h3]
  · have h4 : (1+T.excitation i n)^2 * (1+(x*c)^2) ≤ (1+x)^2 * (1+T.excitation i (2*m)) := by
      rw [T.excitation_defect hi hn, ← one_add_twoMode]
      have h1 := mul_le_mul_of_nonneg_left hden
        (show 0 ≤ 1+T.defect n from add_nonneg zero_le_one (T.defect_nonneg hn))
      have h2 := mul_le_mul_of_nonneg_right hd
        (show 0 ≤ (1+x^2)*(1+T.excitation i (2*m)) by positivity)
      linarith only [h1, h2]
    have h5 := mixed_powers (add_nonneg zero_le_one (T.excitation_nonneg hi hn))
      (by positivity) (by positivity) h4 (add_le_add le_rfl hu) hkl
    rw [T.excitation_trace, T.excitation_trace, div_pow, div_pow, div_mul_eq_mul_div,
      ← mul_div_assoc, ← pow_mul, ← pow_mul] at h5
    have he' : 2*m*k = n*(2*l) := by rw [Nat.mul_assoc, he]; ring
    rw [he'] at h5
    exact (div_le_div_iff_of_pos_right (pow_pos hi _)).mp h5

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
