module

public import TruthMines.Results.FourRendezvous.FrameApproximation

/-!
# Short binary tests cannot all be too well balanced

Under precomposition the supremum distance between two vectors cannot
increase. We can therefore iterate the frame estimate along an entire
word by adding the error at each letter. A long word which violates a
linear equation by a full unit forces a noticeable violation among the
short tests.
-/

@[expose] public section

open Matrix Finset

namespace TruthMines.Results.FourRendezvous.Volume

variable {I α : Type*} [Fintype I] [DecidableEq I] {o : Orbit I α}
    {s D L R : ℝ} {M J : ℕ} {X : Frame I}

namespace Orbit.Window
variable (h : Window o M s D X)
include h

private lemma close_bounded {v : I → ℝ} {w : List α}
    (hv : ∀ i, |v i - o.col w i| * D ≤ D) (i : I) : |v i| ≤ 2 := by
  have hd : 0 < D := zero_lt_one.trans_le h.hd
  have b : |v i - o.col w i| ≤ 1 :=
    le_of_mul_le_mul_right ((hv i).trans (one_mul D).symm.le) hd
  have t := abs_sub_le (v i) (o.col w i) 0
  rw [sub_zero,sub_zero] at t
  rcases o.bit w i with hi|hi <;> norm_num [hi] at t b <;> linarith

lemma follow [Nonempty I] (w : List α)
    (hw : 4 * (Fintype.card I : ℝ)^3 * (w.length+1) ≤ D) :
    ∃ c : I → ℝ, Supported X c ∧
      ∀ i, |mix X c i - o.col w i| * D ≤ 4 * (Fintype.card I : ℝ)^3 * (w.length+1) := by
  let m : ℝ := Fintype.card I
  have hm : 1 ≤ m := by unfold m; exact_mod_cast Fintype.card_pos (α := I)
  have hm0 : 0 < m := by linarith
  induction w with
  | nil =>
    obtain ⟨c,hc,he⟩ := h.start
    refine ⟨c,hc,fun i => (he i).trans ?_⟩
    simp only [List.length_nil,Nat.cast_zero,zero_add,mul_one]
    change m ≤ 4 * m^3
    linarith [show m ≤ m^3 by simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by decide)]
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hw ⊢
    have hw' : 4 * m^3 * (w.length+1) ≤ D := by
      change 4 * m^3 * (w.length+1+1) ≤ D at hw
      linarith [show 0 ≤ m^3 by positivity]
    obtain ⟨c,hc,he⟩ := ih hw'
    obtain ⟨d,hd,hnew⟩ := h.advance a hc (h.close_bounded fun i => (he i).trans hw')
    refine ⟨d,hd,fun i => ?_⟩
    rw [o.cons, Function.comp_apply]
    have t := mul_le_mul_of_nonneg_right
      (abs_sub_le (mix X d i) (mix X c (o.step a i)) (o.col w (o.step a i)))
      (zero_le_one.trans h.hd)
    rw [add_mul] at t
    linarith only [t, hnew i, he (o.step a i)]

private lemma mix_bound (z : I → ℝ) (hr : 0 ≤ R)
    (hz : ∀ w : List α, w.length ≤ M → |∑ i, z i * o.col w i| ≤ R)
    (c : I → ℝ) (hc : Supported X c) (hb : ∀ i, |mix X c i| ≤ 2) :
    |∑ i, z i * mix X c i| ≤ 2 * (Fintype.card I : ℝ)^2 * s * R := by
  have he : ∑ i, z i * mix X c i = ∑ j, c j * ∑ i, z i * (X j).vec i := by
    simp only [mix, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he, show 2 * (Fintype.card I : ℝ)^2 * s * R =
    Fintype.card I * (Fintype.card I * (2*s) * R) by ring]
  apply sum_abs_bound
  intro j
  have hs : 0 < s := zero_lt_one.trans_le h.hs
  rcases h.low.1 j with ⟨k,hk⟩ | ⟨w,hw,hcol⟩
  · rw [hc j (by rw [hk]; rfl),zero_mul,abs_zero]
    positivity
  have hh := h.low.coeff_bound hs (o.axis_mem _) hb j
  have hwt : weight s (X j) ≤ s := by
    rw [hcol]
    simp only [weight,entry,test,pow_one]
    exact div_le_self hs.le (one_le_pow₀ (by norm_num))
  rw [abs_mul, hcol]
  exact mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hwt (by norm_num)) (by positivity))) (hz _ hw)
      (abs_nonneg _) (by positivity)

lemma impossible [Nonempty I] (w : List α) (z : I → ℝ)
    (hl : 0 < L) (hr : 0 ≤ R)
    (hz : ∀ i, |z i| ≤ L)
    (he : ∀ v : List α, v.length ≤ M → |∑ i, z i * o.col v i| ≤ R)
    (hbad : L ≤ |∑ i, z i * o.col w i|)
    (hsmall : 4 * (Fintype.card I : ℝ)^2 * s * R < L)
    (hbig : 8 * (Fintype.card I : ℝ)^4 * (w.length + 1) < D) : False := by
  let m : ℝ := Fintype.card I
  have hm : 1 ≤ m := by unfold m; exact_mod_cast Fintype.card_pos (α := I)
  have hd : 0 < D := zero_lt_one.trans_le h.hd
  change 8 * m^4 * (w.length + 1) < D at hbig
  have hw : 4 * m^3 * (w.length+1) ≤ D := by
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hm (show 3 ≤ 4 by decide)) (by positivity : 0 ≤ (w.length : ℝ)+1)
    linarith [show 0 ≤ m^4 * (w.length+1) by positivity]
  obtain ⟨c,hc,hc'⟩ := h.follow w hw
  have hv := h.mix_bound z hr he c hc (h.close_bounded fun i => (hc' i).trans hw)
  have hdiff : |∑ i, z i * mix X c i - ∑ i, z i * o.col w i| * D ≤
      m * (L * (4 * m^3 * (w.length+1))) := by
    rw [← sum_sub_distrib, ← abs_of_pos hd, ← abs_mul, sum_mul]
    apply sum_abs_bound
    intro i
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hd, mul_assoc]
    exact mul_le_mul (hz i) (hc' i) (by positivity) hl.le
  have hstrict : |∑ i, z i * mix X c i - ∑ i, z i * o.col w i| < L/2 := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hdiff, mul_lt_mul_of_pos_right hbig hl]
  have ht := abs_sub_le (∑ i, z i * o.col w i) (∑ i, z i * mix X c i) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  linarith only [hbad,hsmall,hv,hstrict,ht]

end Orbit.Window

theorem short_balance [Nonempty I] (w : List α) (z : I → ℝ)
    (hl : 0 < L) (hr : 0 ≤ R) (hz : ∀ i, |z i| ≤ L)
    (he : ∀ v : List α, v.length ≤ M → |∑ i, z i * o.col v i| ≤ R)
    (hbad : L ≤ |∑ i, z i * o.col w i|)
    (hM : Fintype.card I ≤ M) (hd : 1 ≤ D)
    (hv : (Fintype.card I : ℝ) ^ Fintype.card I < D^(J*J))
    (hsize : (Fintype.card I : ℝ) ^ Fintype.card I < 2 ^ (M - Fintype.card I))
    (hsmall : 4 * (Fintype.card I : ℝ)^2 * D^(2*J) * R < L)
    (hbig : 8 * (Fintype.card I : ℝ)^4 * (w.length + 1) < D) : False := by
  obtain ⟨j,X,_,hj,hx,hy⟩ := common_frame o hM hd hv
  rw [pow_succ] at hy
  have H : o.Window M (D^j) D X := ⟨hx,hy,one_le_pow₀ hd,hd,hM,hsize⟩
  exact H.impossible w z hl hr hz he hbad (lt_of_le_of_lt (by gcongr) hsmall) hbig

end TruthMines.Results.FourRendezvous.Volume
