module

public import TruthMines.Results.AverageTrace.Error

/-!
# A polylogarithmic choice of source and read lengths
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

open Filter

variable {p : Parameter} {c s m : ℕ}

/-- All restrictions on the size of s depend only on the deletion probability. -/
structure Large (p : Parameter) (c s : ℕ) : Prop where
  size : 192 ≤ (s:ℝ)
  head : (↑(2*s^40:ℕ):ℝ) ≤ exp s
  ratio : 3 ≤ c * rate p
  width : c^2 ≤ s
  signal : 192 ≤ (s:ℝ) * ((exp (1-(c:ℝ)) - exp (-(c:ℝ)))/2)^2
  noise : 16 ≤ (s:ℝ) * (rate p * p.d)
  count : 160 ≤ (s:ℝ) * (rate p)^2

lemma eventual_mul {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ s : ℕ in atTop, b ≤ s*a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  filter_upwards [eventually_ge_atTop n] with s hs
  rw [← div_le_iff₀ ha]
  exact hn.le.trans (Nat.cast_le.mpr hs)

lemma large_eventually (p : Parameter) : ∃ c : ℕ, ∀ᶠ s : ℕ in atTop, Large p c s := by
  obtain ⟨c,hc⟩ := exists_nat_gt (3 / rate p)
  have he : 0 < (exp (1-(c:ℝ)) - exp (-(c:ℝ)))/2 :=
    half_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith)))
  have hp := rate_pos p
  refine ⟨c,?_⟩
  have hh : ∀ᶠ s : ℕ in atTop, (↑(2*s^40:ℕ):ℝ) ≤ exp s := by
    have hu := (tendsto_exp_div_pow_atTop 40).comp tendsto_natCast_atTop_atTop
    filter_upwards [hu.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with s h hs
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    exact (le_div_iff₀ (by positivity : 0 < (s:ℝ)^40)).mp h
  filter_upwards [eventually_ge_atTop 192,hh,eventually_ge_atTop (c^2),
    eventual_mul (pow_pos he 2) 192,eventual_mul (mul_pos hp p.pos) 16,
    eventual_mul (pow_pos hp 2) 160] with s hs hh' hw hx hy hz
  exact ⟨by exact_mod_cast hs,hh',((div_lt_iff₀ hp).mp hc).le,hw,hx,hy,hz⟩

namespace Large

variable (h : Large p c s)
include h

lemma pos : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith [h.size])

lemma c_pos : 0 < c := by
  by_contra! hz
  have hc := h.ratio
  rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_mul] at hc
  norm_num at hc

def marker : Marker p := ⟨c,c*(s^2)^2,Nat.mul_pos h.c_pos (by have := h.pos; positivity),h.ratio⟩

lemma size_le : s^2*h.marker.C ≤ s^7 := by
  calc
    _ = c^2 * s^6 := by simp only [Marker.C,marker]; ring
    _ ≤ s * s^6 := Nat.mul_le_mul_right _ h.width
    _ = _ := by ring

lemma monotone {i j : ℕ} (hij : i ≤ j) : s^i ≤ s^j := Nat.pow_le_pow_right h.pos hij

lemma scale_room : 2*s^40 < s^68 := by
  have hs : 2 < s := by exact_mod_cast (show (2:ℝ) < s by linarith [h.size])
  exact (Nat.mul_lt_mul_of_pos_right hs (pow_pos h.pos 40)).trans_le
    (by rw [← pow_succ']; exact h.monotone (by decide))

lemma scale_smooth :
    4 * (↑(2*(s^2*h.marker.C):ℕ):ℝ)^2 ≤ variance p (s^15) := by
  have hp := rate_pos p
  have hd := p.pos
  calc
    _ ≤ 4 * (2*(s:ℝ)^7)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 2 h.size_le) _) (by norm_num)
    _ = 16 * (s:ℝ)^14 := by ring
    _ ≤ ((s:ℝ) * (rate p * p.d)) * (s:ℝ)^14 :=
      mul_le_mul_of_nonneg_right h.noise (by positivity)
    _ ≤ _ := by
      unfold variance
      rw [Nat.cast_pow]
      nlinarith [mul_pos hp hd]

lemma scale_window (hm : m ≤ s) :
    (↑(m*s^15 + m*(2*(s^2*h.marker.C)) + 2*(s^2*h.marker.C) + s^66:ℕ):ℝ) ≤
      rate p / 2 * ↑(s^68) := by
  have hv := h.monotone (show 7 ≤ 66 by decide)
  have hu : m*s^15 ≤ s^66 := (Nat.mul_le_mul_right _ hm).trans
    (by rw [← pow_succ']; exact h.monotone (by decide))
  have hw : m*(2*(s^2*h.marker.C)) ≤ 2*s^66 := by
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul hm h.size_le).trans
      (by rw [← pow_succ']; exact h.monotone (by decide))
  have hb : m*s^15 + m*(2*(s^2*h.marker.C)) + 2*(s^2*h.marker.C) + s^66 ≤
      6*s^66 := by have := h.size_le; omega
  have hr : 12 ≤ (s:ℝ)*rate p := by
    have hh := mul_le_of_le_one_right (rate_pos p).le p.lt.le
    nlinarith [h.noise,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) s)]
  refine ((Nat.cast_le (α := ℝ)).mpr hb).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_pow]
  have ht := Nat.cast_le (α := ℝ) |>.mpr (h.monotone (show 67 ≤ 68 by decide))
  simp only [Nat.cast_pow] at ht
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (s:ℝ)^66 by positivity),
    mul_le_mul_of_nonneg_left ht (rate_pos p).le]

end Large

end

end TruthMines.Results.AverageTrace
