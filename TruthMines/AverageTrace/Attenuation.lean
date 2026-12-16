module

public import TruthMines.AverageTrace.Packet

/-!
# Attenuation outside the retained band
-/

@[expose] public section

namespace TruthMines.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}
variable {W : ℕ → ℝ}
variable {S U : List Tone} {T : Tone}
variable {G : List Gate} {g₀ : Gate}
variable {A C D : Curve} {ν : ℂ}
variable {M : ℝ}
variable {o h₀ D₀ J : ℕ}

structure BoxWidth (b : ℝ) (l : ℕ) : Prop where
  pos : 0 < b
  width : 0 < l
  lower : 1/100 ≤ b*l
  upper : b*l ≤ 1/50

lemma exp_shift (ht : |t| ≤ 1) : |1-exp t| ≤ 3*|t| := by
  have he := (exp_le_exp.mpr (abs_le.mp ht).2).trans exp_one_lt_three.le
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  have hu := mul_le_mul_of_nonneg_right he (abs_nonneg t)
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right (le_abs_self t) (exp_pos t).le],
    by linarith [add_one_le_exp t,neg_le_abs t,abs_nonneg t]⟩

lemma BoxWidth.tilt (h : BoxWidth b l) (ht : |t| ≤ 4*b) : |t| * l ≤ 1/10 := by
  linarith [h.upper,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) l)]

lemma BoxWidth.radial (h : BoxWidth b l) (ht : |t| ≤ 4*b) (hz : ‖z‖ = 1)
    (hi : i ≤ l) : ‖((exp t:ℂ)*conj z)^i‖ ≤ exp (1/10) := by
  rw [norm_pow,norm_mul,Complex.norm_conj,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),← exp_nat_mul,exp_le_exp,mul_comm]
  exact (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)
    (abs_nonneg _)).trans (h.tilt ht)

lemma BoxWidth.mean (h : BoxWidth b l) (ht : |t| ≤ 4*b) (hz : ‖z‖ = 1) :
    ‖boxMean l (exp t*conj z)‖ ≤ exp (1/10) := by
  have hl := h.width
  rw [boxMean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm (exp (1/10))]
  exact sum_norm_range fun _ hi => h.radial ht hz hi.le

lemma BoxWidth.distance (h : BoxWidth b l) (ht : |t| ≤ 4*b) (hz : ‖z‖ = 1)
    (hf : 10^6*b ≤ ‖1-z‖) : 900000*b ≤ ‖(exp t:ℂ)*conj z-1‖ := by
  have hl : (1:ℝ) ≤ l := by exact_mod_cast h.width
  have ht' : |t| ≤ 1 := by
    linarith [h.tilt ht,le_mul_of_one_le_right (abs_nonneg t) hl]
  have hh := norm_sub_le_norm_sub_add_norm_sub (conj z) ((exp t:ℂ)*conj z) 1
  rw [norm_sub_rev (conj z) 1,freq_conj,show conj z-(exp t:ℂ)*conj z =
      ((1-exp t:ℝ):ℂ)*conj z by push_cast; ring,norm_mul,Complex.norm_conj,hz,mul_one,
    Complex.norm_real,Real.norm_eq_abs] at hh
  linarith [exp_shift ht',h.pos]

lemma BoxWidth.high (h : BoxWidth b l) (ht : |t| ≤ 4*b) (hz : ‖z‖ = 1)
    (hf : 10^6*b ≤ ‖1-z‖) : ‖boxMean l (exp t*conj z)‖ ≤ exp (-7) := by
  let v := (exp t:ℂ)*conj z
  have hd : 900000*b ≤ ‖v-1‖ := h.distance ht hz hf
  have hb := h.pos
  have hl := h.width
  have hv : v ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (by linarith : 0 < ‖v-1‖))
  have he : exp (7:ℝ) ≤ 2187 := by
    have hh := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 7
    rw [← exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have hh : ‖v^l-1‖ ≤ 4 := by
    have hu : ‖v^l‖ ≤ exp (1/10) := h.radial ht hz le_rfl
    linarith [norm_sub_le (v^l) 1,norm_one (α := ℂ),exp_one_lt_three,
      exp_le_exp.mpr (by norm_num : (1:ℝ)/10 ≤ 1)]
  have hw : 9000 ≤ ‖v-1‖*l := by
    linarith [h.lower,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) l)]
  change ‖boxMean l v‖ ≤ _
  rw [boxMean,geom_sum_eq hv,norm_div,norm_div,Complex.norm_natCast,div_div,
    exp_neg]
  exact (div_le_div₀ (by norm_num) hh (by norm_num) hw).trans (by
    rw [← one_div,div_le_div_iff₀ (by norm_num) (exp_pos _)]
    linarith)

end

end TruthMines.AverageTrace
