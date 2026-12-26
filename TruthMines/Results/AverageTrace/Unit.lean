module

public import TruthMines.Results.AverageTrace.Pivot

/-!
# Normalized complex amplitudes and short rotations
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {a b c t u δ E B L : ℝ} {z v q w α β γ : ℂ}

lemma mul_star (hz : ‖z‖ = 1) : z*conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  norm_num

lemma star_mul (hz : ‖z‖ = 1) : conj z*z = 1 := by rw [mul_comm,mul_star hz]

lemma unit_dist (hw : ‖w‖ = 1) (z : ℂ) : ‖1-z*conj w‖ = ‖w-z‖ := by
  rw [← mul_one ‖1-z*conj w‖,← hw,← norm_mul,sub_mul,one_mul,mul_assoc,star_mul hw,mul_one]

lemma turn_dist (hz : ‖z‖ = 1) (w : ℂ) : ‖z-w*z‖ = ‖1-w‖ := by
  rw [show z-w*z = (1-w)*z by ring,norm_mul,hz,mul_one]

def direction (z : ℂ) := z / ‖z‖

lemma dir_norm (hz : 0 < ‖z‖) : ‖direction z‖ = 1 := by
  rw [direction,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,div_self hz.ne']

lemma dir_mul (z w : ℂ) : direction (z*w) = direction z*direction w := by
  rw [direction,direction,direction,norm_mul,Complex.ofReal_mul,mul_div_mul_comm]

lemma dir_conj (z : ℂ) : direction (conj z) = conj (direction z) := by
  rw [direction,direction,Complex.norm_conj,map_div₀,Complex.conj_ofReal]

lemma norm_dir (hz : 0 < ‖z‖) : (‖z‖:ℂ)*direction z = z := by
  rw [direction,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]

lemma half_rotation (hz : ‖z‖ = 1) (hf : ‖1-z‖ ≤ 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w*w = z ∧ ‖1-w‖ ≤ (3/4)*‖1-z‖ := by
  have he := parallelogram_law_with_norm ℂ (1:ℂ) z
  rw [norm_one,hz] at he
  have hp : 0 < ‖1+z‖ := by nlinarith [norm_nonneg (1-z),norm_nonneg (1+z)]
  let w := direction (1+z)
  have hw : ‖w‖ = 1 := dir_norm hp
  have hh : z*conj w = w := by
    unfold w
    have hdz : direction z = z := by simp [direction,hz]
    rw [← dir_conj]
    calc
      _ = direction (z*conj (1+z)) := by rw [dir_mul,hdz]
      _ = _ := by
        rw [show z*conj (1+z) = 1+z by rw [map_add,map_one,mul_add,mul_one,mul_star hz,add_comm]]
  have hs : w*w = z := by rw [← hh,show z*conj w*(z*conj w) = z*(conj w*(z*conj w)) by ring,
    hh,star_mul hw,mul_one]
  have hr : 0 ≤ w.re := by
    unfold w direction
    rw [Complex.div_ofReal_re,Complex.add_re,Complex.one_re]
    apply div_nonneg _ hp.le
    have := Complex.abs_re_le_norm z
    linarith [(abs_le.mp (this.trans_eq hz)).1]
  have hl : 4/3 ≤ ‖1+w‖ := by
    have hm := Complex.normSq_add 1 w
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      one_mul,Complex.conj_re,norm_one,hw] at hm
    nlinarith [norm_nonneg (1+w)]
  refine ⟨w,hw,hs,?_⟩
  rw [← hs,show 1-w*w = (1-w)*(1+w) by ring,norm_mul]
  nlinarith [norm_nonneg (1-w)]

end

end TruthMines.Results.AverageTrace
