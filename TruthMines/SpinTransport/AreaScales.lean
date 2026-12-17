import TruthMines.SpinTransport.LocalizedTail
import TruthMines.SpinTransport.Scales

/-!
# Evolution of the test on the two time intervals

Write b=2^r, y=2^h with y² ≤ b. The short ramp has width b^8 and
the large window length b^14. Up to time b^8 use spatial cancellation.
Afterwards use time subdivision into pieces of length b^8, all the way
to time T=b^10 y². No assumption on short ramps beyond b^8 is needed.
-/

open Matrix Real
noncomputable section
namespace TruthMines.SpinTransport

structure AreaScale (n p m l r h : ℕ) (b y : ℝ) : Prop where
  large : 100 ≤ r
  half : 2*h ≤ r
  base : b = 2^r
  extra : y = 2^h
  wide : (m:ℝ) = b^14
  short : (l:ℝ) = b^8
  left : 64*l ≤ p
  right : p+6*m+65*l < n

/-- Only the short-ramp fluctuations up to their own width in time. -/
def ShortRamps (n p m l r : ℕ) (b y : ℝ) :=
  ∀ j ≤ 8*r, Quiet n p m l r b (2^j) (b/y^2 * √((2:ℝ)^j))

namespace AreaScale
variable {n p m l r h : ℕ} {b y : ℝ} (S : AreaScale n p m l r h b y)

include S

theorem big : 2^30 ≤ b := by
  rw [S.base]
  exact pow_le_pow_right₀ (by norm_num) (le_trans (by norm_num : 30 ≤ 100) S.large)

theorem one : 1 ≤ b := by linarith [S.big]

theorem yone : 1 ≤ y := by rw [S.extra]; exact one_le_pow₀ (by norm_num)

theorem ysq : y^2 ≤ b := by
  rw [S.extra, S.base, ← pow_mul, Nat.mul_comm h]
  exact pow_le_pow_right₀ (by norm_num) S.half

theorem mpos : 0 < m := by
  have hh : 0 < (m:ℝ) := by rw [S.wide]; have := S.one; positivity
  exact_mod_cast hh

theorem lbig : 2 ≤ l := by
  have hl : (2:ℝ) ≤ l := by
    rw [S.short]
    exact (by linarith [S.big] : (2:ℝ) ≤ b).trans (le_self_pow₀ S.one (by norm_num))
  exact_mod_cast hl

theorem ordered : l ≤ m := by
  have h' : (l:ℝ) ≤ m := by
    rw [S.short, S.wide]
    exact pow_le_pow_right₀ S.one (by norm_num)
  exact_mod_cast h'

theorem square : m ≤ l^2 := by
  have h' : (m:ℝ) ≤ (l:ℝ)^2 := by
    rw [S.short, S.wide, ← pow_mul]
    exact pow_le_pow_right₀ S.one (by norm_num)
  exact_mod_cast h'

theorem first_time : (2:ℝ)^(8*r) = b^8 := by rw [S.base, ← pow_mul, Nat.mul_comm]

theorem last_time : (2:ℝ)^(10*r+2*h) = (b^5*y)^2 := by
  rw [S.base, S.extra, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add]
  rw [show r*(5*2) = 10*r by omega, show h*2 = 2*h by omega]

theorem step_small {t w : ℝ} (ht : 0 < t) (ht' : t ≤ l) (hw : 1 ≤ w)
    (hq : Quiet n p m l r b t w) :
    size (step (generator n) t (test n p m l)) ≤ 6*b^16*t + 64*b^20*w := by
  have hb := S.one
  have hn := S.right
  refine (local_step ht ht' (by omega) S.left S.lbig S.square S.mpos S.large S.base hw
    S.short S.wide.le hq).trans_eq ?_
  rw [S.wide, S.short, show b^14*b^8 = (b^11)^2 by ring, sqrt_sq (by positivity)]
  ring

private lemma first_interval (hq : ShortRamps n p m l r b y) {j : ℕ} (hj : j ≤ 8*r) :
    size (step (generator n) (2^j) (test n p m l)) * y^2 ≤ 70 * b^21 * √((2:ℝ)^j) := by
  have hb := S.one
  have hy := S.yone
  have hy0 : 0 < y := by linarith
  have ht := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans_eq S.first_time
  have hw := one_le_mul_of_one_le_of_one_le ((one_le_div (by positivity : 0 < y^2)).mpr S.ysq)
    (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)))
  have hu := mul_le_mul_of_nonneg_right
    (S.step_small (by positivity) (ht.trans_eq S.short.symm) hw (hq j hj)) (sq_nonneg y)
  have he : √((2:ℝ)^j) ≤ b^4 :=
    (sqrt_le_sqrt ht).trans_eq (by rw [show b^8 = (b^4)^2 by ring, sqrt_sq (by positivity)])
  have ht' : (2:ℝ)^j ≤ b^4 * √((2:ℝ)^j) := by
    exact (Real.mul_self_sqrt (by positivity)).symm.le.trans
      (mul_le_mul_of_nonneg_right he (by positivity))
  refine hu.trans ?_
  rw [add_mul, mul_assoc (64*b^20), mul_right_comm (b/y^2), div_mul_cancel₀ _ (by positivity)]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht'
    (by positivity : 0 ≤ 6*b^16)) S.ysq (sq_nonneg _) (by positivity)) le_rfl).trans_eq ?_
  ring

private lemma second_interval (hq : ShortRamps n p m l r b y) {j : ℕ} (hj : 8*r ≤ j) :
    size (step (generator n) (2^j) (test n p m l)) * y^2 ≤ 70 * b^17 * 2^j := by
  have hb := S.one
  induction j, hj using Nat.le_induction with
  | base =>
    exact (S.first_interval hq le_rfl).trans_eq (by
      rw [S.first_time, show b^8 = (b^4)^2 by ring, sqrt_sq (by positivity)]
      ring)
  | succ j _ ih =>
    rw [pow_succ', step_twice]
    refine (mul_le_mul_of_nonneg_right (size_add ..) (sq_nonneg _)).trans ?_
    rw [size_flow (generator_adj n)]
    linarith only [ih]

theorem step_all (hq : ShortRamps n p m l r b y) {j : ℕ} (hj : j ≤ 10*r+2*h) :
    size (step (generator n) (2^j) (test n p m l)) * y ≤ 70 * b^22 * √((2:ℝ)^j) := by
  have hb := S.one
  have hy := S.yone
  apply (mul_le_mul_iff_left₀ (by linarith : 0 < y)).mp
  rw [mul_assoc, ← pow_two]
  rcases le_total j (8*r) with hh | hh
  · refine (S.first_interval hq hh).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hy))
    gcongr
    norm_num
  have ht := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans_eq S.last_time
  have he : √((2:ℝ)^j) ≤ b^5*y := (sqrt_le_sqrt ht).trans_eq (sqrt_sq (by positivity))
  have ht' : (2:ℝ)^j ≤ b^5*y * √((2:ℝ)^j) := by
    exact (Real.mul_self_sqrt (by positivity)).symm.le.trans
      (mul_le_mul_of_nonneg_right he (by positivity))
  exact (S.second_interval hq hh).trans
    ((mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 70*b^17)).trans_eq (by ring))

end AreaScale
end TruthMines.SpinTransport
