module

public import TruthMines.EvenSlicing.Envelope

/-!
# The dual gap controls active sites
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

variable {d m : ℕ}

lemma twice_pow (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    2 * a^(m+1) ≤ (2*a)^(m+1) := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    simpa using pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (show 1 ≤ m+1 by omega))
    (pow_nonneg ha _)

namespace Envelope

variable (E : Envelope d m)

private lemma fee_lb (x : Space d) (i : Label d) :
    2 * (2 * radius x i)^(m+1) ≤ fee m x i := by
  rw [fee, show (4:ℝ) * radius x i = 2 * (2 * radius x i) by ring]
  exact twice_pow _ (mul_nonneg (by norm_num) (radius_nonneg x i)) _

lemma gap_lb (x : Space d) :
    (2 * radius x (E.lo x))^(m+1) + (2 * radius x (E.hi x))^(m+1) ≤ E.gap x := by
  generalize hi : E.lo x = i
  generalize hk : E.hi x = k
  have ha := radius_nonneg x i
  have hb := radius_nonneg x k
  have h : E.left i - E.right k ≤
      (2 * radius x i)^(m+1) + (2 * radius x k)^(m+1) := by
    refine (E.compatible x i k).trans ?_
    rcases le_total (radius x i) (radius x k) with he|he
    · exact le_add_of_nonneg_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity)
  rw [gap, U, L, hi, hk, upper, lower]
  linarith [fee_lb (m := m) x i, fee_lb (m := m) x k]

lemma gap_nn (x : Space d) : 0 ≤ E.gap x := by
  have hi := radius_nonneg x (E.lo x)
  have hk := radius_nonneg x (E.hi x)
  exact (le_trans (by positivity) (E.gap_lb x))

lemma active {x : Space d} {R : ℝ} (hR : 0 ≤ R) (hx : E.gap x ≤ (2*R)^(m+1)) :
    radius x (E.lo x) ≤ R ∧ radius x (E.hi x) ≤ R := by
  have h := (E.gap_lb x).trans hx
  have hi := radius_nonneg x (E.lo x)
  have hk := radius_nonneg x (E.hi x)
  have e : ∀ a : ℝ, (2*a)^(m+1) ≤ (2*R)^(m+1) → a ≤ R :=
    fun a ha => by linarith [le_of_pow_le_pow_left₀ (by omega) (by positivity) ha]
  exact ⟨e _ ((le_add_of_nonneg_right (by positivity)).trans h),
    e _ ((le_add_of_nonneg_left (by positivity)).trans h)⟩

lemma zero_out {x : Space d} (hx : 3 ≤ ‖x‖) : E.gap x = 0 ∧ E.midpoint x = 0 := by
  have h1 := E.U_le x none
  have h2 := E.le_L x none
  simp only [upper, lower, left, right, fee, radius, max_eq_left (sub_nonpos.mpr hx),
    mul_zero, zero_pow (Nat.succ_ne_zero m), add_zero, sub_zero] at h1 h2
  have h := E.gap_nn x
  unfold gap at h
  unfold gap midpoint
  constructor <;> linarith

lemma gap_ub (x : Space d) : E.gap x ≤ 24^(m+1) := by
  have h1 := E.U_le x none
  have h2 := E.le_L x none
  have he : fee m x none ≤ 12^(m+1) := by
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (radius_nonneg x none))
    simp only [radius]
    linarith [max_le (by norm_num : (0:ℝ) ≤ 3) (by linarith [norm_nonneg x] : 3 - ‖x‖ ≤ 3)]
  simp only [upper, lower, left, right] at h1 h2
  have e := twice_pow 12 (by norm_num) m
  norm_num at e
  unfold gap
  linarith

lemma gap_transfer {x y : Space d} {R h : ℝ} (hR : 0 ≤ R)
    (hx : E.gap x ≤ (2*R)^(m+1)) (hxy : dist x y ≤ h) :
    E.gap y ≤ (16*(R+h))^(m+1) := by
  have hh := dist_nonneg.trans hxy
  obtain ⟨hi,hk⟩ := E.active hR hx
  have e (i : Label d) (he : radius x i ≤ R) :
      fee m y i - fee m x i ≤ (4*(R+h))^(m+1) := by
    refine (sub_le_self _ (pow_nonneg (mul_nonneg (by norm_num) (radius_nonneg x i)) _)).trans ?_
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (radius_nonneg y i))
      (by linarith [radius_add x y i]) _
  have h1 := E.U_le y (E.hi x)
  have h2 := E.le_L y (E.lo x)
  unfold gap U L upper lower at hx
  unfold upper at h1
  unfold lower at h2
  have t := twice_pow (4*(R+h)) (by positivity) m
  have t' := twice_pow (2*(4*(R+h))) (by positivity) m
  have a : (2*R)^(m+1) ≤ (4*(R+h))^(m+1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [show 16*(R+h) = 2*(2*(4*(R+h))) by ring, gap]
  linarith [e _ hi, e _ hk, pow_nonneg (by positivity : 0 ≤ 4*(R+h)) (m+1)]

end Envelope

end TruthMines.EvenSlicing
