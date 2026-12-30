module

public import TruthMines.Results.EvenSlicing.Envelope

/-!
# The dual gap controls active sites
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

variable {d m : ℕ}

lemma twice_pow (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    2 * a^(m+1) ≤ (2*a)^(m+1) := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    simpa using pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (show 1 ≤ m+1 by omega))
    (pow_nonneg ha _)

open TruthMines.Core.Analysis.TransportDual

namespace Envelope

variable {P : Gauge} (E : Envelope d m P)

private lemma fee_lb (x : Space d) (i : Label d) :
    2 * P.cost (2 * radius x i) ≤ fee m x i P := by
  rw [fee, show (4:ℝ) * radius x i = 2 * (2 * radius x i) by ring]
  exact P.double (mul_nonneg (by norm_num) (radius_nonneg x i))

lemma gap_lb (x : Space d) :
    P.cost (2 * radius x (E.lo x)) + P.cost (2 * radius x (E.hi x)) ≤ E.gap x := by
  generalize hi : E.lo x = i
  generalize hk : E.hi x = k
  have ha := radius_nonneg x i
  have hb := radius_nonneg x k
  have h : E.left i - E.right k ≤
      P.cost (2 * radius x i) + P.cost (2 * radius x k) := by
    refine (E.compatible x i k).trans ?_
    rcases le_total (radius x i) (radius x k) with he|he
    · exact le_add_of_nonneg_of_le (P.nonneg (by positivity))
        (P.mono (by positivity) (by linarith))
    · exact le_add_of_le_of_nonneg (P.mono (by positivity) (by linarith))
        (P.nonneg (by positivity))
  rw [gap, U, L, hi, hk, upper, lower]
  linarith [fee_lb (P := P) (m := m) x i, fee_lb (P := P) (m := m) x k]

lemma gap_nn (x : Space d) : 0 ≤ E.gap x := by
  have hi := radius_nonneg x (E.lo x)
  have hk := radius_nonneg x (E.hi x)
  exact (add_nonneg (P.nonneg (by positivity)) (P.nonneg (by positivity))).trans (E.gap_lb x)

lemma active {x : Space d} {R : ℝ} (hR : 0 ≤ R) (hx : E.gap x ≤ P.cost (2*R)) :
    radius x (E.lo x) ≤ R ∧ radius x (E.hi x) ≤ R := by
  have h := (E.gap_lb x).trans hx
  have hi := radius_nonneg x (E.lo x)
  have hk := radius_nonneg x (E.hi x)
  have e : ∀ a : ℝ, P.cost (2*a) ≤ P.cost (2*R) → a ≤ R :=
    fun a ha => le_of_not_gt (fun h => ha.not_gt (P.strict (by positivity) (by linarith)))
  exact ⟨e _ ((le_add_of_nonneg_right (P.nonneg (by positivity))).trans h),
    e _ ((le_add_of_nonneg_left (P.nonneg (by positivity))).trans h)⟩

lemma zero_out {x : Space d} (hx : 3 ≤ ‖x‖) : E.gap x = 0 ∧ E.midpoint x = 0 := by
  have h1 := E.U_le x none
  have h2 := E.le_L x none
  simp only [upper, lower, left, right, fee, radius, max_eq_left (sub_nonpos.mpr hx),
    mul_zero, P.zero, add_zero, sub_zero] at h1 h2
  have h := E.gap_nn x
  unfold gap at h
  unfold gap midpoint
  constructor <;> linarith

lemma gap_ub (x : Space d) : E.gap x ≤ P.cost 24 := by
  have h1 := E.U_le x none
  have h2 := E.le_L x none
  have he : fee m x none P ≤ P.cost 12 := by
    apply P.mono (mul_nonneg (by norm_num) (radius_nonneg x none))
    simp only [radius]
    linarith [max_le (by norm_num : (0:ℝ) ≤ 3) (by linarith [norm_nonneg x] : 3 - ‖x‖ ≤ 3)]
  simp only [upper, lower, left, right] at h1 h2
  have e := P.double (by norm_num : (0:ℝ) ≤ 12)
  norm_num at e
  unfold gap
  linarith

lemma gap_transfer {x y : Space d} {R h : ℝ} (hR : 0 ≤ R)
    (hx : E.gap x ≤ P.cost (2*R)) (hxy : dist x y ≤ h) :
    E.gap y ≤ P.cost (16*(R+h)) := by
  have hh := dist_nonneg.trans hxy
  obtain ⟨hi,hk⟩ := E.active hR hx
  have e (i : Label d) (he : radius x i ≤ R) :
      fee m y i P - fee m x i P ≤ P.cost (4*(R+h)) := by
    refine (sub_le_self _ (P.nonneg (mul_nonneg (by norm_num) (radius_nonneg x i)))).trans ?_
    exact P.mono (mul_nonneg (by norm_num) (radius_nonneg y i))
      (by linarith [radius_add x y i])
  have h1 := E.U_le y (E.hi x)
  have h2 := E.le_L y (E.lo x)
  unfold gap U L upper lower at hx
  unfold upper at h1
  unfold lower at h2
  have t := P.double (by positivity : 0 ≤ 4*(R+h))
  have t' := P.double (by positivity : 0 ≤ 2*(4*(R+h)))
  have a : P.cost (2*R) ≤ P.cost (4*(R+h)) := P.mono (by positivity) (by linarith)
  rw [show 16*(R+h) = 2*(2*(4*(R+h))) by ring, gap]
  linarith [e _ hi, e _ hk, P.nonneg (by positivity : 0 ≤ 4*(R+h))]

end Envelope

end TruthMines.EvenSlicing
