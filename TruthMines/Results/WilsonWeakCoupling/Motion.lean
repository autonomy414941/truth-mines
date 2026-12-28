module

public import TruthMines.Results.WilsonWeakCoupling.Average
public import TruthMines.Results.WilsonWeakCoupling.Radial

/-!
# Interpolation across one spatial link
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open scoped Quaternion

private theorem parabolic {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    t * (1-t) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg h.1 (sub_nonneg.mpr h.2),
    (mul_le_of_le_one_right h.1 (sub_le_self _ h.1)).trans h.2⟩

private theorem mix_time (R A B : SUN 2) {t u : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖mix R A B t - mix R A B u‖ ≤ 2 * |t-u| * chord A B := by
  have h : |t*(1-t) - u*(1-u)| ≤ |t-u| := by
    rw [show t*(1-t) - u*(1-u) = (t-u)*(1-t-u) by ring, abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  have he : mix R A B t - mix R A B u =
      (t-u) • (quat B - quat A) + quat R * ((t*(1-t) - u*(1-u)) • (quat B - quat A)) := by
    simp only [mix, sub_smul, one_smul, smul_sub, mul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_mul, quat_norm, one_mul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, norm_sub_rev (quat B)]
  unfold chord
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (quat A - quat B))]

private theorem mix_endpoints (R A B C D : SUN 2) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖mix R A B t - mix R C D t‖ ≤ 2 * chord A C + 2 * chord B D := by
  have he : mix R A B t - mix R C D t =
      ((1-t) • (quat A - quat C) + t • (quat B - quat D)) +
        quat R * ((t*(1-t)) • ((quat B - quat D) - (quat A - quat C))) := by
    simp only [mix, smul_sub, mul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_smul_of_nonneg (sub_nonneg.mpr ht.2), norm_smul_of_nonneg ht.1, norm_mul,
    quat_norm, one_mul, norm_smul_of_nonneg (parabolic ht).1, chord, chord]
  have hl := mul_le_of_le_one_left (norm_nonneg ((quat B - quat D) - (quat A - quat C)))
    (parabolic ht).2
  linarith only [hl, norm_sub_le (quat B - quat D) (quat A - quat C),
    mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (quat B - quat D)),
    mul_le_mul_of_nonneg_right ht.1 (norm_nonneg (quat A - quat C))]

private theorem mix_right (R A B U : SUN 2) (t : ℝ) :
    mix R (A * U) (B * U) t = mix R A B t * quat U := by
  simp only [mix, quat_mul, add_mul, smul_mul_assoc, mul_assoc, sub_mul]

private theorem mix_left (R A B Q : SUN 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖mix R (Q*A) (Q*B) t - quat Q * mix R A B t‖ ≤ 2 * chord Q 1 * chord A B := by
  have he : mix R (Q*A) (Q*B) t - quat Q * mix R A B t =
      (quat R * quat Q - quat Q * quat R) * ((t*(1-t)) • (quat B - quat A)) := by
    simp only [mix, quat_mul, mul_sub, mul_add, sub_mul, mul_smul_comm, mul_assoc, smul_sub]
    abel
  have hc : ‖quat R * quat Q - quat Q * quat R‖ ≤ 2 * chord Q 1 := by
    have he' : quat R * quat Q - quat Q * quat R =
        quat R * (quat Q - 1) - (quat Q - 1) * quat R := by
      rw [mul_sub, sub_mul, one_mul, mul_one]; abel
    rw [he']
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, quat_norm, one_mul, mul_one, chord, quat_one, two_mul]
  rw [he, norm_mul, norm_smul_of_nonneg (parabolic ht).1, norm_sub_rev (quat B)]
  exact mul_le_mul hc (mul_le_of_le_one_left (norm_nonneg _) (parabolic ht).2)
    (mul_nonneg (parabolic ht).1 (norm_nonneg _)) (mul_nonneg (by norm_num) (chord_nonneg _ _))

private theorem mix_edge (R A B C D Q U : SUN 2) {t u : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖mix R A B t * quat U - quat Q * mix R C D u‖ ≤
      2 * (chord (A*U) (Q*C) + chord (B*U) (Q*D) +
        |t-u| * chord A B + chord Q 1 * chord A B) := by
  rw [← mix_right]
  let X := Q⁻¹ * (A*U)
  let Y := Q⁻¹ * (B*U)
  have hX : A*U = Q*X := (mul_inv_cancel_left _ _).symm
  have hY : B*U = Q*Y := (mul_inv_cancel_left _ _).symm
  rw [hX, hY, chord_left, chord_left]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (quat Q * mix R X Y t) _).trans
  rw [← mul_sub, norm_mul, quat_norm, one_mul]
  apply (add_le_add (mix_left R X Y Q ht)
    (norm_sub_le_norm_sub_add_norm_sub _ (mix R X Y u) _)).trans
  apply (add_le_add le_rfl
    (add_le_add (mix_time R X Y ht hu) (mix_endpoints R X Y C D hu))).trans
  have h : chord X Y = chord A B := by unfold X Y; rw [chord_left, chord_right]
  rw [h]
  exact le_of_eq (by ring)

theorem sum_quad (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b), sq_nonneg (c-d), sq_nonneg (a+b-(c+d))]

/-- A pointwise bound valid at singular as well as regular rotations.
It can be summed using `choose_rotation`. -/
theorem join_edge (A B C D Q U : SUN 2) {t u : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ S, ∀ R, chord R S ^ 2 * chord (join R A B t * U) (Q * join R C D u) ^ 2 ≤
      16384 * (chord (A*U) (Q*C)^2 + chord (B*U) (Q*D)^2 +
        ((t-u)^2 + chord Q 1 ^ 2) * chord A B ^ 2) := by
  obtain ⟨S,hS⟩ := mix_pole A B ht
  refine ⟨S, fun R => ?_⟩
  have hj := radial_bound (join R A B t * U) (Q * join R C D u)
    (norm_nonneg (mix R A B t)) (norm_nonneg (mix R C D u))
  rw [quat_mul, quat_mul, ← smul_mul_assoc, ← mul_smul_comm] at hj
  simp only [join, radius_project] at hj
  let a := chord (A*U) (Q*C)
  let b := chord (B*U) (Q*D)
  let c := |t-u| * chord A B
  let d := chord Q 1 * chord A B
  have h : chord R S * chord (join R A B t * U) (Q * join R C D u) ≤
      64 * (a+b+c+d) := by
    have h₀ := mul_le_mul_of_nonneg_right (hS R)
      (chord_nonneg (join R A B t * U) (Q * join R C D u))
    unfold join at h₀ ⊢
    unfold a b c d
    linarith only [h₀,hj,mix_edge R A B C D Q U ht hu]
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (chord_nonneg _ _) (chord_nonneg _ _)) h 2).trans ?_
  calc
    _ ≤ 16384 * (a^2+b^2+c^2+d^2) := by linarith only [sum_quad a b c d]
    _ = _ := by unfold a b c d; rw [mul_pow, sq_abs]; ring

end TruthMines.WilsonWeakCoupling
