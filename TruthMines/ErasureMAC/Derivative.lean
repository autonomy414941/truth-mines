module

public import TruthMines.ErasureMAC.Odds

/-!
# The derivative of the binary entropy through the erasure probability
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureMAC

open Finset Function Real
open scoped Classical

variable {s : ℕ} {x : ℝ}

def erased (s : ℕ) (x : ℝ) := 1-(x^s+(1-x)^s)
def lead (s : ℕ) (x : ℝ) := s * (x^(s-1)-(1-x)^(s-1))
def gap (s : ℕ) (x : ℝ) := log (erased s x) - s * middle (s-1) x

theorem erased_pos (hs : 2 ≤ s) (hx : 0 < x) (hu : x < 1) : 0 < erased s x := by
  have he {t : ℝ} (ht : 0 < t) (ht' : t < 1) : t^s < t :=
    (pow_le_pow_of_le_one ht.le ht'.le hs).trans_lt (by nlinarith)
  have hy := he (show 0 < 1-x by linarith) (show 1-x < 1 by linarith)
  unfold erased
  linarith [he hx hu]

theorem lead_pos (hs : 2 ≤ s) (hx : 1/2 < x) (hu : x < 1) : 0 < lead s x :=
  mul_pos (Nat.cast_pos.mpr (by omega))
    (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)))

theorem erased_deriv (s : ℕ) (x : ℝ) : HasDerivAt (erased s) (-lead s x) x := by
  have h := (hasDerivAt_id' x).fun_pow s
  have h' := ((hasDerivAt_id' x).const_sub 1).fun_pow s
  convert (h.add h').const_sub 1 using 1
  · rfl
  unfold lead
  ring

theorem erased_anti (hs : 2 ≤ s) : StrictAntiOn (erased s) (Set.Ioo (1/2) 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _)
    (f' := fun t ↦ -lead s t) (by unfold erased; fun_prop) ?_ ?_ <;> rw [isOpen_Ioo.interior_eq]
  · exact fun t _ ↦ (erased_deriv _ _).hasDerivWithinAt
  exact fun t ht ↦ neg_neg_of_pos (lead_pos hs ht.1 ht.2)

theorem gap_anti (hs : 3 ≤ s) : StrictAntiOn (gap s) (Set.Ioo (1/2) 1) := by
  intro x hx y hy hxy
  have he := log_lt_log (erased_pos (s := s) (by omega) (by linarith [hy.1]) hy.2)
    (erased_anti (by omega) hx hy hxy)
  have hh := mul_le_mul_of_nonneg_left
    (middle_mono (m := s-1) (by omega) hx hy hxy.le) (Nat.cast_nonneg (α := ℝ) s)
  unfold gap
  linarith

theorem middle_id {m : ℕ} (hm : 1 ≤ m) (hx : 1/2 < x) (hu : x < 1) :
    (x^m-(1-x)^m) * middle m x = x^m * log x - (1-x)^m * log (1-x) := by
  have hp : 0 < x := by linarith
  have hy : 0 < 1-x := by linarith
  have hd := sub_ne_zero.mpr (odds_power hx hu hm).ne'
  have he : (x^m-(1-x)^m)/((x/(1-x))^m-1) = (1-x)^m := by
    rw [div_eq_iff hd,div_pow]
    field_simp
  unfold middle
  rw [log_div hp.ne' hy.ne',mul_add, ← mul_div_assoc, mul_div_right_comm,he]
  ring

theorem binary_continuous (s : ℕ) : Continuous (binary s) := by unfold binary; fun_prop

theorem binary_deriv (hs : 2 ≤ s) (hx : 1/2 < x) (hu : x < 1) :
    HasDerivAt (binary s) (lead s x * gap s x) x := by
  have hp : 0 < x := by linarith
  have hy : 0 < 1-x := by linarith
  have h1 := (hasDerivAt_negMulLog (erased_pos hs hp hu).ne').comp x (erased_deriv s x)
  have h2 := (hasDerivAt_negMulLog (pow_pos hp s).ne').comp x ((hasDerivAt_id' x).fun_pow s)
  have h3 := (hasDerivAt_negMulLog (pow_pos hy s).ne').comp x
    (((hasDerivAt_id' x).const_sub 1).fun_pow s)
  convert (h1.add h2).add h3 using 1
  · rfl
  simp only [lead,gap,log_pow]
  linear_combination -(s:ℝ)^2 * middle_id (m := s-1) (by omega) hx hu

end TruthMines.ErasureMAC
