import TruthMines.SpinTransport.Profile
import TruthMines.SpinTransport.Shift

/-!
# Exact cancellation of the finite-width correction

Slide a trapezoid by d sites. For separated ramps the squared difference
is twice the squared size of d overlapping blocks. When the ramp width
grows by one, each of the d² ordered block pairs gains exactly one site
of intersection, as long as the original width was at least d.
-/

open Matrix Finset
noncomputable section
namespace TruthMines.SpinTransport
open Axis

variable {n k l d L K : ℕ}

theorem box_join (n : ℕ) (a : Axis) (p k m l : ℕ) :
    box n a p (k+m) l = box n a p k l + box n a (p+k) m l := by
  simp only [box, sum_range_add, Nat.add_assoc]

private lemma shift_box (n k l d : ℕ) :
    box n z d k l - box n z 0 k l = box n z k d l - box n z 0 d l := by
  have hh := box_join n z 0 d k l
  rw [Nat.add_comm d k, box_join, zero_add, zero_add] at hh
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ← hh, add_comm])

private lemma gap_sq (h : d+k+l < n) :
    size (box n z d k l - box n z 0 k l)^2 = 2 * (weight k l 0 - weight k l d) := by
  have he (p : ℕ) (hp : p ≤ d) : pair (box n z p k l) (box n z p k l) = weight k l 0 :=
    static_pair z (by omega) 0
  have hx := static_pair z (by omega : 0+k+l < n) d
  rw [zero_add] at hx
  rw [size_sq, pair_sub_l, pair_sub_r, pair_sub_r, pair_swap (box n z d k l) (box n z 0 k l),
    he d le_rfl, he 0 (by omega), hx]
  ring

private lemma gap_eq (h : d+l ≤ k) :
    weight k l 0 - weight k l d = weight d l 0 := by
  have he := gap_sq (by omega : d+k+l < d+k+l+1)
  rw [shift_box, gap_sq (by omega)] at he
  have hz : weight d l k = 0 := by
    unfold weight evaluate
    refine sum_eq_zero fun i hi => sum_eq_zero fun u hu => sum_eq_zero fun j _ =>
      sum_eq_zero fun v _ => ?_
    have := mem_range.mp hi
    have := mem_range.mp hu
    exact ite_eq_right (by omega)
  linarith

private def meet (i j l : ℕ) :=
  ∑ u ∈ range l, ∑ v ∈ range l, if i+u = j+v then (1:ℝ) else 0

private lemma meet_symm (i j l : ℕ) : meet i j l = meet j i l := by
  unfold meet
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  split_ifs <;> first | rfl | omega

private lemma meet_up {i j : ℕ} (hj : j < d) (hl : d ≤ l) (hij : i ≤ j) :
    meet i j (l+1) = meet i j l + 1 := by
  unfold meet
  rw [sum_range_succ]
  have h (u : ℕ) (hu : u ∈ range l) :
      (∑ v ∈ range (l+1), if i+u = j+v then (1:ℝ) else 0) =
      ∑ v ∈ range l, if i+u = j+v then (1:ℝ) else 0 := by
    have := mem_range.mp hu
    rw [sum_range_succ, ite_eq_right (by omega), add_zero]
  rw [sum_congr rfl h, sum_eq_single_of_mem (i+l-j) (mem_range.mpr (by omega))
    (fun v _ hv => ite_eq_right (by omega)), ite_eq_left (by omega)]

private lemma width_gain (hl : d ≤ l) :
    weight d (l+1) 0 - weight d l 0 = (d:ℝ)^2 := by
  have he (w : ℕ) : weight d w 0 = ∑ i ∈ range d, ∑ j ∈ range d, meet i j w := by
    simp only [weight, evaluate, zero_add, Nat.add_right_cancel_iff]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he, he, ← sum_sub_distrib]
  have hh (i : ℕ) (hi : i ∈ range d) :
      (∑ j ∈ range d, meet i j (l+1)) - (∑ j ∈ range d, meet i j l) = (d:ℝ) := by
    rw [← sum_sub_distrib]
    refine (sum_congr rfl (g := fun _ => (1:ℝ)) ?_).trans (by simp)
    intro j hj
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    rcases le_total i j with h | h
    · rw [meet_up hj hl h, add_sub_cancel_left]
    · rw [meet_symm i j, meet_symm i j, meet_up hi hl h, add_sub_cancel_left]
  rw [sum_congr rfl hh]
  simp [pow_two]

theorem ramp_difference (hl : d ≤ l) (hw : l ≤ L) (hk : 2*l ≤ k) (hK : 2*L ≤ K) :
    (weight K L 0 - weight K L d) - (weight k l 0 - weight k l d) =
      ((L:ℝ)-l) * d^2 := by
  rw [gap_eq (by omega : d+L ≤ K), gap_eq (by omega : d+l ≤ k)]
  clear hK
  induction L, hw using Nat.le_induction with
  | base => simp
  | succ L h ih =>
    rw [Nat.cast_succ]
    linarith only [ih, width_gain (hl.trans h)]

end TruthMines.SpinTransport
