module
public import TruthMines.Results.DistributedReadoutBarrier.Arcsine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The total resistance is at most a constant times the square of the length. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Clock

open Real

private theorem a_sq (n : ℕ) :
    1 ≤ 4 * ((n:ℝ)+1) * (a (n+1))^2 := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    rw [a,Nat.cast_succ]
    have h : 0 < 2*((n:ℝ)+1)+2 := by positivity
    calc
      1 ≤ 4 * ((n:ℝ)+1) * (a (n+1))^2 := ih
      _ ≤ _ := by
        field_simp
        nlinarith only [sq_nonneg (a (n+1))]

private theorem a_inv {n : ℕ} (h : 0 < n) : 1 ≤ 2 * √(n:ℝ) * a n := by
  have hs : 1 ≤ 4 * (n:ℝ) * (a n)^2 := by
    cases n with
    | zero => omega
    | succ k => simpa only [Nat.cast_succ] using a_sq k
  have hp := a_pos n
  apply (sq_le_sq₀ zero_le_one (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  linarith

private theorem a_rough {n d : ℕ} (hd : 0 < d) (h : n ≤ d) :
    1 ≤ 2 * √(d:ℝ) * a n := by
  rcases n with _ | n
  · have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hs := sqrt_le_sqrt h1
    rw [sqrt_one] at hs
    rw [a]
    linarith
  exact (a_inv (Nat.succ_pos n)).trans (by gcongr; exact (a_pos _).le)

private theorem root_jump (t : ℕ) :
    1 ≤ 2 * √((t:ℝ)+1) * (√((t:ℝ)+1) - √(t:ℝ)) := by
  nlinarith only [sq_sqrt (x:=(t:ℝ)+1) (by positivity), sq_sqrt (x:=(t:ℝ)) (by positivity),
    sq_nonneg (√((t:ℝ)+1) - √(t:ℝ))]

private def right (d : ℕ) (p : ℕ → ℝ) (t : ℕ) := (d:ℝ) / (((t:ℝ)+1)*p (t+1))

variable {d : ℕ} {z : ℝ} {p : ℕ → ℝ}

private theorem right_step (hw : weights d z p) {t : ℕ} (ht : t < d) :
    right d p t ≤ 8 * z * d * √(d:ℝ) * (√((t:ℝ)+1) - √(t:ℝ)) := by
  have hp := hw.pos (show t+1 ≤ d from ht)
  have h1 := a_inv (Nat.succ_pos t)
  rw [Nat.cast_succ] at h1
  have h2 := a_rough (Nat.zero_le t |>.trans_lt ht) (Nat.sub_le d (t+1))
  have h3 : 1 ≤ 4 * √((t:ℝ)+1) * √(d:ℝ) * (z*p (t+1)) := by
    calc
      _ ≤ _ := one_le_mul_of_one_le_of_one_le h1 h2
      _ = 4 * √((t:ℝ)+1) * √(d:ℝ) * arcsine d (t+1) := by unfold arcsine; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw.2 (t+1) ht).1 (by positivity)
  have h4 := one_le_mul_of_one_le_of_one_le h3 (root_jump t)
  rw [right,div_le_iff₀ (by positivity)]
  calc
    _ = (d:ℝ)*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by
      conv_lhs => rw [show ∀ x y a b : ℝ, 4*x*y*a*(2*x*(x-b)) =
          8*y*a*(x-b)*x^2 from fun _ _ _ _ => by ring]
      rw [sq_sqrt (by positivity)]
      ring

private theorem right_bound (hw : weights d z p) :
    ∑ t ∈ range d, right d p t ≤ 8 * z * (d:ℝ)^2 := by
  calc
    _ ≤ ∑ i ∈ range d, 8 * z * d * √(d:ℝ) * (√((i+1:ℕ):ℝ) - √(i:ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      rw [Nat.cast_succ]
      exact right_step hw (mem_range.mp hi)
    _ = _ := by
      rw [← mul_sum,sum_range_sub (fun j => √(j:ℝ)),Nat.cast_zero,sqrt_zero,sub_zero,
        mul_assoc _ (√(d:ℝ)),mul_self_sqrt (by positivity)]
      ring

private theorem reversed (hw : weights d z p) : weights d z (fun t => p (d-t)) := by
  refine ⟨hw.1,fun t ht => ?_⟩
  have h := hw.2 (d-t) (Nat.sub_le d t)
  rw [reflect ht] at h
  exact h

private theorem total (hw : weights d z p) :
    ∑ t ∈ range d, resistance d p t ≤ 16 * z * (d:ℝ)^2 := by
  let u t := p (d-t)
  have he : (∑ t ∈ range d, resistance d p t) =
      (∑ t ∈ range d, right d u t) + ∑ t ∈ range d, right d p t := by
    rw [← sum_range_reflect (right d u), ← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have hm := mem_range.mp ht
    unfold resistance right u
    have hc : ((d-1-t:ℕ):ℝ) + 1 = ((d-t:ℕ):ℝ) := by exact_mod_cast (by omega : d-1-t+1 = d-t)
    rw [hc,show d-(d-1-t+1) = t by omega]
  rw [he]
  linarith [right_bound hw, show (∑ t ∈ range d, right d u t) ≤ _ from right_bound (reversed hw)]

public theorem bound (hd : 0 < d) (hw : weights d z p) :
    4 / p 0 + ∑ t ∈ range d, resistance d p t ≤ 24 * z * (d:ℝ)^2 := by
  have hp := hw.pos (Nat.zero_le d)
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h2 : √(d:ℝ) ≤ (d:ℝ)^2 := by
    have hs : √(d:ℝ) ≤ d := (sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    nlinarith
  have h3 : a d ≤ z * p 0 := by simpa [arcsine,a] using (hw.2 0 (Nat.zero_le d)).1
  have h4 : 1 ≤ 2 * (d:ℝ)^2 * (z*p 0) := by
    refine (a_inv hd).trans (mul_le_mul ?_ h3 (a_pos d).le (by positivity))
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h5 : 4 / p 0 ≤ 8 * z * (d:ℝ)^2 := by
    rw [div_le_iff₀ hp]
    linarith
  linarith [total hw]

public theorem resist_pos (hw : weights d z p) {i : ℕ} (h : i < d) :
    0 < resistance d p i := by
  have h1 := hw.pos h.le
  have h2 := hw.pos (show i+1 ≤ d from h)
  have h3 : 0 < d-i := by omega
  have h4 : 0 < d := by omega
  unfold resistance
  positivity

end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
