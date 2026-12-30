module
public import TruthMines.Results.DistributedReadoutBarrier.OptimalAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A chain of arbitrary positive angular increments gives a nonnegative quadratic remainder. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {n : ℕ} {A B x θ φ ψ G : ℝ}

open Band

@[expose] public def remainder (t a b : ℝ) := (b-a)^2 - (1-cos t)*(a^2+b^2)

@[expose] public def total (n : ℕ) (A B x θ φ ψ G a b : ℝ) (y : ℕ → ℝ) :=
  A*x * (remainder φ a (y 0) + remainder φ (y n) b) +
  G * ∑ i ∈ range n, remainder θ (y i) (y (i+1)) +
  B * remainder ψ b (-a)

private theorem compare (u t a y z : ℝ) (hu : 0 ≤ sin u) (hv : 0 ≤ sin (u+t))
    (hy : sin u = 0 → y = a * cos u) (hz : sin (u+t) = 0 → z = a * cos (u+t)) :
    sin t * (potential a (u+t) z - potential a u y) ≤ remainder t y z := by
  rw [remainder,mul_sub,← flux_factor,← flux_factor]
  exact flux_le u t a y z hu hv hy hz

private theorem inside (h : Balanced n A B x θ φ ψ G) (a : ℝ) (y : ℕ → ℝ) :
    sin θ * (potential a (point θ φ n) (y n) - potential a φ (y 0)) ≤
      ∑ i ∈ range n, remainder θ (y i) (y (i+1)) := by
  let f i := potential a (point θ φ i) (y i)
  have he : ∀ i ∈ range n, sin θ * (f (i+1)-f i) ≤ remainder θ (y i) (y (i+1)) := by
    intro i hi
    have ht := mem_range.mp hi
    have hl := point_in h ht.le
    have hr := point_in h (show i+1 ≤ n from ht)
    unfold f
    rw [point_succ] at hr ⊢
    exact compare _ _ _ _ _ hl.le hr.le (fun e => (hl.ne' e).elim) (fun e => (hr.ne' e).elim)
  have hb := sum_le_sum he
  rw [← mul_sum,sum_range_sub] at hb
  simpa only [f,point_zero] using hb

public theorem total_pos (h : Balanced n A B x θ φ ψ G) (a b : ℝ) (y : ℕ → ℝ) :
    0 ≤ total n A B x θ φ ψ G a b y := by
  have hs := point_in h le_rfl
  have hf := sin_pos_of_pos_of_lt_pi h.phi.1 h.phi.2
  have hj : 0 < sin (point θ φ n + φ) := by
    rw [eq_sub_of_add_eq (point_end h),sin_pi_sub]
    exact sin_pos_of_pos_of_lt_pi h.psi.1 h.psi.2
  have h1 := compare 0 φ a a (y 0) (by simp) (by simpa only [zero_add] using hf.le)
    (by simp) (by rw [zero_add]; exact fun e => (hf.ne' e).elim)
  rw [zero_add,potential_zero _ _ _ sin_zero] at h1
  have h2 := compare (point θ φ n) φ a (y n) b hs.le hj.le
    (fun e => (hs.ne' e).elim) (fun e => (hj.ne' e).elim)
  have h3 := compare (point θ φ n+φ) ψ a b (-a) hj.le (by rw [point_end h,sin_pi])
    (fun e => (hj.ne' e).elim) (by simp [point_end h])
  rw [point_end h,potential_zero _ _ _ sin_pi] at h3
  have he := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_pos h.Apos h.xpos).le
  have hi := mul_le_mul_of_nonneg_left (inside h a y) h.gpos.le
  have hc := mul_le_mul_of_nonneg_left h3 h.Bpos.le
  rw [← mul_assoc,h.inner] at hi
  rw [← mul_assoc,h.current] at hc
  unfold total
  linarith only [he,hi,hc]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
