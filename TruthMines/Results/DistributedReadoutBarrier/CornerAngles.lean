module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The two outside phase increments and the common phase increment in the interior. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {d i j : ℕ} {A B x θ φ ψ : ℝ}

@[expose] public def endpoint (d i : ℕ) := i = 0 ∨ i = d

public instance (d i : ℕ) : Decidable (endpoint d i) :=
  inferInstanceAs (Decidable (i = 0 ∨ i = d))

@[expose] public def scale (d : ℕ) (x : ℝ) (i : ℕ) : ℝ := if endpoint d i then x else 1

@[expose] public def alternating (i : ℕ) : ℝ := (-1)^i

@[expose] public def arg (d : ℕ) (θ φ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = d then ((d:ℝ)-2)*θ + 2*φ else ((i:ℝ)-1)*θ + φ

public theorem end_cos (ha : angles d A B x θ φ ψ) :
    cos (arg d θ φ d - arg d θ φ 0) = -cos ψ := by
  have hd := ha.1
  simp only [arg,ite_true,ite_eq_right (show d ≠ 0 by omega),sub_zero]
  rw [eq_sub_of_add_eq ha.2.2.2.2.2.1,cos_pi_sub]

private theorem adjacent (ha : angles d A B x θ φ ψ) (hi : i < d) :
    1-cos (arg d θ φ (i+1) - arg d θ φ i) =
      (1-cos θ) * (scale d x i * scale d x (i+1)) := by
  have hd := ha.1
  have he := ha.2.2.2.2.2.2.1
  by_cases h : i = 0
  · subst i
    have hne : 1 ≠ d := by omega
    simp [arg,scale,endpoint,hne,he,mul_comm]
  by_cases hj : i+1 = d
  · have heq : arg d θ φ (i+1) - arg d θ φ i = φ := by
      rw [arg,arg,ite_eq_right (Nat.succ_ne_zero _),ite_eq_left hj,ite_eq_right h,ite_eq_right hi.ne]
      rw [← hj,Nat.cast_add,Nat.cast_one]
      ring
    rw [heq,he]
    simp [scale,endpoint,h,hj,hi.ne,mul_comm]
  · have heq : arg d θ φ (i+1) - arg d θ φ i = θ := by
      rw [arg,arg,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right hj,ite_eq_right h,ite_eq_right hi.ne]
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [heq]
    simp [scale,endpoint,h,hj,hi.ne]

public theorem coefficient (ha : angles d A B x θ φ ψ) (hi : i ≤ d) (hj : j ≤ d)
    (h : j ≤ i+1 ∧ i ≤ j+1) :
    2 * cos (arg d θ φ j - arg d θ φ i) - 2 =
      -(1-cos θ) * ((scale d x i * scale d x j)*(1-alternating i * alternating j)) := by
  have he (k : ℕ) : alternating k * alternating k = 1 := by
    rw [alternating,← mul_pow,neg_mul_neg,one_mul,one_pow]
  have hn (k : ℕ) : alternating k * alternating (k+1) = -1 := by
    rw [show alternating (k+1) = alternating k * (-1) by rw [alternating,alternating,pow_succ],
      ← mul_assoc,he,one_mul]
  rcases lt_trichotomy i j with hij|hij|hij
  · have hji : j = i+1 := by omega
    subst j
    rw [hn]
    linarith only [adjacent ha (show i < d by omega)]
  · subst j
    simp [he]
  · have hji : i = j+1 := by omega
    subst i
    rw [mul_comm (alternating (j+1)),hn,← cos_neg,neg_sub]
    linarith only [adjacent ha (show j < d by omega)]

@[expose] public def phase (u : ℝ) := Complex.exp ((u:ℂ)*Complex.I)

public theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := by
  rw [phase,mul_comm,Complex.norm_exp_I_mul_ofReal]

public theorem paired_cos (u v : ℝ) :
    star (phase u) * phase v + phase u * star (phase v) = (↑(2 * cos (v-u)):ℂ) := by
  have hp (w : ℝ) : star (phase w) = Complex.exp (-((w:ℂ)*Complex.I)) := by
    rw [Complex.star_def,phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  rw [hp,hp,phase,phase,← Complex.exp_add,← Complex.exp_add]
  rw [show -(↑u * Complex.I) + ↑v * Complex.I = (↑(v-u):ℂ)*Complex.I by push_cast; ring,
    show ↑u * Complex.I + -(↑v * Complex.I) = (-(↑(v-u):ℂ))*Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_ofNat]
  ring

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
