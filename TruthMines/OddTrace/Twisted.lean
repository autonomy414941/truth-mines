module

public import TruthMines.OddTrace.Field

/-!
# The norm-five twist cancels a binary form

Multiplying the second summand by (5−√5)/2 gives √5. For the
third summand, use the two representations of Δ to absorb N as
a binary norm. This gives two hyperbolic planes over the rationals.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

open Parameter

variable {F : Type*} [Field F] [CharZero F]

def u (x y : F) := (5*x - 5*y)/2
def v (x y : F) := (5*y - x)/2
def A (N : ℕ) (x y : F) := u x y + (H N : F)*v x y / K N
def B (N : ℕ) (x y : F) := v x y / K N
def C (N : ℕ) (x y : F) := ((T N : F)*A N x y - Δ N * B N x y)/R N
def D (N : ℕ) (x y : F) := (A N x y + T N*B N x y)/R N

theorem binary_twist {N : ℕ} (h : 0 < N) (x y : F) :
    QuadraticAlgebra.trace
      (multiplier F * (beta N F * ((⟨x,y⟩ : E F)^2))) =
        c N F * (A N x y ^ 2 + Δ N * B N x y ^ 2) := by
  have hl : (L N : F) ≠ 0 := L_ne h
  have hk : (K N : F) ≠ 0 := K_ne h
  simp [multiplier,beta,QuadraticAlgebra.trace_def,A,B,u,v,c,sq]
  field_simp
  simp only [other_norm,L]
  push_cast
  ring

theorem norm_cancel (N : ℕ) (x y : F) :
    (N : F) * (x^2 + Δ N * y^2) =
      (((T N : F)*x - Δ N*y)/R N)^2 + Δ N * ((x + T N*y)/R N)^2 := by
  have hr : (R N : F) ≠ 0 := R_ne N
  field_simp
  rw [Δ]
  push_cast
  ring

theorem twisted_expand {N : ℕ} (h : 0 < N) (x : Six F) :
    twisted N x = c N F * ((10*x 1)^2-5*(x 0 - 5*x 1)^2) + 20*x 2*x 3 -
        c N F * (C N (x 4) (x 5)^2 + Δ N * D N (x 4) (x 5)^2) := by
  have he := binary_twist h (x 4) (x 5)
  have he' : c N F * (C N (x 4) (x 5)^2 + Δ N * D N (x 4) (x 5)^2) =
      (N : F) * QuadraticAlgebra.trace
        (multiplier F * (beta N F * ((⟨x 4,x 5⟩ : E F)^2))) := by
    unfold C D
    rw [← norm_cancel,he,mul_left_comm]
  rw [he']
  simp [twisted,ternary,groups,multiplier,QuadraticAlgebra.trace_def,sq]
  ring

theorem CD_kernel {N : ℕ} (hn : 0 < N) {x y : F}
    (hC : C N x y = 0) (hD : D N x y = 0) : x = 0 ∧ y = 0 := by
  have hc := (div_eq_zero_iff.mp hC).resolve_right (R_ne N)
  have hd := (div_eq_zero_iff.mp hD).resolve_right (R_ne N)
  have h : ((T N : F)^2 + Δ N) ≠ 0 := by
    rw [Δ]
    push_cast
    convert mul_ne_zero (show (N : F) ≠ 0 by exact_mod_cast hn.ne') (pow_ne_zero 2 (R_ne (F := F) N)) using 1
    ring
  have hb : B N x y = 0 := by
    have he : ((T N : F)^2 + Δ N)*B N x y = 0 := by linear_combination (T N : F)*hd - hc
    exact (mul_eq_zero.mp he).resolve_left h
  have ha : A N x y = 0 := by simpa [hb] using hd
  have hv := (div_eq_zero_iff.mp hb).resolve_right (K_ne hn)
  have hu : u x y = 0 := by simpa [A,hv] using ha
  unfold u at hu
  unfold v at hv
  constructor
  · linear_combination (hu + hv)/2
  · linear_combination (hu + 5*hv)/10

end

end TruthMines.OddTrace
