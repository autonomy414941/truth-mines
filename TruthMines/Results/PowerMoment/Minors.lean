module

public import TruthMines.Results.PowerMoment.Partials

/-! # The three cyclic minors and their normalizations -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

variable {E β : Type} [Field E] [CharZero E]
  {ℓ m d : ℕ} {b : β → E} {x : Fin m → J → E} {a : J → E}

def pick (k : J) (t : Fin d) : J := if d = 1 then k else k + 1 + fstCoord t

namespace System

variable (s : System ℓ d b x a)

def minor (i : Fin m) (k : J) : Matrix (Fin d) (Fin d) E :=
  Matrix.of fun t u => s.deriv i t (pick k u)

def w (i : Fin m) (k : J) := (s.minor i k).det

lemma curve (s : System ℓ 1 b x a) (i : Fin m) (k : J) :
    s.w i k = s.deriv i 0 k := by
  rw [w,Matrix.det_unique]
  rfl

lemma first (s : System ℓ 1 b x a) (i : Fin m) : s.w i 0 = 1 := by
  rw [s.curve]
  exact (s.initial i 0 0).trans (ite_eq_left rfl)

lemma relation (s : System ℓ 1 b x a) (i : Fin m) :
    ∑ k, s.w i k * (x i k)^(ℓ - 1) = 0 := by
  simp_rw [s.curve]
  exact s.linear i 0

lemma plane (s : System ℓ 2 b x a) (i : Fin m) (k : J) :
    s.w i k = x i k ^(ℓ - 1) / x i 2 ^(ℓ - 1) := by
  have h00 : s.deriv i 0 0 = 1 := (s.initial i 0 0).trans (ite_eq_left rfl)
  have h10 : s.deriv i 1 0 = 0 := (s.initial i 1 0).trans (ite_eq_right (by decide))
  have h01 : s.deriv i 0 1 = 0 := (s.initial i 0 1).trans (ite_eq_right (by decide))
  have h11 : s.deriv i 1 1 = 1 := (s.initial i 1 1).trans (ite_eq_left rfl)
  have h0 := s.linear i 0
  have h1 := s.linear i 1
  simp only [Fin.sum_univ_three,h00,h01,h10,h11,one_mul,zero_mul,add_zero,zero_add] at h0 h1
  rw [w,Matrix.det_fin_two,eq_div_iff (pow_ne_zero _ (s.nz i 2))]
  fin_cases k
  · change (s.deriv i 0 1 * s.deriv i 1 2 - s.deriv i 0 2 * s.deriv i 1 1) * _ = x i 0 ^(ℓ - 1)
    rw [h01,h11,zero_mul,mul_one,zero_sub,neg_mul]
    linear_combination -h0
  · change (s.deriv i 0 2 * s.deriv i 1 0 - s.deriv i 0 0 * s.deriv i 1 2) * _ = x i 1 ^(ℓ - 1)
    rw [h10,h00,mul_zero,one_mul,zero_sub,neg_mul]
    linear_combination -h1
  · change (s.deriv i 0 0 * s.deriv i 1 1 - s.deriv i 0 1 * s.deriv i 1 0) * _ = x i 2 ^(ℓ - 1)
    rw [h00,h11,h01,zero_mul,sub_zero,one_mul,one_mul]

lemma w_ne (i : Fin m) (k : J) : s.w i k ≠ 0 := by
  rcases s.dim with rfl|rfl
  · rw [s.curve]
    exact s.nonzero i k
  rw [s.plane]
  exact div_ne_zero (pow_ne_zero _ (s.nz i k)) (pow_ne_zero _ (s.nz i 2))

end System

end PowerMoment
