module

public import TruthMines.Results.ThreeOrbits.Branch
public import Mathlib.Tactic.FinCases

/-!
# Three rational points on the same twist

Take the three inverse images under the cubic. Writing them with the
common denominator t²+3 displays both their common cubic value and
the three squares needed for the second coordinates.
-/

@[expose] public section

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

def u (i : Fin 3) (t : ℚ) : ℚ :=
  match i with
  | 0 => 2*(t^2-3)
  | 1 => -t^2+6*t+3
  | 2 => -t^2-6*t+3

def v (i : Fin 3) (t : ℚ) : ℚ :=
  match i with
  | 0 => 4*t
  | 1 => t^2+2*t-3
  | 2 => t^2-2*t-3

def b (t : ℚ) := t^2+3
def s (t : ℚ) := 4*t^2*(t^2-9)^2

def coord (t : ℚ) (i : Fin 3) := u i t / b t

lemma b_ne (t : ℚ) : b t ≠ 0 := by unfold b; positivity

theorem on_conic (t : ℚ) {i j : Fin 3} (h : i ≠ j) :
    coord t i ^ 2 + coord t i * coord t j + coord t j ^ 2 = 3 := by
  unfold coord
  field_simp [b_ne t]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | (norm_num [u,b]; ring)

lemma common (t : ℚ) (i : Fin 3) :
    coord t i ^ 3 - 3*coord t i + 2 = s t / (b t)^3 := by
  unfold coord
  field_simp [b_ne t]
  fin_cases i <;> norm_num [u,b,s] <;> ring

lemma square_factor (t : ℚ) (i : Fin 3) :
    4 - coord t i ^ 2 = 3*(v i t / b t)^2 := by
  unfold coord
  field_simp [b_ne t]
  fin_cases i <;> norm_num [u,b,v] <;> ring

def w (i : Fin 3) (t : ℚ) : ℚ :=
  match i with
  | 0 => 2
  | 1 => t-1
  | 2 => t+1

lemma linear_factor (t : ℚ) (i : Fin 3) :
    2 - coord t i = 3*(w i t)^2 / b t := by
  unfold coord
  field_simp [b_ne t]
  fin_cases i <;> norm_num [u,b,w] <;> ring

def edge (g : ℕ) := if g%3 = 1 then 1 else 2
def extra (g : ℕ) := if g%3 = 2 then 1 else 0
def num (g : ℕ) (t : ℚ) (i : Fin 3) := if g%3 = 1 then w i t else v i t

lemma edge_eval (g : ℕ) (t : ℚ) (i : Fin 3) :
    (overQ (ends g)).eval (coord t i) = 3*num g t i ^ 2 / b t ^ edge g := by
  unfold ends num edge
  split
  · norm_num [overQ,linear_factor]
  norm_num [overQ,square_factor,div_pow,mul_div_assoc]

lemma parameter_eval (g : ℕ) (t : ℚ) :
    (overQ (parameter g)).eval t =
      b t ^ extra g * (3 * (s t ^ k g + (b t ^ 3) ^ k g)) := by
  unfold parameter extra
  split <;> norm_num [overQ,core,S,B,s,b]

lemma parameter_pos (g : ℕ) (t : ℚ) : 0 < (overQ (parameter g)).eval t := by
  rw [parameter_eval]
  unfold b s
  positivity

def multiplier (g : ℕ) (t : ℚ) (i : Fin 3) := num g t i / (b t)^(g+1)

lemma transfer (g : ℕ) (t : ℚ) (i : Fin 3) :
    (overQ (curve g)).eval (coord t i) =
      (overQ (parameter g)).eval t * (multiplier g t i)^2 := by
  have ha : (overQ (curve g)).eval (coord t i) = (overQ (ends g)).eval (coord t i) *
      ((s t / (b t)^3)^k g + 1) := by
    norm_num [overQ,curve,cubic,common]
  rw [ha,edge_eval,parameter_eval,multiplier,div_pow,div_pow,← pow_mul (b t) (g+1),
    show (g+1)*2 = extra g + edge g + 3*k g by unfold extra edge k; split_ifs <;> omega,
    pow_add,pow_add,pow_mul (b t) 3]
  field_simp [b_ne t]

end ThreeOrbits
