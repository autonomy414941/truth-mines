module

public import TruthMines.Results.LiftComposition.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Six-outcome Pauli measurement and its dual frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Frame
open Complex

/-- Z, X or Y axis and the sign of the observation. -/
abbrev Outcome := Option Bool × Bool
abbrev Record (m : ℕ) := Fin m → Outcome

def raw : Outcome → Bool → ℂ
  | (none,s), i => if i = s then 1 else 0
  | (some _,_), false => 1
  | (some a,s), true => (if s then -1 else 1) * (if a then I else 1)

def scale (o : Outcome) : ℝ := if o.1 = none then 1 else 2

def ket (o : Outcome) (i : Bool) : ℂ := raw o i / ↑(Real.sqrt (scale o))

def row (o : Outcome) (i : Bool) : ℂ := star (ket o i) / ↑(Real.sqrt 3)

def proj (o : Outcome) (i j : Bool) : ℂ :=
  raw o i * star (raw o j) / ↑(scale o)

def turn (o : Outcome) (s : Bool) : Outcome := (o.1,xor o.2 s)

def weight (s : Bool) : ℝ := if s then -1 else 2

theorem outer (o : Outcome) (i j : Bool) :
    ket o i * star (ket o j) = proj o i j := by
  have hs : 0 ≤ scale o := by unfold scale; split <;> norm_num
  rw [ket,ket,star_div₀,Complex.star_def,Complex.conj_ofReal,div_mul_div_comm,
    ← Complex.ofReal_mul,Real.mul_self_sqrt hs]
  rfl

theorem row_pair (o : Outcome) (i j : Bool) :
    star (row o i) * row o j = proj o i j / 3 := by
  rw [row,row,star_div₀,star_star,Complex.star_def,Complex.conj_ofReal,
    div_mul_div_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [← outer]
  norm_num [Complex.star_def]

theorem ket_unit (o : Outcome) : unit (ket o) := by
  have hz : (∑ i, proj o i i) = 1 := by
    rcases o with ⟨_|(_|_),_|_⟩ <;>
      norm_num [Fintype.sum_bool,proj,raw,scale,Complex.star_def,Complex.I_mul_I]
  have h : (↑(∑ i, ‖ket o i‖^2 : ℝ) : ℂ) = 1 := by
    simp only [← hz,Complex.ofReal_sum,Complex.sq_norm]
    exact sum_congr rfl fun i _ => by rw [← outer,Complex.star_def,Complex.mul_conj]
  exact_mod_cast h

theorem iso (i j : Bool) :
    ∑ o, star (row o i) * row o j = if i = j then 1 else 0 := by
  simp_rw [row_pair]
  cases i <;> cases j <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_option,Fintype.sum_bool,
      proj,raw,scale,Complex.star_def,Complex.I_mul_I] <;> ring

def dual (o : Outcome) (a b : Bool) : ℂ :=
  ∑ s, ↑(weight s) * proj (turn o s) b a

/-- Matrix-unit reconstruction. The reversed entries implement the trace pairing. -/
theorem resolve_one (i j a b : Bool) :
    ∑ o, (star (row o i) * row o j) * dual o a b =
      if i = a ∧ j = b then (1:ℂ) else 0 := by
  simp_rw [row_pair]
  cases i <;> cases j <;> cases a <;> cases b <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
      dual,turn,weight,proj,raw,scale,Complex.star_def,Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq]

end Frame

end TruthMines.Results.LiftComposition
