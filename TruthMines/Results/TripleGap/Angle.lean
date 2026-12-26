module

public import TruthMines.Core.InformationTheory.SubsetSumPacking

/-!
# A conjugate pair of phases at angle π/4
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

open scoped ComplexConjugate

def r : ℝ := √(1/2:ℝ)

theorem r_pos : 0 < r := sqrt_pos.mpr (by norm_num)

theorem r_sq : r^2 = 1/2 := sq_sqrt (by norm_num)

theorem r_lt : r < 1 := by nlinarith [r_sq]

def rotor (d : Bool) : ℂ := if d then ⟨r,r⟩ else ⟨r,-r⟩

theorem rotor_conj (d : Bool) : conj (rotor d) = rotor (!d) := by
  cases d <;> apply Complex.ext <;> simp [rotor]

theorem rotor_norm (d : Bool) : ‖rotor d‖ = 1 := by
  have he : ‖rotor d‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    cases d <;> simp [rotor] <;> linarith [r_sq]
  nlinarith [norm_nonneg (rotor d)]

theorem rotor_avg : rotor true + rotor false = (2:ℂ)*r := by
  apply Complex.ext <;> simp [rotor]
  ring

theorem rotor_cancel : rotor true ^ 2 + rotor false ^ 2 = 0 := by
  apply Complex.ext <;> simp [sq, rotor]

theorem rotor_step (d : Bool) : rotor (!d) = (if d then -Complex.I else Complex.I) * rotor d := by
  cases d <;> apply Complex.ext <;> simp [rotor]

def gamma : ℝ := (3+4*r)/8

theorem gamma_pos : 0 < gamma := by unfold gamma; have := r_pos; positivity

theorem rotor_four (d : Bool) : ‖rotor d + 1‖ ^ 4 = 16 * gamma := by
  have he : ‖rotor d + 1‖ ^ 2 = 2+2*r := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    cases d <;> simp [rotor] <;> linarith [r_sq]
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, he]
  unfold gamma
  linarith [r_sq]

/-- Difference zero has weight one. Differences of size one have weight
r. Differences of size two disappear. -/
def K (i j : ℕ) := if i = j then (1:ℝ) else if i+j = 2 then 0 else r

theorem K_nonneg (i j : ℕ) : 0 ≤ K i j := by unfold K; split_ifs <;> first | exact r_pos.le | norm_num

theorem rotate_kernel {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) :
    ∑ d : Bool, rotor d ^ i * conj (rotor d ^ j) = 2 * (K i j : ℂ) := by
  have hh (d : Bool) : rotor d * conj (rotor d) = 1 := by simp [conj_pair, rotor_norm]
  have h1 : rotor true * rotor false = 1 := by simpa only [rotor_conj, Bool.not_true] using hh true
  rw [Fintype.sum_bool]
  interval_cases i <;> interval_cases j <;> norm_num [K, rotor_conj] <;>
    first | linear_combination rotor_avg | linear_combination rotor_cancel |
      linear_combination 2 * h1 |
      linear_combination (2 * rotor true * rotor false + 2) * h1 |
      linear_combination (rotor true + rotor false) * h1 + rotor_avg

end TruthMines.Results.TripleGap
