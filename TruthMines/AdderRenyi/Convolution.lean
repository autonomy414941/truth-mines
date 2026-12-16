module

public import TruthMines.AdderRenyi.Channel

/-!
# The sum law and its value at two uniform inputs
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Probability of the coordinatewise sum under independent input laws p and q. -/
def mass (p q : Law (I → Bool)) (s : I → Fin 3) : ℝ :=
  ∑ x, ∑ y, if output x y = s then p.w x * q.w y else 0

theorem mass_nonneg (p q : Law (I → Bool)) (s : I → Fin 3) : 0 ≤ mass p q s := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split; exact mul_nonneg (p.nonneg x) (q.nonneg y); exact le_rfl

theorem sum_mass (p q : Law (I → Bool)) (f : (I → Fin 3) → ℝ) :
    (∑ s, mass p q s * f s) = q.mean (fun y ↦ p.mean (fun x ↦ f (output x y))) := by
  rw [mean_comm]
  simp only [mass, sum_mul, ite_mul, zero_mul, Law.mean, mul_sum, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp

/-- The fair convolution has full support. -/
def reference (s : I → Fin 3) : ℝ := ∏ i, fairSum (s i)

omit [DecidableEq I] in
theorem reference_pos (s : I → Fin 3) : 0 < reference s :=
  prod_pos fun i _ ↦ fairSum_pos (s i)

private theorem local_sum (s : Fin 3) :
    fairSum s = ∑ x, ∑ y, if symbol x y = s then (1:ℝ)/2 * (1/2) else 0 := by
  fin_cases s <;> norm_num [fairSum, symbol]

theorem uniform_mass (s : I → Fin 3) :
    mass (Law.uniform _) (Law.uniform _) s = reference s := by
  have he (x : I → Bool) : (Law.uniform (I → Bool)).w x = ∏ _i : I, (1:ℝ)/2 := by
    simp [Law.uniform]
  simp only [reference, local_sum, Fintype.prod_sum, mass, he]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [prod_ite_zero, prod_mul_distrib]
  simp [output, funext_iff]

end TruthMines.AdderRenyi
