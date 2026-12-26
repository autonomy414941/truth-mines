import TruthMines.Results.SubWeyl.Solution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A concrete infinite family over the real quadratic field of discriminant eight

This independent specialization only imports the public result and arithmetic tactics.
There is no input about convergence, analytic continuation, the functional equation,
zeros or exponential sums in this example.
-/

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Real Word

def phillips : Word := start.B.A.A.B.A.A.B.A.A.A.B.A

def longer : Word :=
  start.B.A.A.A.B.A.A.B.A.B.A.B.A.A.B.A.B.A.B.A.A.B.A.A.A.B.A

theorem phillips_exponent : phillips.pair.central = 229/1392 := by
  norm_num [phillips,Pair.central,Word.pair,Pair.easy,Pair.A,Pair.B]

theorem longer_exponent : longer.pair.central = 335509/2039436 := by
  norm_num [longer,Pair.central,Word.pair,Pair.easy,Pair.A,Pair.B]

theorem improvement : (335509:ℝ)/2039436 < 229/1392 ∧
    (229:ℝ)/1392 = 1/6 - 1/464 := by norm_num

theorem realized :
    ∃ ψ : Ideal R →*₀ ℂ,
      (∀ z : R, z ≠ 0 → ψ (Ideal.span {z}) =
        absPower (beta u₀ 1) (x₁ z) * absPower (-beta u₀ 1) (x₂ z)) ∧
      (∀ I : Ideal R, I ≠ ⊥ → ‖ψ I‖ = 1) ∧
      (∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
        ∀ n : ℕ, n ≠ 0 → ψ I ^ n ≠ ψ J ^ n) ∧
      ∃ L : ℤ → ℂ → ℂ,
        (∀ j, j ≠ 0 → Differentiable ℂ (L j) ∧
          ∀ s : ℂ, 1 < s.re → HasSum (idealTerm ψ j s) (L j s)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ j : ℤ, j ≠ 0 → ∀ t : ℝ,
            ‖L j (1/2 + t*Complex.I)‖ ≤ C * (height u₀ j t)^(335509/2039436+ε) := by
  obtain ⟨ψ,h₁,h₂,h₃,L,hL,h⟩ := quadraticSubWeyl
  refine ⟨ψ,h₁,h₂,h₃,L,hL,?_⟩
  rw [← longer_exponent]
  exact h longer

end TruthMines.Results.SubWeyl.DiscEight
