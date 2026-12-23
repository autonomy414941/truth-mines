module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# A quadratic extension remains nontrivial on the double plane

Independence of the two square classes in the rational function
field ensures that the common-cover coordinate defines a degree-two
extension even after adjoining the ordinate.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Branch

variable {F : Type*} [Field F] [CharZero F] {p q : F}

theorem independent (hq : ¬IsSquare q) (hm : ¬IsSquare (q*p)) :
    ¬IsSquare (algebraMap F (QuadraticAlgebra F p 0) q) := by
  rintro ⟨⟨a,b⟩,e⟩
  have h₀ := congrArg QuadraticAlgebra.re e
  have h₁ := congrArg QuadraticAlgebra.im e
  simp at h₀ h₁
  have hz : 2*a*b = 0 := by
    linear_combination -h₁
  rcases (mul_eq_zero.mp hz) with he | he
  · have ha := (mul_eq_zero.mp he).resolve_left two_ne_zero
    apply hm
    refine ⟨p*b,?_⟩
    rw [h₀,ha]
    ring
  · apply hq
    refine ⟨a,?_⟩
    rw [h₀,he]
    ring

end Branch

end Twist

end

end TruthMines.OddTrace
