module

public import TruthMines.SevenMonodromy.Congruence
public import TruthMines.SevenMonodromy.Multipliers
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The distinguished ternary eigenspace

For either embedding u ↦ t, all three polarizations restrict on the
corresponding eigenspace to explicit scalar multiples of one form.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

variable {K : Type} [Field K]

def pair (q : Sq 6) (x y : Fin 6 → K) := x ⬝ᵥ scalar K q *ᵥ y

def embed (t : K) : (Fin 3 → K) →ₗ[K] (Fin 6 → K) where
  toFun x := ![x 0, -t * x 0, x 1, -t * x 1, x 2, -t * x 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp <;> ring

theorem eigen {t : K} (ht : t^2 = -1 + 5*t) (x : Fin 3 → K) :
    scalar K unit *ᵥ embed t x = t • embed t x := by
  funext i
  fin_cases i <;>
    simp [embed, unit, Entries.read, scalar_apply, mulVec, dotProduct, Fin.sum_univ_succ,
      ← mul_assoc, ← sq, ht] <;> ring_nf

theorem first_pair {t : K} (ht : t^2 = -1 + 5*t) (x : Fin 6 → K) (y : Fin 3 → K) :
    pair atSeven x (embed t y) = (1+t) * pair untwisted x (embed t y) := by
  have he : scalar K atSeven = scalar K untwisted * (1 + scalar K unit) := by
    simp only [scalar, first_multiplier, map_mul, map_add, map_one]
  rw [pair, pair, he, ← mulVec_mulVec, add_mulVec, one_mulVec, eigen ht,
    mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul, one_mul]

theorem second_pair {t : K} (ht : t^2 = -1 + 5*t) (x : Fin 6 → K) (y : Fin 3 → K) :
    pair otherSeven x (embed t y) = t * pair atSeven x (embed t y) := by
  have he : scalar K otherSeven = scalar K atSeven * scalar K unit := by
    simp only [scalar, second_multiplier, map_mul]
  rw [pair, pair, he, ← mulVec_mulVec, eigen ht, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The trace polynomial evaluated at one place. -/
def ternary (t : K) (x y : Fin 3 → K) :=
  2*(t+1)*x 0*y 0 + (t+1)*(x 0*y 2 + x 2*y 0) - 2*(t-1)*x 1*y 1 -
    (x 1*y 2 + x 2*y 1) + 2*x 2*y 2

theorem trace_pair {t : K} (ht : t^2 = -1 + 5*t) (x y : Fin 3 → K) :
    pair untwisted (embed t x) (embed t y) = -(1-t^2)^2 * ternary t x y := by
  simp [pair, ternary, embed, scalar_apply, untwisted, Entries.read,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  grind

end Period

end

end TruthMines.SevenMonodromy
