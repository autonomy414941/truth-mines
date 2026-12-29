module

public import TruthMines.Results.MultiplicativeComplexity.Statement
import TruthMines.Results.MultiplicativeComplexity.CircuitEval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Algebraic Normal Form (Quadratic Part) on `𝔽₂⁶`

For any Boolean function `f : (Fin 6 → F) → F` and any pair of variables `i, j : Fin 6`, we define
its linear and quadratic ANF coefficients directly by the Möbius sums over `{∅, {i}}` and
`{∅, {i}, {j}, {i, j}}`:
- `linCoef f i = f 0 + f eᵢ`
- `quadCoef f i j = f 0 + f eᵢ + f eⱼ + f (eᵢ + eⱼ)`.

This avoids constructing the full 64-element Boolean ring while giving exact linearity, vanishing
on affine functions, the exact product identity `quadCoef_mul`, and exact agreement with the
quadratic forms in `Qmap`.
-/

@[expose] public section

namespace TruthMines.Results.MultiplicativeComplexity

/-- Standard basis vector `eᵢ : Fin 6 → F`. -/
def basis6 (i : Fin 6) : Fin 6 → F := Pi.single i 1

/-- Linear ANF coefficient of `xᵢ` in `f : (Fin 6 → F) → F`. -/
def linCoef (f : (Fin 6 → F) → F) (i : Fin 6) : F :=
  f 0 + f (basis6 i)

/-- Quadratic ANF coefficient of `xᵢ xⱼ` in `f : (Fin 6 → F) → F` (alternating: zero for `i = j`). -/
def quadCoef (f : (Fin 6 → F) → F) (i j : Fin 6) : F :=
  f 0 + f (basis6 i) + f (basis6 j) + f (basis6 i + basis6 j)

theorem linCoef_add (f g : (Fin 6 → F) → F) (i : Fin 6) :
    linCoef (fun x => f x + g x) i = linCoef f i + linCoef g i := by
  simp only [linCoef]; ring

theorem linCoef_const (c : F) (i : Fin 6) :
    linCoef (fun _ => c) i = 0 := by
  simp only [linCoef, F_add_self]

theorem linCoef_smul (c : F) (f : (Fin 6 → F) → F) (i : Fin 6) :
    linCoef (fun x => c * f x) i = c * linCoef f i := by
  simp only [linCoef]; ring

theorem linCoef_coord (k i : Fin 6) :
    linCoef (fun x => x k) i = if i = k then 1 else 0 := by
  simp only [linCoef, Pi.zero_apply, zero_add, basis6, Pi.single_apply]
  split_ifs with h1 h2 <;> simp_all

theorem linCoef_sum {ι : Type} (s : Finset ι) (f : ι → (Fin 6 → F) → F) (i : Fin 6) :
    linCoef (fun x => ∑ k ∈ s, f k x) i = ∑ k ∈ s, linCoef (f k) i := by
  simp only [linCoef, Finset.sum_add_distrib]

theorem quadCoef_add (f g : (Fin 6 → F) → F) (i j : Fin 6) :
    quadCoef (fun x => f x + g x) i j = quadCoef f i j + quadCoef g i j := by
  simp only [quadCoef]; ring

theorem quadCoef_const (c : F) (i j : Fin 6) :
    quadCoef (fun _ => c) i j = 0 := by
  simp only [quadCoef]
  have h2 : (2 : F) = 0 := F_two_eq_zero
  linear_combination (2 * c) * h2

theorem quadCoef_smul (c : F) (f : (Fin 6 → F) → F) (i j : Fin 6) :
    quadCoef (fun x => c * f x) i j = c * quadCoef f i j := by
  simp only [quadCoef]; ring

theorem quadCoef_coord (k i j : Fin 6) :
    quadCoef (fun x => x k) i j = 0 := by
  simp only [quadCoef, Pi.zero_apply, zero_add, Pi.add_apply]
  have h2 : (2 : F) = 0 := F_two_eq_zero
  linear_combination (basis6 i k + basis6 j k) * h2

theorem quadCoef_sum {ι : Type} (s : Finset ι) (f : ι → (Fin 6 → F) → F) (i j : Fin 6) :
    quadCoef (fun x => ∑ k ∈ s, f k x) i j = ∑ k ∈ s, quadCoef (f k) i j := by
  simp only [quadCoef, Finset.sum_add_distrib]

theorem quadCoef_lin_sum {ι : Type} (s : Finset ι) (c : ι → F) (f : ι → (Fin 6 → F) → F)
    (i j : Fin 6) :
    quadCoef (fun x => ∑ k ∈ s, c k * f k x) i j = ∑ k ∈ s, c k * quadCoef (f k) i j := by
  rw [quadCoef_sum]
  exact Finset.sum_congr rfl fun k _ => quadCoef_smul (c k) (f k) i j

theorem quadCoef_affine_evalBelow {g : ℕ} (A : Affine (Fin 6) g) (bound : ℕ)
    (v : Fin g → (Fin 6 → F) → F) (i j : Fin 6) :
    quadCoef (fun x => A.evalBelow x bound (fun k _ => v k x)) i j =
      ∑ k : Fin g, (if k.val < bound then A.gat k * quadCoef (v k) i j else 0) := by
  simp only [Affine.evalBelow]
  rw [quadCoef_add, quadCoef_add, quadCoef_const, zero_add, quadCoef_lin_sum]
  have hlin : ∑ m : Fin 6, A.lin m * quadCoef (fun x => x m) i j = 0 := by
    simp [quadCoef_coord]
  rw [hlin, zero_add, quadCoef_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · exact quadCoef_smul (A.gat k) (v k) i j
  · exact quadCoef_const 0 i j

/-- Exact product formula for `quadCoef (f * g) i j`: depends only on values on `{∅, eᵢ, eⱼ, eᵢ+eⱼ}`,
hence holds for Boolean functions of *arbitrary* degree! -/
theorem quadCoef_mul (f g : (Fin 6 → F) → F) (i j : Fin 6) :
    quadCoef (fun x => f x * g x) i j =
      f 0 * quadCoef g i j + g 0 * quadCoef f i j +
      linCoef f i * linCoef g j + linCoef f j * linCoef g i +
      linCoef f i * quadCoef g i j + quadCoef f i j * linCoef g i +
      linCoef f j * quadCoef g i j + quadCoef f i j * linCoef g j +
      quadCoef f i j * quadCoef g i j := by
  simp only [quadCoef, linCoef]
  have h : ∀ (f0 fi fj fij g0 gi gj gij : F),
      f0 * g0 + fi * gi + fj * gj + fij * gij =
      f0 * (g0 + gi + gj + gij) + g0 * (f0 + fi + fj + fij) +
      (f0 + fi) * (g0 + gj) + (f0 + fj) * (g0 + gi) +
      (f0 + fi) * (g0 + gi + gj + gij) + (f0 + fi + fj + fij) * (g0 + gi) +
      (f0 + fj) * (g0 + gi + gj + gij) + (f0 + fi + fj + fij) * (g0 + gj) +
      (f0 + fi + fj + fij) * (g0 + gi + gj + gij) := by
    decide
  exact h _ _ _ _ _ _ _ _

/-- When both factors have zero quadratic coefficients on `(i, j)`, `quadCoef (f * g) i j` is
simply the wedge `fᵢ gⱼ + fⱼ gᵢ`. -/
theorem quadCoef_mul_of_zero {f g : (Fin 6 → F) → F} {i j : Fin 6}
    (hf : quadCoef f i j = 0) (hg : quadCoef g i j = 0) :
    quadCoef (fun x => f x * g x) i j = linCoef f i * linCoef g j + linCoef f j * linCoef g i := by
  rw [quadCoef_mul, hf, hg]
  ring

end TruthMines.Results.MultiplicativeComplexity
