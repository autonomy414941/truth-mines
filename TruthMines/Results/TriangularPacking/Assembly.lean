module

public import TruthMines.Results.TriangularPacking.Counting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

/-!
## Assembly at widths 8t + 5 and 8t + 7

The local and external packings have disjoint supports. Counting
them together attains the three nested floors, including the last
rounding at widths congruent to five.
-/

theorem combined (t : ℕ) {d : ℕ} (hd : d = 0 ∨ d = 2) :
    Feasible (8*t + 5 + d) (total t d) := by
  let L : GroupId t → Region (Letter t d) := Local
  let C : Idx t × Idx t × Idx t → Region (Letter t d) :=
    fun p => Cell p.1 p.2.1 p.2.2
  have inside := Fits.family univ L (localCount d)
    (fun g _ => local_fits hd g) (fun _ _ _ _ _ _ _ h h' => Local.unique h h')
  have outside := Fits.family univ C (fun p => weight d p.1 p.2.1 p.2.2)
    (fun _ _ => weight_fits hd _ _ _) (by
      rintro ⟨i, j, k⟩ _ ⟨a, b, c⟩ _ x y z h h'
      obtain ⟨rfl, rfl, rfl⟩ := Cell.unique h h'
      rfl)
  have both := inside.union outside (by
    rintro x y z ⟨g, _, h⟩ ⟨p, _, h'⟩
    exact Local.no_cell h h')
  apply both.full
  simp [Letter, Idx]
  omega

theorem reach5 (t : ℕ) : Feasible (8*t+5) (bound (8*t+5)) := by
  have h := total_formula t 0
  simp only [↓reduceIte] at h
  have a : (8*t+5) / 2 = 4*t+2 := by omega
  have b : (8*t+5) * (4*t+2) / 2 = (8*t+5)*(2*t+1) := by
    rw [show (8*t+5) * (4*t+2) = (8*t+5)*(2*t+1)*2 by ring]
    omega
  have e : (8*t+5)*((8*t+5)*(2*t+1)) = 2 * total t 0 + 1 := by
    linarith only [h]
  have c : bound (8*t+5) = total t 0 := by
    unfold bound
    rw [a, b, e]
    omega
  rw [c]
  exact combined t (Or.inl rfl)

theorem reach7 (t : ℕ) : Feasible (8*t+7) (bound (8*t+7)) := by
  have h := total_formula t 2
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
  have a : (8*t+7) / 2 = 4*t+3 := by omega
  have b : (8*t+7)*(4*t+3) / 2 = 16*t^2+26*t+10 := by
    rw [show (8*t+7)*(4*t+3) = 2*(16*t^2+26*t+10)+1 by ring]
    omega
  have e : (8*t+7)*(16*t^2+26*t+10) = 2 * total t 2 := by
    linarith only [h]
  have c : bound (8*t+7) = total t 2 := by
    unfold bound
    rw [a, b, e]
    omega
  rw [c]
  exact combined t (Or.inr rfl)

end TruthMines.Results.TriangularPacking
