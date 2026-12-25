module

public import TruthMines.Results.UnitLengths.Orbitals
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Vectors fixed by a point stabilizer
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MulAction

variable {X Y G : Type*} [Fintype X] [DecidableEq X]

/-- A constant vector with one exceptional entry. -/
def peak (x : X) (t b : ℚ) : X → ℚ :=
  Pi.single x t + fun _ => b

omit [Fintype X] in
lemma peak_apply (x : X) (t b : ℚ) (z : X) :
    peak x t b z = (if z = x then t else 0) + b := by
  simp [peak, Pi.single_apply]

lemma sum_peak (x : X) (t b : ℚ) :
    ∑ z, peak x t b z = t + Fintype.card X * b := by
  simp [peak_apply, Finset.sum_add_distrib]

lemma dot_peak (x z : X) (t b : ℚ) :
    peak x t b ⬝ᵥ peak z t b =
      (if x = z then t^2 else 0) + 2*t*b + Fintype.card X*b^2 := by
  rw [peak,peak, add_dotProduct, single_dotProduct, Pi.add_apply, Pi.single_apply,
    dotProduct_add, dotProduct_single]
  have hs : (fun _ : X => b) ⬝ᵥ (fun _ => b) = Fintype.card X * (b*b) := by
    simp [dotProduct]
  rw [hs]
  split <;> ring

omit [Fintype X] in
lemma peak_reindex [DecidableEq Y] (e : X ≃ Y) (x : X) (t b : ℚ) :
    (fun z => peak (e x) t b (e z)) = peak x t b := by
  ext
  simp [peak_apply]

variable [Group G] [MulAction G X]

omit [Fintype X] in
lemma Two.peak (h : Two G X) (x z : X) (hx : x ≠ z) (u : X → ℚ)
    (hu : ∀ g ∈ stabilizer G x, ∀ v, u (g • v) = u v) :
    u = UnitLengths.peak x (u x - u z) (u z) := by
  ext i
  rw [peak_apply]
  split
  · subst i; simp
  · next hi =>
    obtain ⟨g,hg,hg'⟩ := h x i z (Ne.symm hi) hx
    rw [zero_add,← hg',hu g hg]

end TruthMines.Results.UnitLengths
