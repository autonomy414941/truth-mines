module

public import TruthMines.Results.MatchedSpinEnds.ExtraVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Two spatial indices cannot carry the principal curvature character. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n}

abbrev Two := Ix → Ix → ℝ × ℝ

def blockP (b : Two) : Two := fun i j => if i.val < 2 ∧ j.val < 2 then b i j else 0
def blockQ (b : Two) : Two := fun i j => if 2 ≤ i.val ∧ 2 ≤ j.val then b i j else 0
def off (b : Two) : Two := fun i j => if (i.val < 2 ↔ j.val < 2) then 0 else b i j

def matrixSlot (m n : ℕ) (b : Two) : Point m n := middle n ((0 : Slots m), b)

def Rotation.array (r : Rotation m n) (b : Two) : Two :=
  fun i j => r.sign i • r.sign j • b (r.back i) (r.back j)

lemma Rotation.on_matrix (r : Rotation m n) (u t : ℝ) (b : Two) :
    r.point (scalar m n u + t • matrixSlot m n b) =
      scalar m n u + t • matrixSlot m n (r.array b) := by
  ext <;> simp [point, scalar, matrixSlot, middle, array, low, mid, next, top, mul_left_comm]

lemma matrix_split (n : ℕ) (z : Slots m) (b : Two) :
    middle n (z,b) = middle n (z,0) + matrixSlot m n (blockP b) +
      matrixSlot m n (blockQ b) + matrixSlot m n (off b) := by
  have e : b = blockP b + blockQ b + off b := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [blockP, blockQ, off]
  simp [middle, matrixSlot, ← e]

lemma Natural.block_p (h : Natural A g) (u t : ℝ) (b : Two) :
    correction A 0 (scalar m n u + t • matrixSlot m n (blockP b)) = 0 := by
  apply h.second_fixed (by decide)
  rw [Rotation.on_matrix]
  have e : (second g.e₂ g.o₂).array (blockP b) = blockP b := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [Rotation.array, second, blockP]
  rw [e]

lemma Natural.block_q (h : Natural A g) (u t : ℝ) (b : Two) :
    correction A 0 (scalar m n u + t • matrixSlot m n (blockQ b)) = 0 := by
  apply h.first_fixed (by decide)
  rw [Rotation.on_matrix]
  have e : (first g.e₁ g.o₁).array (blockQ b) = blockQ b := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [Rotation.array, first, blockQ]
  rw [e]

lemma Natural.off_linear (h : Natural A g) (u : ℝ) (b : Two) :
    fderiv ℝ (correction A 0) (scalar m n u) (matrixSlot m n (off b)) = 0 := by
  apply even_zero ((h.smooth 0).differentiable (by decide))
  intro t
  let r := first g.e₁ g.o₁
  have hc : character r 0 = -1 := by simp [r, character, first]
  have hb : r.array (r.array (off b)) = -off b := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [r, Rotation.array, first, off]
  have he : matrixSlot m n (-off b) = -matrixSlot m n (off b) := by
    simp [matrixSlot, middle]
  have h₁ := h.first_eq 0 (scalar m n u + t • matrixSlot m n (off b))
  have h₂ := h.first_eq 0 (scalar m n u + t • matrixSlot m n (r.array (off b)))
  rw [Rotation.on_matrix, hc] at h₁ h₂
  rw [hb, he, h₁] at h₂
  simpa using h₂.symm

lemma Natural.middle_linear (h : Natural A g) (u : ℝ) (e : Even m) :
    fderiv ℝ (correction A 0) (scalar m n u) (middle n e) = 0 := by
  have hd := (h.smooth 0).differentiable (by decide)
  obtain ⟨z,b⟩ := e
  rw [matrix_split, map_add, map_add, map_add, h.extra_linear,
    first_zero hd (fun t => h.block_p u t b), first_zero hd (fun t => h.block_q u t b),
    h.off_linear, add_zero, add_zero, add_zero]

end TruthMines.Results.MatchedSpinEnds
