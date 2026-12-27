module

public import TruthMines.Results.MatchedSpinEnds.Directions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The two rotation characters annihilate low vector terms through quadratic order. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n}

def inP (v : Low) : Low := ![v 0,v 1,0,0]
def inQ (v : Low) : Low := ![0,0,v 2,v 3]

lemma vector_split (m n : ℕ) (v : Low) :
    vector m n v = vector m n (inP v) + vector m n (inQ v) := by
  have e : v = inP v + inQ v := by
    funext i
    fin_cases i <;> simp [inP, inQ]
  simp [vector, ← e]

lemma Rotation.on_vector (r : Rotation m n) (u t : ℝ) (v : Low) :
    r.point (scalar m n u + t • vector m n v) =
    scalar m n u + t • vector m n (r.low v) := by
  ext <;> simp [point, scalar, vector, low, mid, next, top, mul_left_comm]

lemma Natural.p_zero (h : Natural A g) {k : Ix} (hk : k ≠ 3) (v : Low) (u t : ℝ) :
    correction A k (scalar m n u + t • vector m n (inP v)) = 0 := by
  apply h.second_fixed hk
  rw [Rotation.on_vector]
  have e : (second g.e₂ g.o₂).low (inP v) = inP v := by
    funext i
    fin_cases i <;> simp [second, Rotation.low, inP]
  rw [e]

lemma Natural.q_zero (h : Natural A g) {k : Ix} (hk : k ≠ 3) (v : Low) (u t : ℝ) :
    correction A k (scalar m n u + t • vector m n (inQ v)) = 0 := by
  apply h.first_fixed hk
  rw [Rotation.on_vector]
  have e : (first g.e₁ g.o₁).low (inQ v) = inQ v := by
    funext i
    fin_cases i <;> simp [first, Rotation.low, inQ]
  rw [e]

lemma Natural.vector_linear (h : Natural A g) {k : Ix} (hk : k ≠ 3) (v : Low) (u : ℝ) :
    fderiv ℝ (correction A k) (scalar m n u) (vector m n v) = 0 := by
  have hd := (h.smooth k).differentiable (by decide)
  rw [vector_split, map_add, first_zero hd (h.p_zero hk v u), first_zero hd (h.q_zero hk v u),
    add_zero]

lemma Natural.vector_quad (h : Natural A g) (v : Low) :
    quad (correction A 0) (vector m n v) = 0 := by
  rw [vector_split]
  apply quad_zero (h.smooth 0)
  · intro t
    simpa using h.p_zero (k := 0) (by decide) v 0 t
  · intro t
    simpa using h.q_zero (k := 0) (by decide) v 0 t
  intro t
  let r := second g.e₂ g.o₂
  have hc : character r 0 = -1 := by simp [r, character, second]
  have hv : r.low (r.low v) = inP v - inQ v := by
    funext i
    fin_cases i <;> simp [r, Rotation.low, second, inP, inQ]
  have he : vector m n (inP v - inQ v) =
      vector m n (inP v) - vector m n (inQ v) := by simp [vector]
  have h₁ := h.second_eq 0 (scalar m n 0 + t • vector m n v)
  have h₂ := h.second_eq 0 (scalar m n 0 + t • vector m n (r.low v))
  rw [Rotation.on_vector, hc] at h₁ h₂
  rw [hv, he, h₁] at h₂
  simpa [vector_split m n v] using h₂.symm

end TruthMines.Results.MatchedSpinEnds
