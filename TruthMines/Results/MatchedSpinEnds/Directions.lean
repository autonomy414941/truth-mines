module

public import TruthMines.Results.MatchedSpinEnds.Variations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Directions of the separate tensor slots and fixed point cancellation. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

def scalar (m n : ℕ) (u : ℝ) : Point m n := (u,0)
def vector (m n : ℕ) (l : Low) : Point m n := (0,l,0)
def middle (n : ℕ) {m : ℕ} (e : Even m) : Point m n := (0,0,e,0)
def higher {m n : ℕ} (o : Odd m n) : Point m n := (0,0,0,o,0)
def transverse (m : ℕ) {n : ℕ} (w : Top n) : Point m n := (0,0,0,0,w)

variable {m n : ℕ} {A : Law m n} {g : Action m n}

@[simp] lemma scalar_zero (m n : ℕ) : scalar m n 0 = 0 := rfl

lemma Rotation.scalar_fixed (r : Rotation m n) (u : ℝ) :
    r.point (scalar m n u) = scalar m n u := by
  ext <;> simp [Rotation.point, scalar, Rotation.low, Rotation.mid, Rotation.next, Rotation.top]

lemma phase₁ (g : Action m n) (k : Ix) (hk : k ≠ 3) :
    character (first g.e₁ g.o₁) k ≠ 1 := by
  fin_cases k <;> simp [character, first] at hk ⊢ <;>
    intro e <;> have he := congrArg re e <;> norm_num at he

lemma phase₂ (g : Action m n) (k : Ix) (hk : k ≠ 3) :
    character (second g.e₂ g.o₂) k ≠ 1 := by
  fin_cases k <;> simp [character, second] at hk ⊢ <;>
    intro e <;> have he := congrArg re e <;> norm_num at he

lemma scalar_cancel {x a : ℂ} (ha : a ≠ 1) (h : x = a*x) : x = 0 := by
  exact (mul_eq_zero.mp (show (a-1)*x = 0 by rw [sub_mul, one_mul, ← h, sub_self])).resolve_left
    (sub_ne_zero.mpr ha)

lemma Natural.first_fixed (h : Natural A g) {k : Ix} (hk : k ≠ 3) {p : Point m n}
    (hp : (first g.e₁ g.o₁).point p = p) : correction A k p = 0 := by
  have e := h.first_eq k p
  rw [hp] at e
  exact scalar_cancel (phase₁ g k hk) e

lemma Natural.second_fixed (h : Natural A g) {k : Ix} (hk : k ≠ 3) {p : Point m n}
    (hp : (second g.e₂ g.o₂).point p = p) : correction A k p = 0 := by
  have e := h.second_eq k p
  rw [hp] at e
  exact scalar_cancel (phase₂ g k hk) e

lemma Natural.scalar_zero (h : Natural A g) {k : Ix} (hk : k ≠ 3) (u : ℝ) :
    correction A k (scalar m n u) = 0 := h.first_fixed hk (Rotation.scalar_fixed _ u)

end TruthMines.Results.MatchedSpinEnds
