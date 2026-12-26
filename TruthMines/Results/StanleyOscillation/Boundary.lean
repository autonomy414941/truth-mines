module

public import TruthMines.Results.StanleyOscillation.Power

/-!
# Background and boundary

At the minimum anchor degree there may be a whole coordinate plane
of extra standard monomials. The two planes can occur together only
in even powers. The remaining monomials are governed by the quotas.
-/

@[expose] public section

namespace TruthMines.Results.StanleyOscillation

open V Core.Combinatorics

def sideA (k : ℕ) (x : Exp) :=
  x u + x v = 4*k ∧ x u % 2 ≠ 0 ∧ B x = 0

def sideB (k : ℕ) (x : Exp) :=
  x u + x v = 4*k ∧ x u % 2 ≠ k % 2 ∧ A x = 0

def side (k : ℕ) (x : Exp) := sideA k x ∨ sideB k x

def extra (k : ℕ) (x : Exp) := side k x ∧ C x = 0

theorem standard_iff (k : ℕ) (x : Exp) :
    x ∈ (ordinary ideal k)ᶜ ↔ ¬Quota k x ∨ extra k x := by
  rw [Set.mem_compl_iff, power_iff]
  unfold Row extra side sideA sideB
  tauto

theorem exclusive {k : ℕ} (hk : k%2 = 1) {x : Exp}
    (h : sideB k x) : ¬sideA k x := by
  unfold sideB at h
  unfold sideA
  omega

def top (k : ℕ) := 4*k+1

def stem (k : ℕ) (x : Exp) := vec (min (x u) (top k)) (min (x v) (top k))
  (min (x a₁) (top k)) (min (x a₂) (top k)) (min (x b₁) (top k)) (min (x b₂) (top k)) 0 0 0

theorem stem_quota (k : ℕ) (x : Exp) : Quota k (stem k x) ↔ Quota k x := by
  simp only [Quota, A, B, stem, vec, top]
  omega

theorem stem_side (k : ℕ) (x : Exp) : side k (stem k x) ↔ side k x := by
  simp only [side, sideA, sideB, A, B, stem, vec, top]
  omega

theorem stem_bound (k : ℕ) (x : Exp) (i : V) : stem k x i ≤ top k := by
  cases i <;> simp [stem, vec]

end TruthMines.Results.StanleyOscillation
