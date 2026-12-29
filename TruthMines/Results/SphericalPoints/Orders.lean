module

public import TruthMines.Results.SphericalPoints.Vanishing

/-!
# Constraints on a hypothetical common root

Let `bᵢ` be the order of the ith coordinate at the root and put
`tᵢ = pᵢ bᵢ`. At a minimum of the three `tᵢ` the Jacobian forces
`∑ b ≤ 1 + tᵢ`. The Hessian gives `2 ∑ b ≥ 2 + tⱼ + tₖ`.
Equality in both would cancel the leading term of the Jacobian.
-/

@[expose] public section

namespace SphericalPoints.Vanishing

theorem forced (s : Signature) (b : Slot → ℕ) (i : Slot)
    (hb : ∀ j, b j ≤ s.n j)
    (hi : ∀ j, b i*s.p i ≤ b j*s.p j)
    (hj : b i.next+b i.prev ≤ 1+b i*(s.p i-1))
    (hh : b i < s.n i →
      2 + b i.next*(s.p i.next-2) + b i.prev*(s.p i.prev-2) ≤ 2*b i) :
    b i.next+b i.prev = 1+b i*(s.p i-1) ∧
      s.n i.next*b i.prev = s.n i.prev*b i.next := by
  have hn : b i < s.n i := by
    by_contra! h
    have hr : ∀ j, b j = s.n j := by
      intro j
      refine (hb j).antisymm ?_
      apply Nat.le_of_mul_le_mul_right _ (s.ppos j)
      rw [s.product, ← s.product i]
      exact (Nat.mul_le_mul_right _ h).trans (hi j)
    rw [hr, hr, hr, Nat.mul_sub, s.product, Nat.mul_one] at hj
    have := s.balance i
    have := s.le_m i
    omega
  specialize hh hn
  have h₁ := hi i.next
  have h₂ := hi i.prev
  have h₃ (j : Slot) := Nat.mul_le_mul_left (b j) (s.hp j)
  have h₄ := h₃ i.next
  have h₅ := h₃ i.prev
  have h₆ := h₃ i
  rw [Nat.mul_sub, Nat.mul_sub] at hh
  rw [Nat.mul_sub, Nat.mul_one] at hj ⊢
  refine ⟨by omega, ?_⟩
  have he : b i.prev*s.p i.prev = b i.next*s.p i.next := by omega
  apply Nat.eq_of_mul_eq_mul_right (s.ppos i.prev)
  apply Nat.eq_of_mul_eq_mul_right (s.ppos i.next)
  calc
    _ = s.n i.next*s.p i.next*(b i.prev*s.p i.prev) := by ring
    _ = s.n i.prev*s.p i.prev*(b i.next*s.p i.next) := by rw [he, s.product, s.product]
    _ = _ := by ring

end SphericalPoints.Vanishing
