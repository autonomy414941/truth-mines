module

public import TruthMines.Results.AffineTriples.Residues

/-! # Using the first two binary digits -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

def Parity (X : ISet) (p : ℤ) := ∀ x ∈ X, x % 2 = p

def Opp (p q : ℤ) := (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)

theorem Opp.rev {p q : ℤ} (h : Opp p q) : Opp q p := by unfold Opp at *; tauto

theorem parity_slice (X : ISet) (p : ℤ) : Parity (slice X 2 p) p :=
  fun _ h => (mem_slice.mp h).2

theorem parities (X : ISet) {p q : ℤ} (h : Opp p q) :
    Parts X (slice X 2 p) (slice X 2 q) where
  mem x := by
    by_cases hx : x ∈ X
    · simp only [mem_slice, hx, true_and, true_iff]
      unfold Opp at h
      omega
    · simp [hx]
  sep x hx hy := by
    have := (mem_slice.mp hx).2
    have := (mem_slice.mp hy).2
    unfold Opp at h
    omega

theorem parity_target (X Z : ISet) {Y : ISet} {p : ℤ} (hp : Parity Y p) {d : ℤ} (he : d%2 = 0) :
    hits X Y Z d = hits X Y (slice Z 2 p) d := by
  apply keep_last
  intro x _ y hy z _ e
  have := hp y hy
  omega

theorem both_parts (X Y Z : ISet) {p q d : ℤ} (h : Opp p q) (he : d%2 = 0) :
    hits X Y Z d = hits X (slice Y 2 p) (slice Z 2 p) d +
      hits X (slice Y 2 q) (slice Z 2 q) d := by
  rw [(parities Y h).mid, parity_target X Z (parity_slice Y p) he,
    parity_target X Z (parity_slice Y q) he]

theorem bits {X : ISet} {p : ℤ} (hx : Parity X p) :
    Parts X (slice X 4 p) (slice X 4 (p+2)) where
  mem x := by
    by_cases ha : x ∈ X
    · have h := hx x ha
      simp only [mem_slice, ha, true_and, true_iff]
      omega
    · simp [ha]
  sep x h g := by
    have := (mem_slice.mp h).2
    have := (mem_slice.mp g).2
    omega

theorem bits_equal {X Y : ISet} (Z : ISet) {p d : ℤ}
    (hx : Parity X p) (hy : Parity Y p) (hd : d%4 = 0) :
    hits X Y Z d = hits X (slice Y 4 p) (slice Z 4 p) d +
      hits X (slice Y 4 (p+2)) (slice Z 4 (p+2)) d := by
  rw [(bits hy).mid]
  apply congrArg₂ (· + ·)
  all_goals
    apply keep_last
    intro x h y k z _ e
    have := hx x h
    have := hy y (mem_slice.mp k).1
    have := (mem_slice.mp k).2
    omega

theorem bits_ne {X Y : ISet} (Z : ISet) {p q d : ℤ}
    (hx : Parity X p) (hy : Parity Y q) (hp : Opp p q) (hd : d%4 = 0) :
    hits X Y Z d = hits X (slice Y 4 q) (slice Z 4 (q+2)) d +
      hits X (slice Y 4 (q+2)) (slice Z 4 q) d := by
  rw [(bits hy).mid]
  unfold Opp at hp
  apply congrArg₂ (· + ·)
  all_goals
    apply keep_last
    intro x h y k z _ e
    have := hx x h
    have := (mem_slice.mp k).2
    omega

theorem opposite_cap {X Y : ISet} {p q : ℤ}
    (hx : Parity X p) (hy : Parity Y q) (hp : Opp p q) :
    hits X Y Y 0 ≤ wt Y ^ 2 / 2 := by
  rw [bits_ne Y hx hy hp (by decide), (bits hy).weight]
  have h := add_le_add (cap_last X (slice Y 4 q) (slice Y 4 (q+2)) 0)
    (cap_last X (slice Y 4 (q+2)) (slice Y 4 q) 0)
  linarith only [h, sq_nonneg (wt (slice Y 4 q) - wt (slice Y 4 (q+2)))]

end TruthMines.Results.AffineTriples
