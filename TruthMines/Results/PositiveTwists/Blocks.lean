module

public import TruthMines.Results.PositiveTwists.Ledger
public import TruthMines.Results.PositiveTwists.PrimeBound

/-! # Local rows and columns for the three simultaneous tests -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Blocks

variable {ℓ : Nat.Primes}

open scoped Classical

def row (Q : Quadratic ℓ) (S : Finset Nat.Primes) (i : Idx ℓ) (p : Nat.Primes) : ℂ × ℂ :=
  let y := i.2.η p.val
  if p ∈ S then 0 else
  match i.1 with
  | .std => (y * Q.χ p.val, 0)
  | .sym => (y, y/2)
  | .alt => (y, -(y/2))

def col (Q : Quadratic ℓ) (S : Finset Nat.Primes) (j : Idx ℓ) (p : Nat.Primes) : ℂ × ℂ :=
  let y := j.2.η⁻¹ p.val
  if p ∈ S then 0 else
  match j.1 with
  | .std => (y * Q.χ p.val, 0)
  | .sym => (y/2, y)
  | .alt => (y/2, -y)

variable (Q : Quadratic ℓ) (S : Finset Nat.Primes)

theorem prod_bound {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

theorem row_bound (i : Idx ℓ) (p : Nat.Primes) : ‖row Q S i p‖ ≤ 1 := by
  have hy := i.2.η.norm_le_one (p.val : ZMod i.2.q)
  unfold row
  dsimp only
  split
  · simp
  cases i.1
  · exact max_le (prod_bound hy (Q.χ.norm_le_one _)) (by simp)
  · exact max_le hy (by rw [norm_div, norm_ofNat]; linarith)
  · exact max_le hy (by rw [norm_neg, norm_div, norm_ofNat]; linarith)

theorem col_bound (i : Idx ℓ) (p : Nat.Primes) : ‖col Q S i p‖ ≤ 1 := by
  have hy := i.2.η⁻¹.norm_le_one (p.val : ZMod i.2.q)
  unfold col
  dsimp only
  split
  · simp
  cases i.1
  · exact max_le (prod_bound hy (Q.χ.norm_le_one _)) (by simp)
  · exact max_le (by rw [norm_div, norm_ofNat]; linarith) hy
  · exact max_le (by rw [norm_div, norm_ofNat]; linarith) (by rwa [norm_neg])

theorem columns (E : Signs ℓ) : E.rows.Columns 1 (col Q S) := by
  refine ⟨le_rfl, col_bound Q S, ?_⟩
  intro i p
  change col Q S (turn i) p = reflected (col Q S i p)
  rcases i with ⟨t,w⟩
  cases t <;> by_cases hp : p ∈ S <;>
    simp only [col, turn, Twist.dual, hp, reflected, ↓reduceIte, Prod.fst_zero,
      Prod.snd_zero, map_mul, map_zero, map_neg, map_div₀, map_ofNat, Q.real, ← inverse_value] <;> rfl

/-- Diagonal, mixed and opposite-square cases of the same matrix. -/
def block (t u : Test) (a b : ℂ) :=
  if t = u then a else if t = .std then b/2 else if u = .std then b else 0

def direct (i j : Idx ℓ) := joint i.2.η j.2.η⁻¹
def mixed (Q : Quadratic ℓ) (i j : Idx ℓ) := joint Q.χ (direct i j)

theorem entries (hS : ℓ ∈ S) (i j : Idx ℓ) (p : Nat.Primes) (z : ℂ) :
    pairing (row Q S i p) (col Q S j p) * kernelFactor p z =
      block i.1 j.1 (Prime.mainTerm S (direct i j) p z)
        (Prime.mainTerm S (mixed Q i j) p z) := by
  by_cases hp : p ∈ S
  · simp [row, col, pairing, Prime.mainTerm, hp, block]
  have he : Q.χ p.val ^ 2 = 1 := by
    rw [← Q.at_good (p := p) (by rintro rfl; exact hp hS), Q.sign_square]
  rcases i with ⟨t,w⟩
  rcases j with ⟨u,v⟩
  cases t <;> cases u <;>
    simp only [row, col, pairing, Prime.mainTerm, direct, mixed, hp, block, joint_value,
      ↓reduceIte] <;> ring_nf <;> simp [he]

end Blocks

end TruthMines.Results.PositiveTwists
