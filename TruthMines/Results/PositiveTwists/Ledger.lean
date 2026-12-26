module

public import TruthMines.Results.PositiveTwists.Family

/-! # Bounding the archimedean slope requirement independently of the exceptional prime -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

/-- These will be ratios of products of the actual primitive root numbers. -/
structure Signs (ℓ : Nat.Primes) where
  ε : Idx ℓ → ℂ
  unit : ∀ i, ‖ε i‖ = 1
  sym : ∀ i, ε (turn i) = conj (ε i)

variable {ℓ : Nat.Primes}

theorem book_value (i : Idx ℓ) :
    catalog (book i) = (1 + Real.log i.2.q) * Real.exp (-4 * Real.log i.2.q) := rfl

theorem row_count (ℓ : Nat.Primes) :
    Summable (fun i : Idx ℓ => (1 + Real.log i.2.q) * Real.exp (-4 * Real.log i.2.q)) := by
  simpa only [Function.comp_def, book_value] using catalog_sum.comp_injective (book_inj (ℓ := ℓ))

def Signs.rows (E : Signs ℓ) : Rows (Idx ℓ) where
  dual := turn
  key := origin ℓ
  q i := Real.log i.2.q
  sign := E.ε
  β := 4
  symm := turn_involutive
  fixed := turn_origin _
  q_dual _ := rfl
  q_key := by change Real.log (↑(1:ℕ)) = 0; simp
  q_nonneg i := Real.log_nonneg (by exact_mod_cast NeZero.pos i.2.q)
  sign_unit := E.unit
  sign_dual := E.sym
  exponent := by norm_num
  count := row_count ℓ

def allMass := 1 + ∑' i, catalog i * (∫ t, Rows.ordinateMajor t)

theorem Signs.mass (E : Signs ℓ) : E.rows.mass ≤ allMass := by
  have h : 0 ≤ ∫ t, Rows.ordinateMajor t := by
    apply integral_nonneg
    intro
    unfold Rows.ordinateMajor
    positivity
  unfold Rows.mass allMass
  apply add_le_add_right
  apply Summable.tsum_le_tsum_of_inj (book (ℓ := ℓ)) book_inj
    (fun i _ => mul_nonneg (catalog_pos _) h) _ E.rows.weight_sum (catalog_sum.mul_right _)
  intro i
  rw [book_value, ← integral_const_mul]
  exact integral_mono (E.rows.weight_int i) (Rows.int_ordinateMajor.const_mul _)
    (E.rows.weight_bound i)

/-- This absolute bound is chosen before the degree and the auxiliary character. -/
def maxSlope := 10^7 * (10000 * 3000 * allMass + 4 + 1)

theorem Signs.slope (E : Signs ℓ) :
    E.rows.slope (E.rows.budget 3000) ≤ maxSlope := by
  unfold maxSlope Rows.slope Rows.budget
  rw [show E.rows.β = 4 from rfl]
  linarith [E.mass]

end TruthMines.Results.PositiveTwists
