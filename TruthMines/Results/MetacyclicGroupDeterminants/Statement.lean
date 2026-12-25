module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Statements for Integer Group Determinants of `C_{p^2} ⋊ C_p`

Core definitions of the nonabelian metacyclic group `MetacyclicGroup p` (`C_{p^2} ⋊ C_p`),
its integral group matrix `groupMatrix`, integer group determinant `groupDet`, and
`IsGroupDeterminant`, together with the headline claims resolving Panraksa's Section 8 open
question (`arXiv:2611.38870`) and Theorem A(c) divisibility threshold.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MetacyclicGroupDeterminants

/-- The nonabelian metacyclic group `C_{p^2} ⋊ C_p` of order `p^3` and exponent `p^2`,
represented by pairs `(a, b) ∈ ZMod (p^2) × ZMod p` with twisted multiplication
`(a, b) * (c, d) = (a + (1 + p)^b * c, b + d)`. -/
@[ext]
structure MetacyclicGroup (p : ℕ) where
  fst : ZMod (p ^ 2)
  snd : ZMod p
  deriving DecidableEq

namespace MetacyclicGroup

/-- Underlying equivalence with the product `ZMod (p^2) × ZMod p`. -/
def toProdEquiv (p : ℕ) : MetacyclicGroup p ≃ ZMod (p ^ 2) × ZMod p where
  toFun g := (g.fst, g.snd)
  invFun pair := ⟨pair.1, pair.2⟩
  left_inv g := by cases g; rfl
  right_inv pair := by cases pair; rfl

instance instFintype (p : ℕ) [NeZero p] : Fintype (MetacyclicGroup p) :=
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  Fintype.ofEquiv (ZMod (p ^ 2) × ZMod p) (toProdEquiv p).symm

/-- The automorphism factor `twist p b = (1 + p)^(b.val)` in `ZMod (p^2)`. -/
def twist (p : ℕ) (b : ZMod p) : ZMod (p ^ 2) :=
  (1 + (p : ZMod (p ^ 2))) ^ b.val

instance instOne (p : ℕ) : One (MetacyclicGroup p) := ⟨⟨0, 0⟩⟩

instance instMul (p : ℕ) : Mul (MetacyclicGroup p) :=
  ⟨fun left right => ⟨left.fst + twist p left.snd * right.fst, left.snd + right.snd⟩⟩

instance instInv (p : ℕ) : Inv (MetacyclicGroup p) :=
  ⟨fun elem => ⟨-(twist p (-elem.snd) * elem.fst), -elem.snd⟩⟩

end MetacyclicGroup

/-- The integral group matrix `(F (g * h⁻¹))_{g, h}` of `F : MetacyclicGroup p → ℤ`. -/
def groupMatrix {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) :
    Matrix (MetacyclicGroup p) (MetacyclicGroup p) ℤ :=
  fun row col => F (row * col⁻¹)

/-- The integer group determinant `D_{G_p}(F) = det (F (g * h⁻¹))`. -/
def groupDet {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) : ℤ :=
  Matrix.det (groupMatrix F)

/-- Predicate asserting that `m ∈ ℤ` occurs as an integer group determinant of `G_p`. -/
def IsGroupDeterminant (p : ℕ) [Fact p.Prime] (m : ℤ) : Prop :=
  ∃ F : MetacyclicGroup p → ℤ, groupDet F = m

/-- Uniform-`p` exclusion of `± p^(2*p + 3)` for every prime `p ≥ 5`
(Panraksa `arXiv:2611.38870`, Section 8). -/
def Claim.metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ¬ IsGroupDeterminant p ((p : ℤ) ^ (2 * p + 3)) ∧
    ¬ IsGroupDeterminant p (-((p : ℤ) ^ (2 * p + 3)))

/-- Divisibility threshold (Panraksa `arXiv:2611.38870`, Theorem A(c)):
for every odd prime `p`, `p ∣ groupDet F → p^(2*p + 3) ∣ groupDet F`. -/
def Claim.metacyclicGroupDeterminantDivisibilityThreshold_proved : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ F : MetacyclicGroup p → ℤ,
      (p : ℤ) ∣ groupDet F → (p : ℤ) ^ (2 * p + 3) ∣ groupDet F

/-- Direct divisibility threshold theorem (Panraksa Theorem A(c)). -/
def Claim.dvd_pow_two_mul_add_three_of_dvd_groupDet : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 →
    ∀ F : MetacyclicGroup p → ℤ, (p : ℤ) ∣ groupDet F →
      (p : ℤ) ^ (2 * p + 3) ∣ groupDet F

/-- Positive-sign exclusion: for every prime `p ≥ 5`, `(p : ℤ)^(2*p + 3)` is not an integer
group determinant of `C_{p^2} ⋊ C_p`. -/
def Claim.not_isGroupDeterminant_pow_two_mul_add_three : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 5 ≤ p →
    ¬ IsGroupDeterminant p ((p : ℤ) ^ (2 * p + 3))

/-- Negative-sign exclusion: for every prime `p ≥ 5`, `-((p : ℤ)^(2*p + 3))` is not an integer
group determinant of `C_{p^2} ⋊ C_p`. -/
def Claim.not_isGroupDeterminant_neg_pow_two_mul_add_three : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 5 ≤ p →
    ¬ IsGroupDeterminant p (-((p : ℤ) ^ (2 * p + 3)))

end TruthMines.Results.MetacyclicGroupDeterminants
