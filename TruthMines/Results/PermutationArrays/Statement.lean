module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log

/-! # Statements for permutation arrays in the Hamming metric -/

@[expose] public section

open Function Finset Sum
open scoped Classical

namespace TruthMines.Results.PermutationArrays

/-- An array of `m` permutations of length `n` at minimum Hamming distance at least `n - 1`. -/
def HasArray (n m : ℕ) : Prop :=
  ∃ C : Finset (Equiv.Perm (Fin n)), C.card = m ∧
    ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → n - 1 ≤ #{i | σ i ≠ τ i}

/-- Two words agree in at most one position. -/
def AtMostOne {X Y : Type*} (f g : X → Y) : Prop :=
  ∀ ⦃x y⦄, f x = g x → f y = g y → x = y

/-- Insert every symbol of `J` simultaneously, one per designated old position. -/
noncomputable def insertAll {X J : Type*} (f : X → X) (p : J → X) : X ⊕ J → X ⊕ J
  | inl x => if h : ∃ j, p j = x then inr h.choose else inl (f x)
  | inr i => inl (f (p i))

/-- A parallel insertion scheme with row set `W` and block set `I`.
Different symbols in one block may have overlapping supports. -/
structure ParallelInsertion (E I W : Type*) [Field E] (r : ℕ) where
  block : W → I
  base : I → E → E
  perm : ∀ i, Injective (base i)
  shift : W → E
  unique : ∀ ⦃x y⦄, block x = block y → shift x = shift y → x = y
  pos : W → Fin r → E
  distinct : ∀ x, Injective (pos x)
  separate_pos : ∀ ⦃x y⦄ (j), pos x j = pos y j → block x = block y
  separate_val : ∀ ⦃x y⦄ (j),
    base (block x) (pos x j) + shift x = base (block y) (pos y j) + shift y →
      block x = block y
  distance : ∀ ⦃x y⦄, x ≠ y →
    AtMostOne (insertAll (fun t => base (block x) t + shift x) (pos x))
      (insertAll (fun t => base (block y) t + shift y) (pos y))

/-- Feasibility of `m` fully inserted rows on an old alphabet of size `n`. -/
def HasParallelInsertion (n r m : ℕ) : Prop :=
  ∃ (E I W : Type) (_ : Field E) (_ : Fintype E) (_ : Fintype I) (_ : Fintype W),
    Fintype.card E = n ∧ Fintype.card W = m ∧ Nonempty (ParallelInsertion E I W r)

/-- A set of permutations on `n` letters at Hamming distance at least `n - 2`. -/
def HasTwoAgreementArray (n m : ℕ) : Prop :=
  ∃ C : Finset (Equiv.Perm (Fin n)), C.card = m ∧
    ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → n - 2 ≤ #{i | σ i ≠ τ i}

/-- The 36 lengths up to 600 with prior Table 1 lower bounds and new lower bounds. -/
def improvements : List (ℕ × ℕ × ℕ) :=
  [(52, 260, 342),
   (66, 455, 510),
   (85, 595, 732),
   (86, 595, 740),
   (123, 738, 1326),
   (124, 744, 1326),
   (171, 1368, 2190),
   (172, 1368, 2190),
   (175, 1225, 2202),
   (259, 3108, 4086),
   (260, 3108, 4092),
   (261, 2088, 4100),
   (262, 2096, 4098),
   (291, 1746, 4902),
   (292, 1752, 4902),
   (295, 1770, 4914),
   (296, 2072, 4938),
   (297, 2970, 4952),
   (298, 2980, 4968),
   (363, 2541, 6846),
   (364, 2548, 6846),
   (365, 3650, 6852),
   (366, 2555, 6860),
   (369, 5535, 6896),
   (370, 5535, 6912),
   (371, 5565, 6889),
   (531, 7965, 12150),
   (532, 7965, 12150),
   (533, 6396, 12156),
   (534, 6396, 12164),
   (535, 8025, 12162),
   (536, 8025, 12186),
   (537, 8055, 12200),
   (538, 8055, 12216),
   (539, 8085, 12193),
   (540, 8085, 12254)]

/-- The chosen interval length on the prime alphabet. -/
def primeWidth (p : ℕ) := p.sqrt - 2 * (p.sqrt.sqrt + 3)

/-! ## Claims -/

def Claim.quadratic_extension : Prop :=
  ∀ {q r m : ℕ}, IsPrimePow q → 2 ≤ r → 2 * r ≤ q + 1 →
    HasArray r m → HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + m)

def Claim.quadratic_translation : Prop :=
  ∀ {q r : ℕ}, IsPrimePow q → 2 ≤ r → 2 * r ≤ q + 1 →
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + r)

def Claim.quadratic_affine : Prop :=
  ∀ {q r : ℕ}, IsPrimePow q → IsPrimePow r → 2 * r ≤ q + 1 →
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + r * (r - 1))

def Claim.quadratic_pair : Prop :=
  ∀ {q : ℕ}, IsPrimePow q → 4 ≤ q → HasArray (q ^ 2 + 2) (q * (q ^ 2 - 1) + 6)

def Claim.distinct_lengths : Prop :=
  improvements.length = 36 ∧ (improvements.map Prod.fst).Nodup ∧
    ∀ e ∈ improvements, 3 ≤ e.1 ∧ e.1 ≤ 600

def Claim.table_improvements : Prop :=
  ∀ e ∈ improvements, e.2.1 < e.2.2 ∧ HasArray e.1 e.2.2

def Claim.parallel_insertion_bound : Prop :=
  ∀ {q r m : ℕ}, HasParallelInsertion (q ^ 2) r m → 3 ≤ q → 2 ≤ r → m ≤ q * (q ^ 2 - 1)

def Claim.parallel_insertion_iff : Prop :=
  ∀ {q r : ℕ}, IsPrimePow q → 3 ≤ q →
    (HasParallelInsertion (q ^ 2) r (q * (q ^ 2 - 1)) ↔ 2 * r ≤ q + 1)

def Claim.parallel_insertion_sqrt_bound : Prop :=
  ∀ {q r m : ℕ}, HasParallelInsertion q r m → 1 ≤ r → (m : ℝ) ≤ q * √(q : ℝ)

def Claim.contraction_bounds : Prop :=
  (1624 < 1642 ∧ HasArray 232 1642) ∧
  (2170 < 2179 ∧ HasArray 310 2179) ∧
  (2415 < 2772 ∧ HasArray 346 2772) ∧
  (3822 < 4103 ∧ HasArray 546 4103) ∧
  (3892 < 5576 ∧ HasArray 556 5576) ∧
  (3934 < 4508 ∧ HasArray 562 4508) ∧
  (4680 < 5576 ∧ HasArray 586 5576) ∧
  (4784 < 5094 ∧ HasArray 598 5094)

def Claim.prime_successor_array : Prop :=
  ∀ {p : ℕ}, p.Prime → 6561 ≤ p →
    HasParallelInsertion p 1 (p / primeWidth p * primeWidth p ^ 2) ∧
      HasArray (p + 1) (p / primeWidth p * primeWidth p ^ 2 + p)

def Claim.prime_successor_bound : Prop :=
  ∀ {p : ℕ}, p.Prime → 6561 ≤ p →
    ∃ m : ℕ, HasParallelInsertion p 1 m ∧ HasArray (p + 1) (m + p) ∧
      (p : ℝ) * (√(p : ℝ) - 2 * √(√(p : ℝ)) - 7) ≤ (m : ℝ) + p ∧ (m : ℝ) ≤ p * √(p : ℝ)

def Claim.prime_power_offset_insertion : Prop :=
  ∀ {q b k r : ℕ}, IsPrimePow q → 1 ≤ k →
    b * k ≤ q - 1 → 32 * (r * (k + 1)) ^ 2 ≤ q - 1 →
    ∃ m : ℕ, HasParallelInsertion q r m ∧ b * (q * k ^ (2 * r)) ≤ 2 * q ^ r * m

def Claim.prime_power_offset_scheme : Prop :=
  ∀ {q r : ℕ}, IsPrimePow q → 1 ≤ r → 42 * r ≤ q.sqrt →
    ∃ m : ℕ, HasParallelInsertion q r m ∧
      3 * (r : ℝ) * q * √(q : ℝ) ≤ (8 * (r : ℝ)) ^ (2 * r) * m

def Claim.prime_power_offset_bound : Prop :=
  ∀ {q r : ℕ}, IsPrimePow q → 1 ≤ r → 42 * r ≤ q.sqrt →
    ∃ m : ℕ, HasArray (q + r) m ∧
      3 * (r : ℝ) * q * √(q : ℝ) ≤ (8 * (r : ℝ)) ^ (2 * r) * m

def Claim.reciprocal_logarithmic_bound : Prop :=
  ∀ {q : ℕ}, IsPrimePow q → q % 6 = 5 →
    ∀ k : ℕ, 2 ^ (6 * k + 15) ≤ q → HasTwoAgreementArray q ((k + 2) * q ^ 2)

def Claim.reciprocal_floor_bound : Prop :=
  ∀ {q : ℕ}, IsPrimePow q → q % 6 = 5 → 2 ^ 15 ≤ q →
    HasTwoAgreementArray q (((Nat.log 2 q - 15) / 6 + 2) * q ^ 2)

def Claim.reciprocal_power_of_5_bound : Prop :=
  ∀ {q : ℕ} (n : ℕ), q = 5 ^ (2 * n + 1) →
    ∀ k : ℕ, (4 * 2 ^ k + 2) ^ 2 ≤ q → HasTwoAgreementArray q ((k + 2) * q ^ 2)

def Claim.reciprocal_prime_examples : Prop :=
  HasTwoAgreementArray 53 11236 ∧ HasTwoAgreementArray 89 39605 ∧
  HasTwoAgreementArray 167 167334 ∧ HasTwoAgreementArray 491 1687567

end TruthMines.Results.PermutationArrays
