module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Statements for Mixed Binary and Ternary Hamming Codes

Formal specifications for upper bounds and optimality results on unrestricted
mixed binary and ternary codes over `{0, 1}^b × {0, 1, 2}^t`, including the
distance-7 four-bit eight-trit grid reduction (`certificates/mixed-eight-trits`),
section optima, row-deletion and ternary-section bounds, nine-trit profiles,
distance-9 balanced-array reduction, and distance-10 Plotkin-equality reduction.
-/

@[expose] public section

namespace TruthMines.Results.MixedHammingCodes

open Finset

namespace BinarySections

abbrev Word (b t : ℕ) := (Fin b → Fin 2) × (Fin t → Fin 3)

variable {b t d m n q s r u : ℕ}

def hamming (x y : Fin n → Fin q) : ℕ :=
  ∑ j, if x j = y j then 0 else 1

def distance (x y : Word b t) : ℕ := hamming x.1 y.1 + hamming x.2 y.2

def Separated (d : ℕ) (w : Fin m → Word b t) : Prop :=
  ∀ i j, i ≠ j → d ≤ distance (w i) (w j)

def HasCode (b t d m : ℕ) : Prop := ∃ w : Fin m → Word b t, Separated d w

def Optimal (b t d m : ℕ) : Prop :=
  HasCode b t d m ∧ ∀ k, HasCode b t d k → k ≤ m

/-- Maximum ordered sum of distances in a single column, for q = 2 or 3. -/
def cap (q m : ℕ) : ℕ := ((q - 1) * (m * m)) / q

/-- The extra inequality is an upper bound on the ternary part of the
distance sum, with both sides counting ordered pairs. -/
def NoExtension (b t d s r : ℕ) : Prop :=
  ¬ ∃ (x : Fin s → Word b t) (y : Fin r → Word b t),
    Separated d x ∧ Separated d y ∧
    (∀ i j, d ≤ 1 + distance (x i) (y j)) ∧
    (∑ i, ∑ j, distance (x i) (x j)) ≤
      (∑ i, ∑ j, hamming (x i).1 (x j).1) + t * cap 3 s

def size (w : Fin m → Word (b+1) t) (k : Fin (b+1)) (a : Fin 2) : ℕ :=
  (univ.filter fun i => (w i).1 k = a).card

/-- No n rows constant in one bit admit r more words in the full space. -/
def NoCompletion (B t d n r : ℕ) : Prop :=
  ¬ ∃ (x : Fin n → Word B t) (y : Fin r → Word B t) (k : Fin B) (a : Fin 2),
    (∀ i, (x i).1 k = a) ∧ Separated d x ∧ Separated d y ∧
      ∀ i j, d ≤ distance (x i) (y j)

def Across (d : ℕ) (x : Fin n → Word b t) (y : Fin u → Word b t) : Prop :=
  ∀ i j, d ≤ 1 + distance (x i) (y j)

def NoTriple (b t d n u v : ℕ) : Prop :=
  ¬ ∃ (x : Fin n → Word b t) (y : Fin u → Word b t) (z : Fin v → Word b t),
    Separated d x ∧ Separated d y ∧ Separated d z ∧
    Across d x y ∧ Across d x z ∧ Across d y z

/-- Exclude a large first section, allowing either of the other sections to be empty. -/
def NoLargeTriple (b t d m k : ℕ) : Prop :=
  ∀ n u v, n + u + v = m → k ≤ n → v ≤ u → NoTriple b t d n u v

/-- Each 19-word code is maximal and has maximum opposite section eight. -/
def Trits9Profile : Prop :=
  ∀ x : Fin 19 → Word 2 9, Separated 7 x →
    (∀ a, ¬ ∀ i, 7 ≤ distance (x i) a) ∧
    (∃ y : Fin 8 → Word 2 9, Separated 7 y ∧ Across 7 x y) ∧
    ¬ ∃ y : Fin 9 → Word 2 9, Separated 7 y ∧ Across 7 x y

namespace EightTritGrid

abbrev Rows (n : ℕ) := Fin n → Word 2 8

variable {p q : ℕ}

/-- Two sections whose deleted bit pairs differ in `cost` places. -/
def Apart (cost : ℕ) (x : Rows p) (y : Rows q) : Prop :=
  ∀ i j, 7 ≤ cost + distance (x i) (y j)

/-- Each symbol in each surviving bit occurs at most seven times in the union. -/
def Balanced (x : Rows p) (y : Rows q) : Prop :=
  ∀ k a, size x k a + size y k a ≤ 7

/-- Order the four sections as 00, 01, 10, 11. The optional balance test
only applies in the case of two incident sides of size fourteen. -/
def NoGrid (p q r s : ℕ) (balanced : Bool) : Prop :=
  ¬ ∃ (A : Rows p) (B : Rows q) (C : Rows r) (D : Rows s),
    Separated 7 A ∧ Separated 7 B ∧ Separated 7 C ∧ Separated 7 D ∧
    Apart 1 A B ∧ Apart 1 A C ∧ Apart 1 B D ∧ Apart 1 C D ∧
    Apart 2 A D ∧ Apart 2 B C ∧
    (balanced = true → Balanced A B ∧ Balanced A C)

structure GridTests : Prop where
  nine : NoExtension 2 8 7 9 7
  fifteen : NoExtension 3 8 7 15 10
  nineCorner : NoGrid 9 5 4 8 false
  eightCorner : NoGrid 8 6 5 7 false
  sevenCorner : NoGrid 7 7 7 6 true

end EightTritGrid

end BinarySections

namespace Distance9

abbrev Word := (Fin 4 → Fin 2) × (Fin 10 → Fin 3)
abbrev Row := Fin 20

def distance (u v : Word) : ℕ :=
  (∑ k, if u.1 k = v.1 k then 0 else 1) + ∑ k, if u.2 k = v.2 k then 0 else 1

def fibre {q : ℕ} (s : Finset Row) (c : Row → Fin q) (a : Fin q) :=
  s.filter fun i => c i = a

def half (w : Row → Word) (k : Fin 4) (a : Fin 2) :=
  fibre univ (fun i => (w i).1 k) a

/-- Conditions inside a set of rows having a fixed bit at position k. -/
def Balanced (w : Row → Word) (k : Fin 4) (s : Finset Row) : Prop :=
  s.card = 10 ∧
  (∀ l, l ≠ k → ∀ b, (fibre s (fun i => (w i).1 l) b).card = 5) ∧
  (∀ l b, (fibre s (fun i => (w i).2 l) b).card ∈ ({3, 4} : Finset ℕ)) ∧
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → distance (w i) (w j) = 9)

/-- The finite statement checked by the column inequalities. -/
def NoBalancedArray : Prop :=
  ¬ ∃ w : Row → Word, ∀ k a, Balanced w k (half w k a)

end Distance9

abbrev TernaryWord := Fin 13 → Fin 3
abbrev Word := Fin 2 × TernaryWord

def ternaryDistance (u v : TernaryWord) : ℕ :=
  ∑ k, if u k = v k then 0 else 1

def distance (u v : Word) : ℕ :=
  (if u.1 = v.1 then 0 else 1) + ternaryDistance u.2 v.2

/-- A positive minimum distance forces the indexing map to be injective. -/
def HasCode (m : ℕ) : Prop :=
  ∃ w : Fin m → Word, ∀ i j, i ≠ j → 10 ≤ distance (w i) (w j)

/-- The finite statement checked by the orbit and clique certificate. -/
def NoExtension : Prop :=
  ¬ ∃ (x : Fin 6 → TernaryWord) (y : Fin 5 → TernaryWord),
    (∀ i j, i ≠ j → ternaryDistance (x i) (x j) = 10) ∧
    (∀ i j, i ≠ j → ternaryDistance (y i) (y j) = 10) ∧
    (∀ i j, ternaryDistance (x i) (y j) = 9)

/-! ## Claims -/

open BinarySections

/-- The bounds apply to arbitrary codes, without linearity or symmetry assumptions. -/
def Claim.eightTritGrid_bounds : Prop :=
  EightTritGrid.GridTests →
    (∀ m, BinarySections.HasCode 4 8 7 m → m ≤ 26) ∧
    (∀ m, BinarySections.HasCode 5 8 7 m → m ≤ 52) ∧
    (∀ m, BinarySections.HasCode 6 8 7 m → m ≤ 104)

def Claim.bits3Trits8_optimal : Prop :=
  BinarySections.NoExtension 2 8 7 9 7 → Optimal 3 8 7 16

def Claim.bits5Trits8_optimal : Prop :=
  BinarySections.NoExtension 4 8 8 11 6 →
  BinarySections.NoExtension 4 8 8 10 7 → Optimal 5 8 8 18

def Claim.bits6Trits7_optimal : Prop :=
  BinarySections.NoExtension 5 7 8 9 0 →
  BinarySections.NoExtension 5 7 8 8 7 → Optimal 6 7 8 14

def Claim.bits4Trits10_optimal : Prop :=
  BinarySections.NoExtension 3 10 9 10 8 → Optimal 4 10 9 18

def Claim.bits5Trits9_optimal : Prop :=
  BinarySections.NoExtension 4 9 9 8 7 → Optimal 5 9 9 14

def Claim.distance7_bounds : Prop :=
  BinarySections.NoExtension 2 8 7 9 7 →
    (∀ m, BinarySections.HasCode 4 8 7 m → m ≤ 32) ∧
    (∀ m, BinarySections.HasCode 5 8 7 m → m ≤ 64) ∧
    (∀ m, BinarySections.HasCode 6 8 7 m → m ≤ 128)

def Claim.distance8_trits8_bound : Prop :=
  BinarySections.NoExtension 4 8 8 11 6 →
  BinarySections.NoExtension 4 8 8 10 7 →
    ∀ m, BinarySections.HasCode 6 8 8 m → m ≤ 36

def Claim.distance8_trits7_bound : Prop :=
  BinarySections.NoExtension 5 7 8 9 0 →
  BinarySections.NoExtension 5 7 8 8 7 →
    ∀ m, BinarySections.HasCode 7 7 8 m → m ≤ 28

def Claim.bits6Trits6_optimal : Prop :=
  NoCompletion 6 6 7 10 8 → Optimal 6 6 7 18

def Claim.bits7Trits6_upper : Prop :=
  NoCompletion 6 6 7 10 8 → ∀ m, BinarySections.HasCode 7 6 7 m → m ≤ 36

def Claim.bits8Trits6_optimal : Prop :=
  NoCompletion 8 6 8 11 10 → Optimal 8 6 8 20

def Claim.bits8Trits6_distance7_upper : Prop :=
  NoCompletion 6 6 7 10 8 → ∀ m, BinarySections.HasCode 8 6 7 m → m ≤ 72

def Claim.bits10Trits3_optimal : Prop :=
  NoCompletion 10 3 7 9 8 → Optimal 10 3 7 16

def Claim.bits12Trits2_optimal : Prop :=
  NoCompletion 12 2 7 11 10 → Optimal 12 2 7 20

def Claim.bits13Trit1_optimal : Prop :=
  NoCompletion 13 1 7 9 8 → Optimal 13 1 7 16

def Claim.bits9Trits4_upper : Prop :=
  NoCompletion 9 4 7 11 8 → ∀ m, BinarySections.HasCode 9 4 7 m → m ≤ 20

def Claim.bits10Trits4_upper : Prop :=
  NoCompletion 9 4 7 11 8 → ∀ m, BinarySections.HasCode 10 4 7 m → m ≤ 40

def Claim.bits9Trits4_optimal : Prop :=
  NoLargeTriple 9 3 7 19 8 →
  NoTriple 9 3 7 7 6 6 → NoTriple 9 3 7 7 7 5 →
    Optimal 9 4 7 18

def Claim.bits10Trits4_shortening : Prop :=
  NoLargeTriple 9 3 7 19 8 →
  NoTriple 9 3 7 7 6 6 → NoTriple 9 3 7 7 7 5 →
    ∀ k, BinarySections.HasCode 10 4 7 k → k ≤ 36

def Claim.bits2Trits9_optimal : Prop :=
  Trits9Profile → Optimal 2 9 7 19

def Claim.bits3Trits9_upper : Prop :=
  Trits9Profile → ∀ m, BinarySections.HasCode 3 9 7 m → m ≤ 36

def Claim.bits2Trits10_upper : Prop :=
  Trits9Profile → ∀ m, BinarySections.HasCode 2 10 7 m → m ≤ 54

def Claim.trits9_shortening : Prop :=
  Trits9Profile →
    (∀ m, BinarySections.HasCode 4 9 7 m → m ≤ 72) ∧
    (∀ m, BinarySections.HasCode 5 9 7 m → m ≤ 144) ∧
    (∀ m, BinarySections.HasCode 3 10 7 m → m ≤ 108) ∧
    (∀ m, BinarySections.HasCode 4 10 7 m → m ≤ 216)

/-- The remaining finite obstruction is certified by the integer column inequalities. -/
def Claim.distance9_upper_of_noBalancedArray : Prop :=
  Distance9.NoBalancedArray → ∀ {m : ℕ}
    (w : Fin m → Distance9.Word),
    (∀ i j, i ≠ j → 9 ≤ Distance9.distance (w i) (w j)) →
    m ≤ 19

/-- The upper bound uses the independently checked finite obstruction. -/
def Claim.distance10_optimal_size_of_noExtension : Prop :=
  NoExtension → HasCode 10 ∧ ∀ m, HasCode m → m ≤ 10

end TruthMines.Results.MixedHammingCodes
