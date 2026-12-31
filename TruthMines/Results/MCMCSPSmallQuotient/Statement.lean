module

public import TruthMines.Results.MultiplicativeComplexity.Statement
public import TruthMines.Results.PvsNPCircuitReductions.Statement
public import TruthMines.Core.Complexity.CookLevin.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-!
# Re-expansion-free subtable reductions for multiplicative-complexity MCSP

The inner complexity counts only AND gates in the adopted XOR–AND model;
the outer recognition complexity counts unrestricted fan-in-two Boolean
gates in the adopted full binary basis. The extractor takes only the
Hamming-ball restriction of the input truth table, and its outputs are
the validity bit and the RREF-pivot quotient table. There is no expansion
of that quotient back to the original arity in the recognition circuit.

The single headline is the uniform finite circuit-size sandwich and its
magnification/quotient-ceiling consequences, not a new degree or quadratic
rank characterization and not an unconditional NP separation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Filter

namespace TruthMines.Results.MCMCSPSmallQuotient

open TruthMines.Results.MultiplicativeComplexity (F MCLe)
open TruthMines.Results.PvsNPCircuitReductions (FullBinaryCircuit)
open TruthMines.Core.Complexity.CookLevin (InNP)

abbrev Address (n : ℕ) := Fin n → F
abbrev Table (n : ℕ) := Address n → F

/-- The accepted functions of the exact AND-budget problem. -/
def mcMember {n : ℕ} (s : ℕ) (y : Table n) : Prop :=
  MCLe (fun x (_ : Unit) => y x) s

/-- Address of a squarefree monomial's support. -/
def supportAddress {n : ℕ} (A : Finset (Fin n)) : Address n :=
  fun i => if i ∈ A then 1 else 0

/-- Squarefree Boolean monomial. -/
def monomial {n : ℕ} (A : Finset (Fin n)) (x : Address n) : F :=
  ∏ i ∈ A, x i

/-- The actual ANF coefficient, by subset Möbius inversion over the two-element field. -/
def anfCoefficient {n : ℕ} (y : Table n) (A : Finset (Fin n)) : F :=
  ∑ B ∈ A.powerset, y (supportAddress B)

/-- Reed–Muller membership: actual squarefree ANF coefficients above degree d vanish. -/
def reedMuller {n : ℕ} (d : ℕ) (y : Table n) : Prop :=
  ∀ A : Finset (Fin n), d < A.card → anfCoefficient y A = 0

/-- Hamming weight. -/
def weight {n : ℕ} (x : Address n) : ℕ :=
  (Finset.univ.filter fun i => x i = 1).card

abbrev HammingBall (n d : ℕ) := {x : Address n // weight x ≤ d}
abbrev Subtable (n d : ℕ) := HammingBall n d → F

/-- The subtable cardinality, specified by its usual binomial sum. -/
def ballCard (n d : ℕ) : ℕ := ∑ j ∈ Finset.range (d + 1), n.choose j

/-- The Hamming-ball restriction of the actual truth table. -/
def restrictBall {n : ℕ} (d : ℕ) (y : Table n) : Subtable n d :=
  fun x => y x.1

/-- Extension by zero is only used for writing the truncated interpolation formula. -/
def zeroExtend {n d : ℕ} (t : Subtable n d) : Table n :=
  fun x => if h : weight x ≤ d then t ⟨x, h⟩ else 0

/-- Interpolate the degree-d polynomial determined solely by the restricted subtable. -/
def interpolate {n d : ℕ} (t : Subtable n d) : Table n :=
  fun x => ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ d),
    anfCoefficient (zeroExtend t) A * monomial A x

/-- The true zero-derivative period condition. -/
def isPeriod {n : ℕ} (p : Table n) (h : Address n) : Prop :=
  ∀ x, p (x + h) = p x

/-- The actual left-to-right RREF parity-check matrix of the period subspace:
increasing pivots, pivot identity columns, leading zeroes, and kernel exactly the periods.
The pivot identity ensures full row rank; thus r is the period codimension. -/
def canonicalPeriodCheck {n r : ℕ} (p : Table n)
    (B : Matrix (Fin r) (Fin n) F) (pivot : Fin r → Fin n) : Prop :=
  StrictMono pivot ∧
  (∀ i j, B i (pivot j) = if i = j then 1 else 0) ∧
  (∀ i j, j < pivot i → B i j = 0) ∧
  (∀ h : Address n, (∀ i, ∑ j, B i j * h j = 0) ↔ isPeriod p h)

/-- The zero-inversion pivot section, padded to the 2s+1 quotient coordinates. -/
def paddedQuotient {n r s : ℕ} (p : Table n) (pivot : Fin r → Fin n)
    (hr : r ≤ 2 * s + 1) : Table (2 * s + 1) :=
  fun u => p (fun j => ∑ i : Fin r,
    if pivot i = j then u (Fin.castLE hr i) else 0)

/-- Pull a quotient property back through the actual subtable interpolation and RREF section. -/
def pulledProperty (n s : ℕ) (P : Set (Table (2 * s + 1))) : Set (Table n) :=
  {y | reedMuller (s + 1) y ∧
    ∃ (r : ℕ) (B : Matrix (Fin r) (Fin n) F) (pivot : Fin r → Fin n),
      canonicalPeriodCheck (interpolate (restrictBall (s + 1) y)) B pivot ∧
      ∃ hr : r ≤ 2 * s + 1,
        paddedQuotient (s := s) (interpolate (restrictBall (s + 1) y)) pivot hr ∈ P}

/-- The standard little-endian binary place-value indexing of the truth bits.
It is explicit, not an arbitrary noncomputable permutation: this matters for the uniform
quotient language used in the NP statement. -/
def truthAddressEquiv (n : ℕ) : Address n ≃ Fin (2 ^ n) :=
  (Equiv.piCongrRight fun _ : Fin n => (ZMod.finEquiv 2).symm.toEquiv).trans
    (finFunctionFinEquiv (m := 2) (n := n))

def tableToBits {n : ℕ} (y : Table n) : Fin (2 ^ n) → F :=
  fun i => y ((truthAddressEquiv n).symm i)

def bitsToTable {n : ℕ} (x : Fin (2 ^ n) → F) : Table n :=
  fun a => x (truthAddressEquiv n a)

/-- Outer full-binary circuit membership recognition. -/
def recognizes {n : ℕ} (C : FullBinaryCircuit (2 ^ n)) (P : Set (Table n)) : Prop :=
  ∀ y, C.eval (tableToBits y) = 1 ↔ y ∈ P

/-- Minimum number of actual full-binary gates required to recognize the property. -/
def recognitionSize {n : ℕ} (P : Set (Table n)) : ℕ :=
  sInf {m : ℕ | ∃ C : FullBinaryCircuit (2 ^ n), C.numGates = m ∧ recognizes C P}

def D (n s : ℕ) : ℕ := recognitionSize {y : Table n | mcMember s y}

/-- The extractor uses only the Hamming-ball bits, indexed independently of the full table. -/
def subtableBits {n d : ℕ} (t : Subtable n d) :
    Fin (Fintype.card (HammingBall n d)) → F :=
  fun i => t ((Fintype.equivFin (HammingBall n d)).symm i)

/-- One validity circuit and one scalar circuit per quotient output bit.
Paying for all these circuits separately is an upper bound on a shared-output implementation. -/
structure SubtableExtractor (n s : ℕ) where
  valid : FullBinaryCircuit (Fintype.card (HammingBall n (s + 1)))
  quotient : Address (2 * s + 1) → FullBinaryCircuit (Fintype.card (HammingBall n (s + 1)))

def SubtableExtractor.cost {n s : ℕ} (E : SubtableExtractor n s) : ℕ :=
  E.valid.numGates + ∑ u, (E.quotient u).numGates

/-- Correctness on every subtable, including invalid (too large codimension) subtables.
The quotient outputs are required exactly when the validity bit is one. -/
def SubtableExtractor.Correct {n s : ℕ} (E : SubtableExtractor n s) : Prop :=
  ∀ t : Subtable n (s + 1),
    ∃ (r : ℕ) (B : Matrix (Fin r) (Fin n) F) (pivot : Fin r → Fin n),
      canonicalPeriodCheck (interpolate t) B pivot ∧
      (E.valid.eval (subtableBits t) = 1 ↔ r ≤ 2 * s + 1) ∧
      ∀ (hr : r ≤ 2 * s + 1) (u : Address (2 * s + 1)),
        (E.quotient u).eval (subtableBits t) = paddedQuotient (s := s) (interpolate t) pivot hr u

/-- A polynomial bound uniform in the arity and the AND budget. -/
def extractionBudget (a k n s : ℕ) : ℕ :=
  a * (ballCard n (s + 1) + 2 ^ s + 1) ^ k

/-- The decision-size finite sandwich, through an actual subtable extractor. -/
def finiteSubtableSandwich : Prop :=
  ∃ a k : ℕ, 0 < a ∧
    ∀ n s : ℕ, 3 ≤ n → s + 2 ≤ n →
      (∀ y : Table n, mcMember s y ↔
        y ∈ pulledProperty n s {q : Table (2 * s + 1) | mcMember s q}) ∧
      (∃ E : SubtableExtractor n s, E.Correct ∧ E.cost + 1 ≤ extractionBudget a k n s) ∧
      (∀ P : Set (Table (2 * s + 1)), recognitionSize (pulledProperty n s P) ≤
        recognitionSize P + ((s + 3) * 2 ^ n - (2 * s + 2 * n + 4)) +
          extractionBudget a k n s) ∧
      D n s ≤ D (2 * s + 1) s + ((s + 3) * 2 ^ n - (2 * s + 2 * n + 4)) +
        extractionBudget a k n s ∧
      2 ^ n - 1 ≤ D n s ∧
      (2 * s + 1 ≤ n → D (2 * s + 1) s ≤ D n s)

/-- Actual uniform quotient language on binary strings, with malformed lengths rejected. -/
def quotientLanguage : Language Bool :=
  {xs | ∃ (s : ℕ) (h : xs.length = 2 ^ (2 * s + 1)),
      mcMember s (bitsToTable (n := 2 * s + 1) (fun i : Fin (2 ^ (2 * s + 1)) =>
        if xs.get ⟨i.val, by rw [h]; exact i.isLt⟩ then 1 else 0))}

/-- Standard nonuniform polynomial-size Boolean circuits for a binary language. -/
def InPPoly (L : Language Bool) : Prop :=
  ∃ a k : ℕ, ∀ n : ℕ, ∃ C : FullBinaryCircuit n,
    C.numGates ≤ a * (n + 1) ^ k ∧
    ∀ x : Fin n → F, C.eval x = 1 ↔
      List.ofFn (fun i => decide (x i = 1)) ∈ L

def NPSubsetPPoly : Prop := ∀ L : Language Bool, InNP L → InPPoly L

def growingBudget (c : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ c⌋₊

/-- The upper envelope with leading constant one, in the natural truth-table scale. -/
def leadingOneUpper (c : ℝ) (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (f n : ℝ) ≤ (1 + ε) * (2 : ℝ) ^ n * (n : ℝ) ^ c

/-- One coherent anti-magnification theorem: a finite exact circuit reduction, its
nonuniform hardness-magnification threshold, and the corresponding unconditional
ceiling for efficiently recognizable small-quotient properties. -/
def Claim.subtable_antimagnification : Prop :=
  finiteSubtableSandwich ∧ InNP quotientLanguage ∧
  (∀ c : ℝ, 0 < c → c < 1 →
    NPSubsetPPoly → leadingOneUpper c (fun n => D n (growingBudget c n))) ∧
  (∀ c ε : ℝ, (1 / 2 : ℝ) < c → c < 1 → 0 < ε →
    (∃ᶠ n : ℕ in atTop,
      (1 + ε) * (2 : ℝ) ^ n * (n : ℝ) ^ c ≤ (D n (growingBudget c n) : ℝ)) →
    (∀ δ : ℝ, 0 < δ → δ < ε → ∃ᶠ s : ℕ in atTop,
      δ * (s : ℝ) * (2 : ℝ) ^ (⌈(s : ℝ) ^ (1 / c)⌉₊ : ℕ) ≤ (D (2 * s + 1) s : ℝ)) ∧
    ¬ NPSubsetPPoly) ∧
  (∀ (c : ℝ) (P : (s : ℕ) → Set (Table (2 * s + 1))), 0 < c → c < 1 →
    (∀ s q, mcMember s q → q ∈ P s) →
    Tendsto (fun n : ℕ => (recognitionSize (P (growingBudget c n)) : ℝ) /
      (2 : ℝ) ^ n) atTop (nhds 0) →
    leadingOneUpper c (fun n => recognitionSize (pulledProperty n (growingBudget c n)
      (P (growingBudget c n)))))

end TruthMines.Results.MCMCSPSmallQuotient
