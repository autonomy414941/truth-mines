module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Monotone.Basic
public import TruthMines.Results.CholletBipartiteCorrelations.Statement.Fischer

/-!
# Statements for the Order-272 Real q-Permanent Counterexample Certificate

Defines the real `q`-permanent `realQPermanent`, row-recurrence polynomial scanner `scan`,
integer Gram matrix `entries`, and inflation factor `inflation`, together with
`Claim.certificate`, `Claim.pad_zero`, and `Claim.lift_counterexample`.
-/

@[expose] public noncomputable section

open MvPolynomial
open TruthMines.Results.CholletBipartiteCorrelations

namespace TruthMines.Results.BapatQPermanent

def inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then 1 else 0

def realQPermanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), q ^ inversions σ * ∏ i, A (σ i) i

def paired {κ : Type*} {n : ℕ} (v : Fin n → κ → ℂ) (i : Fin n) : κ ⊕ κ → ℂ :=
  Sum.elim (v i) (fun k => star (v i k))

def realGram {κ : Type*} [Fintype κ] {n : ℕ} (v : Fin n → κ → ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 2 * (gram (v i) (v j)).re

abbrev Letters := (Bool × Bool) × Bool

def line (v : Bool → ℂ) (r : Bool × Bool) : MvPolynomial Letters ℂ :=
  C (v false) * X (r, false) + C (v true) * X (r, true)

structure Marks where
  full : MvPolynomial (Bool ⊕ Bool) ℂ
  binary : MvPolynomial Letters ℂ
  first : MvPolynomial Letters ℂ
  second : MvPolynomial Letters ℂ
  both : MvPolynomial Letters ℂ

def base : Marks := ⟨1, 1, 0, 0, 0⟩

def pushRow {n : ℕ} (v : Fin n → Bool → ℂ) (i : Fin n) (m : Marks) : Marks :=
  let L := line (v i) (false, false)
  let x := C (v i false)
  let y := C (v i true)
  ⟨m.full * linForm (paired v i), m.binary * L, m.first * L + x * m.binary,
   m.second * L + y * m.binary, m.both * L + y * m.first - x * m.second⟩

/-- A right fold of the descending list processes rows from smallest to largest. -/
def scan {n : ℕ} (v : Fin n → Bool → ℂ) : Marks :=
  (Finset.univ.sort (· ≥ ·)).foldr (pushRow v) base

def complexRows {n : ℕ} (z : Fin n → Bool → ℤ × ℤ) (i : Fin n) (k : Bool) : ℂ :=
  ⟨8 * (z i k).1, 8 * (z i k).2⟩

def entries {n : ℕ} (z : Fin n → Bool → ℤ × ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => 128 * (∑ k, ((z i k).1 * (z j k).1 + (z i k).2 * (z j k).2)) +
    if i = j then 1 else 0

def inflation {n : ℕ} (v : Fin n → Bool → ℂ) : ℝ :=
  ∏ i, (1 + 1 / realGram v i i)

/-! ## Claims -/

/-- A finite norm certificate for the specified order-272 matrix and interval. -/
def Claim.certificate : Prop :=
  ∀ (z : Fin 272 → Bool → ℤ × ℤ),
    (∀ i, 0 < realGram (complexRows z) i i) →
    0 < fischerNormSq ((scan (complexRows z)).full) →
    1001 * 36856 * fischerNormSq ((scan (complexRows z)).full) *
      inflation (complexRows z) ≤ 2000 * fischerNormSq ((scan (complexRows z)).both) →
    let A : Matrix (Fin 272) (Fin 272) ℝ := (entries z).map Int.cast
    A.PosDef ∧ (∃ i j, i ≠ j ∧ A i j ≠ 0) ∧
      StrictAntiOn (realQPermanent A) (Set.Icc (24999999 / 25000000) 1) ∧
      10000001 / 10000000 * realQPermanent A 1 < realQPermanent A (24999999 / 25000000)

/-- A leading identity entry preserves the full inversion-weighted polynomial. -/
def Claim.pad_zero : Prop :=
  ∀ {n : ℕ} (z : Fin n → Bool → ℤ × ℤ),
    realQPermanent ((entries (n := n + 1) (Fin.cons 0 z)).map Int.cast) =
      realQPermanent ((entries z).map Int.cast)

/-- The very same polynomial occurs at each larger order. -/
def Claim.lift_counterexample : Prop :=
  ∀ {n : ℕ} {q : ℝ} (z : Fin n → Bool → ℤ × ℤ),
    realQPermanent ((entries z).map Int.cast) 1 <
      realQPermanent ((entries z).map Int.cast) q →
    ∀ {N : ℕ}, n ≤ N →
      ∃ H : Matrix (Fin N) (Fin N) ℤ, (H.map Int.cast : Matrix _ _ ℝ).PosDef ∧
        (∃ i j, i ≠ j ∧ H i j ≠ 0) ∧
        realQPermanent (H.map Int.cast) = realQPermanent ((entries z).map Int.cast)

end TruthMines.Results.BapatQPermanent
