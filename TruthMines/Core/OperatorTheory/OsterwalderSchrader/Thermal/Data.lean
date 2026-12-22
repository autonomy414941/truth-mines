module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Periodic transfer insertions

Use an eigenbasis to read trace-class powers of a positive transfer.
The period includes the thickness of each inserted slab. Subtracting the
thermal mean from an insertion of width `w` therefore subtracts a multiple
of the free propagator of length `w`.

Compare Bhattacharjee et al., *The Yang–Mills Mass Gap from One Bound at
One Scale*, version 1, §7.7, Lemma 14 and Proposition 4.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open scoped InnerProductSpace

/-- Spectral data of a positive transfer with finite, nonzero power traces.
The normalization of the top eigenvalue is arbitrary. -/
structure ThermalTransfer (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  Index : Type
  basis : HilbertBasis Index ℂ H
  op : H →L[ℂ] H
  positive : op.IsPositive
  value : Index → ℝ
  nonneg : ∀ i, 0 ≤ value i
  eigen : ∀ i, op (basis i) = (value i : ℂ) • basis i
  some_pos : ∃ i, 0 < value i
  summable : ∀ p : ℕ, 0 < p → Summable (fun i => value i ^ p)

namespace ThermalTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- Trace of a positive power, used only for `0 < p`. -/
def Z (p : ℕ) : ℝ := ∑' i, T.value i ^ p

theorem powers (p : ℕ) (hp : 0 < p) : HasSum (fun i => T.value i ^ p) (T.Z p) :=
  (T.summable p hp).hasSum

theorem pos (p : ℕ) (hp : 0 < p) : 0 < T.Z p := by
  obtain ⟨i, hi⟩ := T.some_pos
  exact (T.summable p hp).tsum_pos (fun j => pow_nonneg (T.nonneg j) _) i (pow_pos hi _)

/-- The unnormalized trace of an insertion followed by `n` free steps.
The series will only be used for strictly positive `n`. -/
def insertTrace (n : ℕ) (A : H →L[ℂ] H) : ℂ :=
  ∑' i, (T.value i ^ n : ℝ) * ⟪T.basis i, A (T.basis i)⟫_ℂ

/-- Thermal mean of a slab of width `w` on a period of `p` steps. -/
def mean (p w : ℕ) (A : H →L[ℂ] H) : ℂ :=
  T.insertTrace (p - w) A / (T.Z p : ℂ)

/-- Subtract the torus mean, keeping the same propagation length. -/
def center (p w : ℕ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  A - T.mean p w A • T.op ^ w

/-- Uncentered reflected pair at delay `n`. The complement of the slab
pair on the time circle has length `p - (2*w+n)`. -/
def pair (p w n : ℕ) (A : H →L[ℂ] H) : ℂ :=
  T.insertTrace (p - (2 * w + n)) (star A * T.op ^ n * A) / (T.Z p : ℂ)

/-- Connected reflected coefficient on the original period. -/
def covariance (p w n : ℕ) (A : H →L[ℂ] H) : ℂ :=
  T.pair p w n (T.center p w A)

/-- The repeated, doubly reflected insertion at zero additional delay. -/
def fourth (p w : ℕ) (A : H →L[ℂ] H) : ℝ :=
  let B := T.center p w A
  ‖T.pair p (2 * w) 0 (star B * B)‖

/-- Reciprocal order-two thermal purity minus one, on the same spatial volume. -/
def defect (p : ℕ) : ℝ := T.Z p ^ 2 / T.Z (2 * p) - 1

end ThermalTransfer
end TruthMines.Core.OperatorTheory.OsterwalderSchrader

