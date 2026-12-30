module

public import TruthMines.Core.Verification.SignedKernelEngine

/-!
# Structural `Nat` Exponent and WHNF Accumulator Soundness for `SignedKernelEngine`

Zero-Mathlib soundness bridges for `TruthMines.Core.Verification.KernelFixedPoint` and
`TruthMines.Core.Verification.SignedKernelEngine`, each consumed across multiple problem packages:

1. `powNat_eq`: `powNat base k = base ^ k` (`UnitDistanceDensity3D`, `UnitDistanceDensity4D`).
2. `withStrictSInt_eq`: `withStrictSInt a k = k a` (`UlrichBundleRankBounds`, `UnitDistanceDensity2D`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.SignedKernel

open TruthMines.Core.Verification.KernelFixedPoint

@[simp] theorem powNat_eq (base k : Nat) : powNat base k = base ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powNat, ih, Nat.pow_succ, Nat.mul_comm]

@[simp] theorem withStrictSInt_eq {α : Type} (a : SInt) (k : SInt → α) :
    withStrictSInt a k = k a := by
  rcases a with ⟨neg, mag⟩
  cases neg <;> cases mag <;> rfl

end TruthMines.Core.Verification.SignedKernel
