module

public import TruthMines.Core.Verification.KernelFixedPoint

/-!
# Pure-Kernel Signed Integer WHNF Accumulator Combinator

Zero-Mathlib Lean 4 helper (`Bool` / `Nat` kernel primitives only, building on
`TruthMines.Core.Verification.KernelFixedPoint` without re-exporting its namespace) shared across
pure-kernel `decide +kernel` certificate verifiers (`UlrichBundleRankBounds`,
`UnitDistanceDensity2D`):

* `withStrictSInt`: continuation-passing WHNF evaluation of both `neg : Bool` and `mag : Nat` on
  `SInt` accumulators in tail-recursive pure-kernel loops.

Its soundness bridge `withStrictSInt_eq` (together with `powNat_eq` for `KernelFixedPoint.powNat`)
lives in `TruthMines.Core.Verification.SignedKernelSoundness`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.SignedKernel

open TruthMines.Core.Verification.KernelFixedPoint

/-- Evaluates both `neg : Bool` and `mag : Nat` of `a : SInt` to WHNF before invoking `k`. -/
@[inline] def withStrictSInt {α : Type} (a : SInt) (k : SInt → α) : α :=
  match a.neg with
  | false =>
      match a.mag with
      | 0 => k ⟨false, 0⟩
      | m + 1 => k ⟨false, m + 1⟩
  | true =>
      match a.mag with
      | 0 => k ⟨true, 0⟩
      | m + 1 => k ⟨true, m + 1⟩

end TruthMines.Core.Verification.SignedKernel
