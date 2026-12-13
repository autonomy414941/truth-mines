-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.BaseExpr
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Interval64

@[expose] public section

/-!
# C-B3: the kernel checker for the reduced base condition (core-only)

The generic base gap of this library is evaluated in the outward-rounded interval arithmetic `Iv`
of this library (scale `S = 2^64`; soundness this library):

* `ivArith : Arith Iv` (`ofRat n d` encloses `n/d` by `[⌊nS/d⌋, ⌈nS/d⌉]`; the other operations are those of `Iv`);
* `pieceOK coef mem a b`: the enclosure of the gap over `r ∈ [a/S, b/S]` is positive (`Iv.posB`);
* `chkCell coef idx R0 R1 (b₀ :: b₁ :: … :: bₙ)`: `b₀/S ≤ R0/10⁴`, every piece `[bᵢ/S, bᵢ₊₁/S]` passes, and
  `R1/10⁴ ≤ bₙ/S`. Hence the gap is positive on `[R0/10⁴, R1/10⁴]` (this library).

The breakpoints are found by an untrusted adaptive bisection (the certificate generator, an exact mirror of these
definitions) and re-checked by the kernel (this library, `decide +kernel`).
-/


namespace TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit

open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Interval64

/-- Enclosure of `n / d` at scale `S`: `[⌊nS/d⌋, ⌈nS/d⌉]` (`bad` if `d = 0`). -/
def ivOfRat (n : Int) (d : Nat) : Iv :=
  cond (Nat.beq d 0) Iv.bad ⟨fdN (Int.mul n (Int.ofNat S)) d, cdN (Int.mul n (Int.ofNat S)) d, true⟩

/-- The interval arithmetic `Iv` as an `Arith`. -/
def ivArith : Arith Iv where
  ofRat := ivOfRat
  add := Iv.add
  neg := Iv.neg
  mul := Iv.mul
  inv := Iv.inv
  sqrt := Iv.sqrt
  sq := Iv.sq

/-- The piece `[a/S, b/S]` passes: the interval enclosure of the gap over it is positive. -/
def pieceOK (coef : List Int) (mem : Nat → Bool) (a b : Nat) : Bool :=
  Iv.posB (baseGap ivArith coef mem (Iv.cst (Int.ofNat a) (Int.ofNat b)))

/-- All pieces `[a, b₁], [b₁, b₂], …` pass and the last breakpoint covers `R1/10⁴`. -/
def chkPieces (coef : List Int) (mem : Nat → Bool) (R1 : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | a, [b] => pieceOK coef mem a b && Nat.ble (Nat.mul R1 S) (Nat.mul b 10000)
  | a, b :: c :: rest => pieceOK coef mem a b && chkPieces coef mem R1 b (c :: rest)

/-- The checker for one cell `[R0/10⁴, R1/10⁴]` and one representative `idx`, with breakpoints `b₀ :: bs`. -/
def chkCell (coef : List Int) (idx R0 R1 : Nat) : List Nat → Bool
  | [] => false
  | b0 :: rest => Nat.ble (Nat.mul b0 10000) (Nat.mul R0 S) && chkPieces coef (memOf idx) R1 b0 rest

end TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit

end
