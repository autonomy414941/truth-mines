# TruthMines.Results.KroneckerSDP

`TruthMines.Results.KroneckerSDP` is a pure-kernel Lean 4 library for checking integer Gram, Cholesky,
and copositive matrix certificates with `decide +kernel`.

## Modules

- `TruthMines/Results/KroneckerSDP/Statement/Core.lean` has zero `import` statements. Verification shards that
  import only `Core` load Lean 4 core without Mathlib and evaluate Kronecker dot products using
  GMP `Nat.mul`, `Nat.div`, and `Nat.mod`.
- `TruthMines/Results/KroneckerSDP/Sound.lean` imports `Core` and narrow Mathlib algebra and order
  modules. It proves the Kronecker substitution theorem, Horner unpacker exactness, quadratic-form
  nonnegativity, and polymorphic range-checker soundness.

## Core definitions in `TruthMines.Results.KroneckerSDP.Core`

- `PackingSpec` holds `dim`, `bias`, `cBase`, `rBase`, and `shiftDiv`.
- `PackedVec` holds `polyAsc`, `polyDesc`, and `sumBiased` for one biased length-`dim` vector.
- `unpackEntry spec compact len k` and `unpackBiased spec compact len k` decode the `k`-th signed
  or biased coordinate from a compact radix-`cBase` row with `len` stored entries. Pass
  `len = i + 1` for lower-triangular factors or `len = spec.dim` for rectangular factors.
- `unpackExtract`, `unpackPad`, `unpackBuildP`, and `unpackRow` unpack a compact row with
  `len ≤ spec.dim` stored entries into `PackedVec` by pure-`Nat` Horner recursion.
- `kdotBiased spec u v` computes `((u.polyAsc * v.polyDesc) / spec.shiftDiv) % spec.rBase`.
- `kdotSignedParts spec u v` returns `(pos, neg) : Nat × Nat` such that
  `(pos : Int) - (neg : Int)` equals the signed inner product (assuming `ValidSpec spec` and
  `len ≤ spec.dim` for both unpacked rows).
- `kdotSigned spec u v` returns the signed integer inner product `Int.ofNat pos - Int.ofNat neg`.
- `checkRowVs pred row rows` checks `pred row other = true` for every `other` in `rows`.
- `checkUpperRange idxOf pred lo hi rows` checks `pred r s = true` for upper-triangular pairs
  with `lo ≤ idxOf r < hi`, stopping early once `hi ≤ idxOf r` (requires `rows` ordered with
  consecutive indices `idxOf rows[m] = m`, as enforced by `checkUpperRange_sound`).
- `checkListRange pred lo hi items` checks `pred items[i] = true` for every index `i` with
  `lo ≤ i < hi`.

## Soundness theorems in `TruthMines.Results.KroneckerSDP.Sound`

- `ValidSpec spec` bundles `1 ≤ spec.dim`, `spec.bias < spec.cBase`,
  `spec.dim * spec.cBase * spec.cBase < spec.rBase`, and
  `spec.shiftDiv = spec.rBase ^ (spec.dim - 1)`.
- `kronecker_dot_eq` proves that Kronecker packing recovers `∑ k, lhs k * rhs k` at slot
  `dim - 1`.
- `unpackRow_spec`, `signed_dot_from_biased`, `kdotBiased_eq`, `kdotSignedParts_eq`, and
  `kdotSigned_eq` connect `unpackRow` and the Kronecker dot-product functions to `unpackEntry`
  and `unpackBiased`.
- `weighted_gram_quadForm_eq`, `gram_quadForm_eq`, `weighted_gram_quadForm_nonneg`,
  `gram_quadForm_nonneg`, `block_gram_quadForm_nonneg`, and `copositive_of_gram_le` prove
  nonnegativity of integer Gram, weighted Gram, block Gram, and copositive quadratic forms over
  any linearly ordered commutative ring.
- `checkRowVs_sound`, `checkUpperRange_sound_offset`, `checkUpperRange_sound`, and
  `checkListRange_sound` lift `decide +kernel` boolean range checks into quantified theorems.

## Verification

Run these commands from the repository root on a build machine:

```bash
lake build TruthMines.Results.KroneckerSDP.Statement.Core TruthMines.Results.KroneckerSDP.Statement.Spec TruthMines.Results.KroneckerSDP.Statement TruthMines.Results.KroneckerSDP.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Results/KroneckerSDP/Statement/Core.lean TruthMines/Results/KroneckerSDP/Statement/Spec.lean \
  TruthMines/Results/KroneckerSDP/Statement.lean TruthMines/Results/KroneckerSDP/Sound.lean \
  TruthMines/Results/KroneckerSDP/Solution.lean
```
