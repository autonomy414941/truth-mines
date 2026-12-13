# Arithmetic Tensor Geometry Core (`TensorRate`)

Shared pure-Mathlib infrastructure ported from the Apache-2.0 `openai/math` December 12, 2026
release (`OAI.NumberTheory.Transcendence.TensorRate.{Semiring, Wiring, Comparison}` and its
22-file closure, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`) and adapted to Truth Mines'
Lean `v4.35.0` / Mathlib toolchain.

## Scope

- `Arith/Place/`, `Arith/Adelic/`: number field places, normalizations, and adelic height weights.
- `Tensor/Layout/`, `Tensor/Price/`, `Tensor/Flat/`, `Tensor/SensorTwo/`, `Tensor/WireGeometry/`:
  tensor layouts, wire geometries, and price/width inequalities.
- `Schanuel/TensorPrice/`: Schanuel-oriented tensor price primitives.
- `TensorRate/{Basic, Layout, Placement, Semiring, Wiring, Comparison}`:
  core rate semiring, placement, wiring, and spectral comparison classes (`Spectral`, `PointApprox`).

## Attribution and License

- Upstream source: `https://github.com/openai/math` (Apache License 2.0).
- Toolchain adaptation: updated `Arith/Place/Defs.lean` (`e_pos`, `f_pos`) for Mathlib `v4.35.0`
  (`Ideal.ramificationIdx_pos` / `Ideal.inertiaDeg_pos` instance resolution).
