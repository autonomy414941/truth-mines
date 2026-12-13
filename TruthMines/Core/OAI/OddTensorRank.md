# Upstream code used for odd tensor rank

The Lean sources under `TruthMines/Core/OAI/` used by `TruthMines/OddTensorRank/` come from
[OpenAI, *Math*, commit 0a7d702b](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI).
Their license is [Apache 2.0](LICENSE), including for locally modified copies.
The new proofs under `TruthMines/OddTensorRank/` use the repository's MIT
license.

The starting point is the Lean 4.34.1 solution tree in `lean/OAI/`, which
contains the arithmetic tensor geometry used in the extended Riemann
hypothesis proof. The tensor argument uses the price, entropy, comparison and
CAT(0) results. It has no dependency on the extended Riemann hypothesis itself.
The imports omit the comparator challenges and the number-theoretic applications.

The following paths are relative to `OAI/NumberTheory/Transcendence/`.
Imports of OAI modules have been prefixed with `TruthMines.Core.` so the
existing library can build them. Lean namespaces are unchanged. Each modified
source has a change notice. The remaining changes are as follows.

* `Arith/Place/Defs.lean` drops two obsolete local instances in proofs of
  positivity of the ramification index and inertia degree.
* `Schanuel/ExteriorCost/Sphere.lean` imports the analytic uniqueness API
  explicitly.
* `TensorRate/Entropy.lean` comes from
  `OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/`. Its imports and
  namespace use the parallel `Transcendence.TensorRate` implementation so that
  only one copy of the price infrastructure is needed.

For a local audit using the repository's pinned Lean 4.35.0 and Mathlib, build
the modules first and check their declarations from the compiled environment.

```sh
lake build TruthMines
python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems \
  $(find TruthMines/Core/OAI TruthMines/OddTensorRank -name '*.lean' | sort)
```
