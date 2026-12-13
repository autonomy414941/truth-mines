-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.BooleanAnalysis.LowCorrelation.Cert.BulkCheck

@[expose] public section

/-!
# The bulk certificate: the bisection tree and its kernel check

The shape of the branch-and-bound tree of `arXiv:2612.11578 Section 7` (`l` = leaf, `n` = split),
983 nodes (492 leaves: 404 accepted by `glow > 0`, 88 excluded by the low-influence cap), depth 16; generated
by replaying the program (not trusted: the checker recomputes every box and test).

`bulk_cert`: the checker `bulkCheck` accepts the tree, by `decide +kernel` (the file imports only Lean core and
the computable checker, no Mathlib).
-/

set_option autoImplicit false

namespace TruthMines.Core.BooleanAnalysis.LowCorrelation.Cert.Bulk

open TruthMines.Core.BooleanAnalysis.LowCorrelation.Cert BTree

/-- The bisection tree of `small_noise.py`. -/
def bulkTree : BTree :=
  (n (n (n l l) l) (n (n (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l (n (n l (n (n
    l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l
    l) (n l l))))) (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l)
    (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l))
    l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n
    (n (n l l) (n l l)) l)) l)) l))) (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l
    (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l) (n l l)) l) (n (n
    (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l
    l)) l)) l)) l)))) l) (n (n (n (n (n (n (n l l) (n l l)) (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l
    l))))) (n (n (n l l) l) (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n
    l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l))
    l)) l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l)
    (n (n (n l l) (n l l)) l)) l)) l))) (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n
    l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l) (n l l)) l) (n (n
    (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l
    l)) l)) l)) l)))) l))) (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) l))) (n (n (n (n (n (n l l) (n l
    l)) (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l (n (n l (n (n l l) (n l l))) (n
    l (n (n l l) (n l l))))))) (n (n (n l l) l) (n (n l (n (n l (n (n l l) l)) (n l l))) (n l (n (n l l) (n l
    l)))))) (n (n (n (n (n (n (n (n (n (n l l) (n l l)) l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l
    l) (n l l)) l)) l) (n (n (n (n (n l l) l) (n l (n l l))) (n l (n (n l l) (n l l)))) l)) l))) (n (n (n l l)
    (n l l)) (n (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))) (n (n (n (n (n (n l l) (n l l)) l)
    (n (n (n l l) (n l l)) l)) l) (n (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) l))) l) (n (n (n l l) (n
    l l)) (n l (n l l)))))) (n (n (n (n l l) (n l l)) (n (n l (n (n l (n (n l l) l)) (n l l))) (n l (n (n l l)
    l)))) (n l (n (n l l) (n l l))))))))) (n (n (n (n l l) l) (n (n l (n (n l (n (n l l) (n (n l l) l))) (n l
    (n l l)))) (n l (n (n l l) (n l l))))) (n l (n (n l (n l l)) (n l (n l (n l l))))))))

/-- The checker accepts the bisection tree (kernel computation, about 14 s). -/
theorem bulk_cert : bulkCheck bulkTree = true := by decide +kernel

end TruthMines.Core.BooleanAnalysis.LowCorrelation.Cert.Bulk
end
