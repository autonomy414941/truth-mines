module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalAllTemplates

/-!
# Global Prefix Tree Certificate — Shard 21 of 21 (`kLen = 0`, `[2, 3)`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- Pure-kernel verification of Global prefix-tree slice 21 (`[2, 3)`, `38` words). -/
theorem globalSlice21_verified :
    ∃ packed : ChunkTree,
      verifyPrefixSlice globalTmplBTree 2680000000 0 1 0 1 2 3 packed = true :=
  ⟨(.node (.leaf 0x876000000010000000500000002000000000000000300000006000000010000000300000002000008780000000100000000000000050000000100000002) (.node (.leaf 0x4000000050000000000000004000008740000000100000009000000060000000400000002000000000000000500000008000000000000000400000001) (.leaf 0x8770000000100000006000000040000000200000000))), rfl⟩

end TruthMines.SumFreeSequenceReciprocalSum
