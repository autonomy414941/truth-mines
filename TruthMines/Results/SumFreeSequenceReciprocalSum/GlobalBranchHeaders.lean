module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalAllTemplates

/-!
# Mathlib-Free Pure-Kernel Verification of Global Interior Branch Headers
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

namespace TruthMines.SumFreeSequenceReciprocalSum

theorem branchHead_4_verified :
    ∃ head : ChunkTree,
      verifyBranchHeader globalTmplBTree 2680000000 3 255 1750000000 5 23 head = true :=
  ⟨(.leaf 0x4f500000001000000070000000600000005000000040000000300000002000000010000000000000008), rfl⟩

theorem branchHead_5_verified :
    ∃ head : ChunkTree,
      verifyBranchHeader globalTmplBTree 2680000000 3 495 1700000000 6 84 head = true :=
  ⟨(.leaf 0x69500000001000000080000000300000002000000010000000000000005), rfl⟩

theorem branchHead_6_verified :
    ∃ head : ChunkTree,
      verifyBranchHeader globalTmplBTree 2680000000 3 975 1666666667 7 56 head = true :=
  ⟨(.leaf 0x73600000001000000090000000300000002000000010000000000000005), rfl⟩

theorem branchHead_7_verified :
    ∃ head : ChunkTree,
      verifyBranchHeader globalTmplBTree 2680000000 3 1935 1642857143 8 50 head = true :=
  ⟨(.leaf 0x77f000000010000000a0000000300000002000000010000000000000005), rfl⟩

theorem branchHead_3_verified :
    ∃ head : ChunkTree,
      verifyBranchHeader globalTmplBTree 2680000000 2 15 1500000000 3 29 head = true :=
  ⟨(.leaf 0x822000000010000000300000002000000010000000000000004), rfl⟩

theorem branchHead_2_verified :
    ∃ head : ChunkTree,
      verifyBranchHeader globalTmplBTree 2680000000 1 3 1000000000 2 17 head = true :=
  ⟨(.leaf 0x8750000000100000000), rfl⟩

theorem branchHead_1_verified :
    ∃ head : ChunkTree,
      verifyBranchHeader globalTmplBTree 2680000000 0 1 0 1 3 head = true :=
  ⟨(.leaf 0x8790000000100000000), rfl⟩

end TruthMines.SumFreeSequenceReciprocalSum
