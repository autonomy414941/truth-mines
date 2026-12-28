module

public import TruthMines.Results.SwapUpper.Progress
public import TruthMines.Results.SwapUpper.Safety

/-!
# Consensus on a finite alphabet with only binary swaps

For n named processes with proposals of h bits, 25n + 3h + 1
binary objects suffice. Each access is a swap. In particular
this bound needs no read-only operations even on control bits.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

/-- A deterministic obstruction-free consensus algorithm using
only binary swap objects, for every alphabet of size at most 2^h. -/
theorem upper_proof (n q h : ℕ) (hq : q ≤ 2^h) :
    Possible n q (25*n + 3*h + 1) := by
  obtain ⟨B⟩ := packed n q h hq
  exact ⟨_,_,inferInstance,inferInstance,B.machine,
    by simp [Addr,Mark]; omega,safe B,obstructionFree B⟩

end TruthMines.Results.SwapUpper
