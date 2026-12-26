module

public import TruthMines.Results.DegreeDiameterBounds.PureKernelCert
public import TruthMines.Results.DegreeDiameterBounds.DataDeg20Diam3

set_option autoImplicit false
set_option Elab.async false

/-!
# Pure-Kernel Certificate Slices for `N(20, 3) ≥ 2,909`

Certifies all adjacency, degree `≤ 20`, pairwise-coprime weight, and diameter-3 product-divisibility
obligations for the `2,909`-vertex (`27,885`-edge) simple graph `adjDeg20Diam3` inside Lean 4's
pure kernel (`decide +kernel`, zero `native_decide`, zero `Mathlib` overhead).
-/

@[expose] public section

namespace TruthMines.Results.DegreeDiameterBounds

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

theorem adjDeg20Diam3_len :
    listLen adjDeg20Diam3 (nat_lit 0) = nat_lit 2909 := by decide +kernel

theorem adjDeg20Diam3_weights :
    verifyWeightsFast (nat_lit 2909) = true := by decide +kernel

theorem adjDeg20Diam3_adjSlice1 :
    verifyAdjSliceFast (nat_lit 12) (nat_lit 20) adjDeg20Diam3 (nat_lit 0) (nat_lit 1455) = true :=
  by decide +kernel

theorem adjDeg20Diam3_adjSlice2 :
    verifyAdjSliceFast (nat_lit 12) (nat_lit 20) adjDeg20Diam3 (nat_lit 1455) (nat_lit 1454) = true :=
  by decide +kernel

theorem adjDeg20Diam3_b3Slice1 :
    verifyDiam3MulSliceFast (nat_lit 12) adjDeg20Diam3 (nat_lit 0) (nat_lit 1455) = true :=
  by decide +kernel

theorem adjDeg20Diam3_b3Slice2 :
    verifyDiam3MulSliceFast (nat_lit 12) adjDeg20Diam3 (nat_lit 1455) (nat_lit 1454) = true :=
  by decide +kernel

end TruthMines.Results.DegreeDiameterBounds
