module

public import TruthMines.Results.DegreeDiameterBounds.PureKernelCert
public import TruthMines.Results.DegreeDiameterBounds.DataDeg19Diam3

set_option autoImplicit false
set_option Elab.async false

/-!
# Pure-Kernel Certificate Slices for `N(19, 3) ≥ 2,828`

Certifies all adjacency, degree `≤ 19`, pairwise-coprime weight, and diameter-3 product-divisibility
obligations for the `2,828`-vertex (`26,500`-edge) simple graph `adjDeg19Diam3` inside Lean 4's
pure kernel (`decide +kernel`, zero `native_decide`, zero `Mathlib` overhead).
-/

@[expose] public section

namespace TruthMines.Results.DegreeDiameterBounds

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

theorem adjDeg19Diam3_len :
    listLen adjDeg19Diam3 (nat_lit 0) = nat_lit 2828 := by decide +kernel

theorem adjDeg19Diam3_weights :
    verifyWeightsFast (nat_lit 2828) = true := by decide +kernel

theorem adjDeg19Diam3_adjSlice1 :
    verifyAdjSliceFast (nat_lit 12) (nat_lit 19) adjDeg19Diam3 (nat_lit 0) (nat_lit 1414) = true :=
  by decide +kernel

theorem adjDeg19Diam3_adjSlice2 :
    verifyAdjSliceFast (nat_lit 12) (nat_lit 19) adjDeg19Diam3 (nat_lit 1414) (nat_lit 1414) = true :=
  by decide +kernel

theorem adjDeg19Diam3_b3Slice1 :
    verifyDiam3MulSliceFast (nat_lit 12) adjDeg19Diam3 (nat_lit 0) (nat_lit 1414) = true :=
  by decide +kernel

theorem adjDeg19Diam3_b3Slice2 :
    verifyDiam3MulSliceFast (nat_lit 12) adjDeg19Diam3 (nat_lit 1414) (nat_lit 1414) = true :=
  by decide +kernel

end TruthMines.Results.DegreeDiameterBounds
