module

public import TruthMines.Results.BorsukLowDimension.FourContactStripLowSkewNegCertificate
public import TruthMines.Results.BorsukLowDimension.FourContactStripLowSkewPosCertificate
public import TruthMines.Results.BorsukLowDimension.FourContactStripHighSkewNegCertificate
public import TruthMines.Results.BorsukLowDimension.FourContactStripHighSkewPosCertificate
public import TruthMines.Results.BorsukLowDimension.FourContactStripDualSkewCertificate
public import TruthMines.Results.BorsukLowDimension.FourContactStripGapAndUpperCertificate

/-!
# Complete Hadamard–Gram–Schmidt Interval-Tree Verification for `R² ∈ [93 / 250, 3 / 8]`

Assembles the 12 leaf simple-polytope certificates (`60` four-dimensional simple polytopes) across
all six skew/gap/upper sub-regimes and verifies the division-free interval subdivision tree
`fourContactStripTree_valid` in Lean's pure kernel (`decide +kernel`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.FourContactStripCertificate

def stripLeafCert? : Nat → Option FourContactLeafCert
  | 0 => some lowSkewNegInnerLeaf
  | 1 => some lowSkewNegOuterLeaf
  | 2 => some lowSkewPosInnerLeaf
  | 3 => some lowSkewPosOuterLeaf
  | 4 => some highSkewNegMidLeaf
  | 5 => some highSkewNegExtremeLeaf
  | 6 => some highSkewPosMidLeaf
  | 7 => some highSkewPosExtremeLeaf
  | 8 => some dualSkewNegLeaf
  | 9 => some dualSkewPosLeaf
  | 10 => some deficitGapLeaf
  | 11 => some upperRadiusLeaf
  | _ => none

def stripWitness? (n : Nat) : Option HadamardWitnessZ :=
  (stripLeafCert? n).map (fun L => L.witness)

def fourContactStripTree : FourContactBoxTree :=
  (.split 0 596800 (.split 3 (-26230) .prunedCap (.split 3 26230 (.split 5 39344 (.split 2 39344 (.split 1 39344 (.split 3 0 (.split 1 19672 (.leaf 0) (.leaf 1)) (.split 1 19672 (.leaf 2) (.leaf 3))) (.split 3 0 (.split 1 59016 (.leaf 4) (.leaf 5)) (.split 1 59016 (.leaf 6) (.leaf 7)))) (.split 1 39344 (.prunedParsevalHigh { eCap := 78689, eRawLo := 51200, u2Lo := 0, u2Hi := 26230, u1Lo := 39344, u1Hi := 39345, u0Lo := 39344, u0Hi := 78689, eLo := 78688, eHi := 78689, c00Lo := 1126724, c00Hi := 1149769, c10Lo := (-9312), c10Hi := 9312, c11Lo := 1117335, c11Hi := 1131371, c20Lo := 13687, c20Hi := 13968, c21Lo := (-117), c21Hi := 14202, c22Lo := 1107765, c22Hi := 1126642, sxLo := (-13968), sxHi := 0, syLo := (-14202), syHi := (-13795), szLo := (-9473), szHi := 9830, r2Num := 3750, hNum := 220, lo3 := ⟨⟨3491, 3446, 3432⟩, ⟨3404, (-3625), (-3551)⟩, ⟨(-3710), 3402, (-3551)⟩, ⟨(-3624), (-3581), 3432⟩⟩, hi3 := ⟨⟨3666, 3537, 3552⟩, ⟨3580, (-3534), (-3431)⟩, ⟨(-3534), 3493, (-3431)⟩, ⟨(-3448), (-3490), 3552⟩⟩ }) (.split 3 0 (.leaf 8) (.leaf 9)))) (.leaf 10)) .prunedCap)) (.leaf 11))

theorem fourContactStripTree_valid :
    checkTreeWithWitnesses stripWitness? stripRootBox fourContactStripTree = true := by
  decide +kernel

theorem stripLeafCert_all_polysValid (n : Nat) (L : FourContactLeafCert)
    (h : stripLeafCert? n = some L) : L.polysValid = true := by
  match n with
  | 0 => rw [← Option.some.inj h]; exact lowSkewNegInnerLeaf_polysValid
  | 1 => rw [← Option.some.inj h]; exact lowSkewNegOuterLeaf_polysValid
  | 2 => rw [← Option.some.inj h]; exact lowSkewPosInnerLeaf_polysValid
  | 3 => rw [← Option.some.inj h]; exact lowSkewPosOuterLeaf_polysValid
  | 4 => rw [← Option.some.inj h]; exact highSkewNegMidLeaf_polysValid
  | 5 => rw [← Option.some.inj h]; exact highSkewNegExtremeLeaf_polysValid
  | 6 => rw [← Option.some.inj h]; exact highSkewPosMidLeaf_polysValid
  | 7 => rw [← Option.some.inj h]; exact highSkewPosExtremeLeaf_polysValid
  | 8 => rw [← Option.some.inj h]; exact dualSkewNegLeaf_polysValid
  | 9 => rw [← Option.some.inj h]; exact dualSkewPosLeaf_polysValid
  | 10 => rw [← Option.some.inj h]; exact deficitGapLeaf_polysValid
  | 11 => rw [← Option.some.inj h]; exact upperRadiusLeaf_polysValid
  | _ + 12 => simp [stripLeafCert?] at h

end TruthMines.BorsukLowDimension.FourContactStripCertificate
