module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[116138 / 64, 133830 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateCentralMidUpperBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 116138 177 21 3, MacroBlock.mk 116492 24 22 0, MacroBlock.mk 116540 177 23 4, MacroBlock.mk 116894 24 25 3,
  MacroBlock.mk 116942 177 22 4
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 116138 117296 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 117296 24 25 3, MacroBlock.mk 117344 177 23 4, MacroBlock.mk 117698 24 23 0, MacroBlock.mk 117746 177 22 3,
  MacroBlock.mk 118100 24 21 0
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 117296 118148 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 118148 177 21 3, MacroBlock.mk 118502 24 19 0, MacroBlock.mk 118550 177 19 3, MacroBlock.mk 118904 24 19 0,
  MacroBlock.mk 118952 177 19 3, MacroBlock.mk 119306 24 19 0, MacroBlock.mk 119354 177 19 2
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 118148 119708 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 119708 24 19 0, MacroBlock.mk 119756 177 19 3, MacroBlock.mk 120110 24 19 0, MacroBlock.mk 120158 177 19 3,
  MacroBlock.mk 120512 24 19 0, MacroBlock.mk 120560 177 19 4, MacroBlock.mk 120914 24 20 0
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 119708 120962 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 120962 177 20 3, MacroBlock.mk 121316 24 20 1, MacroBlock.mk 121364 177 22 4, MacroBlock.mk 121718 24 22 1,
  MacroBlock.mk 121766 178 21 3
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 120962 122122 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 122122 24 21 0, MacroBlock.mk 122170 177 20 4, MacroBlock.mk 122524 24 20 2, MacroBlock.mk 122572 177 21 3,
  MacroBlock.mk 122926 24 21 0, MacroBlock.mk 122974 177 20 4
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 122122 123328 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 123328 24 20 0, MacroBlock.mk 123376 177 21 3, MacroBlock.mk 123730 24 21 0, MacroBlock.mk 123778 177 20 4,
  MacroBlock.mk 124132 24 19 0, MacroBlock.mk 124180 177 21 3
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 123328 124534 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 124534 24 21 0, MacroBlock.mk 124582 177 22 4, MacroBlock.mk 124936 24 23 0, MacroBlock.mk 124984 177 23 4,
  MacroBlock.mk 125338 24 24 2
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 124534 125386 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 125386 177 23 4, MacroBlock.mk 125740 24 25 3, MacroBlock.mk 125788 177 22 4, MacroBlock.mk 126142 24 22 2,
  MacroBlock.mk 126190 177 22 3
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 125386 126544 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 126544 24 23 0, MacroBlock.mk 126592 177 22 4, MacroBlock.mk 126946 24 22 1, MacroBlock.mk 126994 177 22 3
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 126544 127348 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 127348 24 21 0, MacroBlock.mk 127396 177 20 4, MacroBlock.mk 127750 24 21 0, MacroBlock.mk 127798 177 22 4,
  MacroBlock.mk 128152 24 23 3, MacroBlock.mk 128200 178 22 5
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 127348 128556 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 128556 24 22 2, MacroBlock.mk 128604 177 23 4, MacroBlock.mk 128958 24 25 4, MacroBlock.mk 129006 177 22 4
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 128556 129360 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 129360 24 24 3, MacroBlock.mk 129408 177 23 4, MacroBlock.mk 129762 24 23 0, MacroBlock.mk 129810 177 22 4,
  MacroBlock.mk 130164 24 20 0
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 129360 130212 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 130212 177 20 3, MacroBlock.mk 130566 24 18 0, MacroBlock.mk 130614 177 19 3, MacroBlock.mk 130968 24 19 0,
  MacroBlock.mk 131016 177 19 3, MacroBlock.mk 131370 24 19 0, MacroBlock.mk 131418 177 19 3
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 130212 131772 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 131772 24 19 0, MacroBlock.mk 131820 177 19 3, MacroBlock.mk 132174 24 19 0, MacroBlock.mk 132222 177 19 4,
  MacroBlock.mk 132576 24 20 0, MacroBlock.mk 132624 177 21 4, MacroBlock.mk 132978 24 22 2
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 131772 133026 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 133026 177 22 4, MacroBlock.mk 133380 24 25 4, MacroBlock.mk 133428 177 23 4, MacroBlock.mk 133782 24 22 0
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 133026 133830 exitSegmentBlocks = true := by
  decide +kernel


end CertificateCentralMidUpperBandInternal

open CertificateCentralMidUpperBandInternal
def centralMidUpperBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem centralMidUpperBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 116138 133830 centralMidUpperBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
