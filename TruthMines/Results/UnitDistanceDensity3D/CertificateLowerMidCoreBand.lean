module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[78740 / 64, 97994 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateLowerMidCoreBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 78740 177 20 4, MacroBlock.mk 79094 24 20 0, MacroBlock.mk 79142 177 19 4, MacroBlock.mk 79496 24 20 0,
  MacroBlock.mk 79544 177 20 3, MacroBlock.mk 79898 24 20 0, MacroBlock.mk 79946 177 20 3
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 78740 80300 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 80300 24 20 0, MacroBlock.mk 80348 177 19 4, MacroBlock.mk 80702 24 20 0, MacroBlock.mk 80750 177 20 4,
  MacroBlock.mk 81104 24 21 0, MacroBlock.mk 81152 177 20 6
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 80300 81506 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 81506 24 20 0, MacroBlock.mk 81554 177 19 4, MacroBlock.mk 81908 24 20 0, MacroBlock.mk 81956 177 19 4,
  MacroBlock.mk 82310 24 20 0, MacroBlock.mk 82358 177 21 3, MacroBlock.mk 82712 24 22 0
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 81506 82760 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 82760 178 22 3, MacroBlock.mk 83116 24 23 0, MacroBlock.mk 83164 177 22 4, MacroBlock.mk 83518 24 20 0,
  MacroBlock.mk 83566 177 20 3
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 82760 83920 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 83920 24 19 0, MacroBlock.mk 83968 177 18 3, MacroBlock.mk 84322 24 18 3, MacroBlock.mk 84370 177 19 3,
  MacroBlock.mk 84724 24 20 0, MacroBlock.mk 84772 177 19 4, MacroBlock.mk 85126 24 19 2
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 83920 85174 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 85174 177 19 3, MacroBlock.mk 85528 24 19 0, MacroBlock.mk 85576 177 19 3, MacroBlock.mk 85930 24 18 0,
  MacroBlock.mk 85978 177 19 3, MacroBlock.mk 86332 24 19 0, MacroBlock.mk 86380 177 19 3, MacroBlock.mk 86734 24 19 0
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 85174 86782 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 86782 177 20 3, MacroBlock.mk 87136 24 20 0, MacroBlock.mk 87184 177 21 4, MacroBlock.mk 87538 24 22 0,
  MacroBlock.mk 87586 177 23 4
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 86782 87940 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 87940 24 25 4, MacroBlock.mk 87988 177 22 4, MacroBlock.mk 88342 24 21 0, MacroBlock.mk 88390 177 21 4,
  MacroBlock.mk 88744 24 22 2
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 87940 88792 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 88792 177 22 3, MacroBlock.mk 89146 24 21 0, MacroBlock.mk 89194 178 21 4, MacroBlock.mk 89550 24 22 0,
  MacroBlock.mk 89598 177 21 4, MacroBlock.mk 89952 24 19 0
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 88792 90000 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 90000 177 19 5, MacroBlock.mk 90354 24 20 0, MacroBlock.mk 90402 177 19 5, MacroBlock.mk 90756 24 19 0,
  MacroBlock.mk 90804 177 19 4, MacroBlock.mk 91158 24 20 0, MacroBlock.mk 91206 177 19 4
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 90000 91560 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 91560 24 20 0, MacroBlock.mk 91608 177 20 3, MacroBlock.mk 91962 24 20 0, MacroBlock.mk 92010 177 21 4,
  MacroBlock.mk 92364 24 22 0, MacroBlock.mk 92412 177 21 5
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 91560 92766 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 92766 24 22 0, MacroBlock.mk 92814 177 23 4, MacroBlock.mk 93168 24 25 4, MacroBlock.mk 93216 177 22 4
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 92766 93570 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 93570 24 21 0, MacroBlock.mk 93618 177 21 3, MacroBlock.mk 93972 24 21 0, MacroBlock.mk 94020 177 20 5,
  MacroBlock.mk 94374 24 21 0, MacroBlock.mk 94422 177 20 4
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 93570 94776 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 94776 24 20 0, MacroBlock.mk 94824 177 19 4, MacroBlock.mk 95178 24 20 0, MacroBlock.mk 95226 177 20 3,
  MacroBlock.mk 95580 24 20 0, MacroBlock.mk 95628 178 20 3
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 94776 95984 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 95984 24 20 0, MacroBlock.mk 96032 177 21 3, MacroBlock.mk 96386 24 21 0, MacroBlock.mk 96434 177 23 4,
  MacroBlock.mk 96788 24 25 4, MacroBlock.mk 96836 177 23 4
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 95984 97190 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 97190 24 24 2, MacroBlock.mk 97238 177 22 4, MacroBlock.mk 97592 24 21 0, MacroBlock.mk 97640 177 20 5
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 97190 97994 exitSegmentBlocks = true := by
  decide +kernel


end CertificateLowerMidCoreBandInternal

open CertificateLowerMidCoreBandInternal
def lowerMidCoreBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem lowerMidCoreBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 78740 97994 lowerMidCoreBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
