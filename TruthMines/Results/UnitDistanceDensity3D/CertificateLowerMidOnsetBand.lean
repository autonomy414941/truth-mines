module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[62252 / 64, 78740 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateLowerMidOnsetBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 62252 177 23 5, MacroBlock.mk 62606 24 25 5, MacroBlock.mk 62654 177 22 4, MacroBlock.mk 63008 24 23 3,
  MacroBlock.mk 63056 178 22 4
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 62252 63412 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 63412 24 22 0, MacroBlock.mk 63460 177 23 4, MacroBlock.mk 63814 24 25 4, MacroBlock.mk 63862 177 22 4,
  MacroBlock.mk 64216 24 22 3
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 63412 64264 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 64264 177 22 4, MacroBlock.mk 64618 24 23 0, MacroBlock.mk 64666 177 22 4, MacroBlock.mk 65020 24 22 0
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 64264 65068 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 65068 177 21 3, MacroBlock.mk 65422 24 21 0, MacroBlock.mk 65470 177 20 3, MacroBlock.mk 65824 24 20 0,
  MacroBlock.mk 65872 177 21 3, MacroBlock.mk 66226 24 22 0
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 65068 66274 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 66274 177 21 4, MacroBlock.mk 66628 24 22 0, MacroBlock.mk 66676 177 23 4, MacroBlock.mk 67030 24 25 4,
  MacroBlock.mk 67078 177 22 4
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 66274 67432 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 67432 24 23 0, MacroBlock.mk 67480 177 22 4, MacroBlock.mk 67834 24 23 0, MacroBlock.mk 67882 177 22 4
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 67432 68236 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 68236 24 22 1, MacroBlock.mk 68284 177 22 3, MacroBlock.mk 68638 24 20 2, MacroBlock.mk 68686 177 20 3,
  MacroBlock.mk 69040 24 20 0, MacroBlock.mk 69088 177 20 3
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 68236 69442 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 69442 24 20 0, MacroBlock.mk 69490 178 20 3, MacroBlock.mk 69846 24 20 0, MacroBlock.mk 69894 177 20 4,
  MacroBlock.mk 70248 24 21 0, MacroBlock.mk 70296 177 21 3
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 69442 70650 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 70650 24 20 0, MacroBlock.mk 70698 177 21 4, MacroBlock.mk 71052 24 22 0, MacroBlock.mk 71100 177 22 3,
  MacroBlock.mk 71454 24 23 0
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 70650 71502 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 71502 177 22 3, MacroBlock.mk 71856 24 21 0, MacroBlock.mk 71904 177 21 4, MacroBlock.mk 72258 24 22 0,
  MacroBlock.mk 72306 177 21 4, MacroBlock.mk 72660 24 22 0
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 71502 72708 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 72708 177 23 4, MacroBlock.mk 73062 24 25 5, MacroBlock.mk 73110 177 22 5, MacroBlock.mk 73464 24 21 0
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 72708 73512 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 73512 177 21 3, MacroBlock.mk 73866 24 20 0, MacroBlock.mk 73914 177 20 3, MacroBlock.mk 74268 24 20 0,
  MacroBlock.mk 74316 177 20 3, MacroBlock.mk 74670 24 20 0
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 73512 74718 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 74718 177 20 3, MacroBlock.mk 75072 24 19 0, MacroBlock.mk 75120 177 20 3, MacroBlock.mk 75474 24 20 0,
  MacroBlock.mk 75522 177 21 3, MacroBlock.mk 75876 24 21 0, MacroBlock.mk 75924 178 21 3
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 74718 76280 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 76280 24 21 2, MacroBlock.mk 76328 177 22 5, MacroBlock.mk 76682 24 25 4, MacroBlock.mk 76730 177 23 4
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 76280 77084 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 77084 24 22 0, MacroBlock.mk 77132 177 23 4, MacroBlock.mk 77486 24 25 4, MacroBlock.mk 77534 177 22 5,
  MacroBlock.mk 77888 24 23 0
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 77084 77936 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 77936 177 23 4, MacroBlock.mk 78290 24 25 4, MacroBlock.mk 78338 177 22 4, MacroBlock.mk 78692 24 21 0
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 77936 78740 exitSegmentBlocks = true := by
  decide +kernel


end CertificateLowerMidOnsetBandInternal

open CertificateLowerMidOnsetBandInternal
def lowerMidOnsetBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem lowerMidOnsetBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 62252 78740 lowerMidOnsetBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
