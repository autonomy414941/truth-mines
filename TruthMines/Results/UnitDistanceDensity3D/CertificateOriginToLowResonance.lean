module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[16 / 64, 6358 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateOriginToLowResonanceInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 16 16 21 0, MacroBlock.mk 48 16 18 0, MacroBlock.mk 80 16 17 0, MacroBlock.mk 112 16 17 0,
  MacroBlock.mk 144 16 18 0, MacroBlock.mk 176 16 19 0, MacroBlock.mk 208 16 21 0, MacroBlock.mk 240 8 22 0
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 16 256 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 256 11 24 1, MacroBlock.mk 278 6 25 2, MacroBlock.mk 290 3 25 6, MacroBlock.mk 296 3 25 0
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 256 302 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 302 12 25 1, MacroBlock.mk 326 44 23 1, MacroBlock.mk 414 44 18 0, MacroBlock.mk 502 44 19 0,
  MacroBlock.mk 590 22 21 0, MacroBlock.mk 634 11 23 0
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 302 656 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 656 6 25 0, MacroBlock.mk 668 6 25 6, MacroBlock.mk 680 24 25 4, MacroBlock.mk 728 44 21 1
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 656 816 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 816 44 17 0, MacroBlock.mk 904 44 17 0, MacroBlock.mk 992 45 24 4, MacroBlock.mk 1082 12 25 6,
  MacroBlock.mk 1106 12 24 1
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 816 1130 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 1130 44 22 1, MacroBlock.mk 1218 44 17 0, MacroBlock.mk 1306 44 17 0, MacroBlock.mk 1394 45 25 3,
  MacroBlock.mk 1484 12 25 6, MacroBlock.mk 1508 12 23 1
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 1130 1532 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 1532 44 21 2, MacroBlock.mk 1620 44 16 0, MacroBlock.mk 1708 44 17 0, MacroBlock.mk 1796 45 23 3,
  MacroBlock.mk 1886 24 25 5, MacroBlock.mk 1934 59 22 2
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 1532 2052 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 2052 59 14 0, MacroBlock.mk 2170 59 22 3, MacroBlock.mk 2288 12 25 5, MacroBlock.mk 2312 12 25 6,
  MacroBlock.mk 2336 59 22 4
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 2052 2454 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 2454 59 15 0, MacroBlock.mk 2572 59 23 2, MacroBlock.mk 2690 24 25 5, MacroBlock.mk 2738 59 22 2,
  MacroBlock.mk 2856 59 15 0, MacroBlock.mk 2974 59 23 2
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 2454 3092 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 3092 12 25 6, MacroBlock.mk 3116 12 25 6, MacroBlock.mk 3140 59 23 2, MacroBlock.mk 3258 59 15 0,
  MacroBlock.mk 3376 59 23 3
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 3092 3494 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 3494 24 25 6, MacroBlock.mk 3542 59 22 2, MacroBlock.mk 3660 59 15 0, MacroBlock.mk 3778 59 23 3,
  MacroBlock.mk 3896 12 25 6
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 3494 3920 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 3920 12 25 2, MacroBlock.mk 3944 59 22 2, MacroBlock.mk 4062 59 15 0, MacroBlock.mk 4180 59 23 2,
  MacroBlock.mk 4298 24 25 6
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 3920 4346 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 4346 59 22 3, MacroBlock.mk 4464 59 15 0, MacroBlock.mk 4582 59 23 2, MacroBlock.mk 4700 12 25 6,
  MacroBlock.mk 4724 12 25 2
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 4346 4748 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 4748 59 22 3, MacroBlock.mk 4866 59 15 0, MacroBlock.mk 4984 60 23 3, MacroBlock.mk 5104 24 25 6,
  MacroBlock.mk 5152 59 22 2
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 4748 5270 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 5270 59 15 0, MacroBlock.mk 5388 59 23 2, MacroBlock.mk 5506 24 25 5, MacroBlock.mk 5554 59 22 3,
  MacroBlock.mk 5672 59 15 0, MacroBlock.mk 5790 59 23 2
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 5270 5908 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 5908 24 25 6, MacroBlock.mk 5956 59 22 2, MacroBlock.mk 6074 59 15 0, MacroBlock.mk 6192 59 23 2,
  MacroBlock.mk 6310 24 25 6
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 5908 6358 exitSegmentBlocks = true := by
  decide +kernel


end CertificateOriginToLowResonanceInternal

open CertificateOriginToLowResonanceInternal
def originToLowResonanceBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem originToLowResonanceChain_valid :
    checkBlockChain certHeader certRadii certTiers 16 6358 originToLowResonanceBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
