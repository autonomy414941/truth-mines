module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[6358 / 64, 17214 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateLowResonanceInnerInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 6358 59 22 4, MacroBlock.mk 6476 59 15 0, MacroBlock.mk 6594 59 23 2, MacroBlock.mk 6712 24 25 6,
  MacroBlock.mk 6760 59 22 3, MacroBlock.mk 6878 59 15 0, MacroBlock.mk 6996 59 23 2
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 6358 7114 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 7114 24 25 6, MacroBlock.mk 7162 59 23 2, MacroBlock.mk 7280 59 15 0, MacroBlock.mk 7398 59 23 2,
  MacroBlock.mk 7516 24 25 6
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 7114 7564 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 7564 59 23 2, MacroBlock.mk 7682 59 15 0, MacroBlock.mk 7800 59 23 2, MacroBlock.mk 7918 24 25 6,
  MacroBlock.mk 7966 59 23 2
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 7564 8084 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 8084 59 15 0, MacroBlock.mk 8202 59 23 2, MacroBlock.mk 8320 24 25 6, MacroBlock.mk 8368 59 22 3,
  MacroBlock.mk 8486 59 16 0, MacroBlock.mk 8604 59 23 3
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 8084 8722 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 8722 24 25 6, MacroBlock.mk 8770 59 22 2, MacroBlock.mk 8888 59 15 0, MacroBlock.mk 9006 59 23 3,
  MacroBlock.mk 9124 24 25 5
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 8722 9172 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 9172 59 22 2, MacroBlock.mk 9290 59 15 0, MacroBlock.mk 9408 59 23 3, MacroBlock.mk 9526 24 25 5,
  MacroBlock.mk 9574 59 22 2
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 9172 9692 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 9692 59 15 0, MacroBlock.mk 9810 59 23 3, MacroBlock.mk 9928 24 25 6, MacroBlock.mk 9976 59 22 2,
  MacroBlock.mk 10094 59 15 0, MacroBlock.mk 10212 59 23 3
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 9692 10330 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 10330 24 25 5, MacroBlock.mk 10378 59 22 2, MacroBlock.mk 10496 59 15 0, MacroBlock.mk 10614 59 23 3,
  MacroBlock.mk 10732 24 25 5
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 10330 10780 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 10780 59 22 2, MacroBlock.mk 10898 59 15 0, MacroBlock.mk 11016 59 23 3, MacroBlock.mk 11134 24 25 6,
  MacroBlock.mk 11182 59 22 3, MacroBlock.mk 11300 59 15 0
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 10780 11418 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 11418 60 23 3, MacroBlock.mk 11538 24 25 5, MacroBlock.mk 11586 177 23 5, MacroBlock.mk 11940 24 25 6,
  MacroBlock.mk 11988 177 23 4
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 11418 12342 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 12342 24 25 6, MacroBlock.mk 12390 177 24 4, MacroBlock.mk 12744 24 25 6, MacroBlock.mk 12792 177 23 4
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 12342 13146 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 13146 24 25 5, MacroBlock.mk 13194 177 23 5, MacroBlock.mk 13548 24 25 5, MacroBlock.mk 13596 177 23 4
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 13146 13950 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 13950 24 25 6, MacroBlock.mk 13998 177 23 4, MacroBlock.mk 14352 24 25 6, MacroBlock.mk 14400 177 23 4
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 13950 14754 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 14754 24 25 6, MacroBlock.mk 14802 177 23 4, MacroBlock.mk 15156 24 25 6, MacroBlock.mk 15204 177 23 4,
  MacroBlock.mk 15558 24 24 3
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 14754 15606 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 15606 177 23 4, MacroBlock.mk 15960 24 25 6, MacroBlock.mk 16008 177 23 4, MacroBlock.mk 16362 24 22 0
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 15606 16410 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 16410 177 23 4, MacroBlock.mk 16764 24 24 2, MacroBlock.mk 16812 177 23 5, MacroBlock.mk 17166 24 25 6
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 16410 17214 exitSegmentBlocks = true := by
  decide +kernel


end CertificateLowResonanceInnerInternal

open CertificateLowResonanceInnerInternal
def lowResonanceInnerBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem lowResonanceInnerChain_valid :
    checkBlockChain certHeader certRadii certTiers 6358 17214 lowResonanceInnerBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
