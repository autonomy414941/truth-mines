module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[46924 / 64, 62252 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateUpperSubMidBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 46924 24 22 0, MacroBlock.mk 46972 177 22 4, MacroBlock.mk 47326 24 24 2, MacroBlock.mk 47374 177 23 4,
  MacroBlock.mk 47728 24 24 2
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 46924 47776 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 47776 177 23 4, MacroBlock.mk 48130 24 25 5, MacroBlock.mk 48178 177 23 4, MacroBlock.mk 48532 24 24 6
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 47776 48580 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 48580 177 23 4, MacroBlock.mk 48934 24 23 0, MacroBlock.mk 48982 177 23 4, MacroBlock.mk 49336 24 25 5,
  MacroBlock.mk 49384 177 23 4
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 48580 49738 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 49738 24 22 0, MacroBlock.mk 49786 177 22 4, MacroBlock.mk 50140 24 23 2, MacroBlock.mk 50188 178 22 5
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 49738 50544 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 50544 24 23 0, MacroBlock.mk 50592 177 22 4, MacroBlock.mk 50946 24 21 0, MacroBlock.mk 50994 177 22 4,
  MacroBlock.mk 51348 24 23 0
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 50544 51396 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 51396 177 22 3, MacroBlock.mk 51750 24 22 1, MacroBlock.mk 51798 177 23 4, MacroBlock.mk 52152 24 25 5,
  MacroBlock.mk 52200 177 23 4
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 51396 52554 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 52554 24 22 0, MacroBlock.mk 52602 177 21 5, MacroBlock.mk 52956 24 21 1, MacroBlock.mk 53004 177 23 4,
  MacroBlock.mk 53358 24 25 5
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 52554 53406 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 53406 177 22 4, MacroBlock.mk 53760 24 23 0, MacroBlock.mk 53808 177 21 5, MacroBlock.mk 54162 24 22 0,
  MacroBlock.mk 54210 177 22 4
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 53406 54564 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 54564 24 23 0, MacroBlock.mk 54612 177 23 4, MacroBlock.mk 54966 24 24 2, MacroBlock.mk 55014 177 22 3
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 54564 55368 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 55368 24 21 0, MacroBlock.mk 55416 177 21 3, MacroBlock.mk 55770 24 20 0, MacroBlock.mk 55818 177 20 4,
  MacroBlock.mk 56172 24 21 0, MacroBlock.mk 56220 177 22 4
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 55368 56574 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 56574 24 25 5, MacroBlock.mk 56622 178 23 5, MacroBlock.mk 56978 24 23 0, MacroBlock.mk 57026 177 21 4
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 56574 57380 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 57380 24 20 0, MacroBlock.mk 57428 177 20 3, MacroBlock.mk 57782 24 20 0, MacroBlock.mk 57830 177 20 6,
  MacroBlock.mk 58184 24 21 0, MacroBlock.mk 58232 177 23 4
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 57380 58586 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 58586 24 25 5, MacroBlock.mk 58634 177 22 6, MacroBlock.mk 58988 24 22 0, MacroBlock.mk 59036 177 21 5,
  MacroBlock.mk 59390 24 21 0
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 58586 59438 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 59438 177 21 3, MacroBlock.mk 59792 24 21 0, MacroBlock.mk 59840 177 22 4, MacroBlock.mk 60194 24 23 2,
  MacroBlock.mk 60242 177 22 4
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 59438 60596 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 60596 24 22 0, MacroBlock.mk 60644 177 22 4, MacroBlock.mk 60998 24 23 2, MacroBlock.mk 61046 177 22 4,
  MacroBlock.mk 61400 24 21 0
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 60596 61448 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 61448 177 23 4, MacroBlock.mk 61802 24 24 2, MacroBlock.mk 61850 177 23 4, MacroBlock.mk 62204 24 25 2
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 61448 62252 exitSegmentBlocks = true := by
  decide +kernel


end CertificateUpperSubMidBandInternal

open CertificateUpperSubMidBandInternal
def upperSubMidBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem upperSubMidBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 46924 62252 upperSubMidBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
