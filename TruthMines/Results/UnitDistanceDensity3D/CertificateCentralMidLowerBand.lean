module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[97994 / 64, 116138 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateCentralMidLowerBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 97994 24 20 0, MacroBlock.mk 98042 177 19 4, MacroBlock.mk 98396 24 19 0, MacroBlock.mk 98444 177 19 3,
  MacroBlock.mk 98798 24 19 0, MacroBlock.mk 98846 177 19 5, MacroBlock.mk 99200 24 20 0
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 97994 99248 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 99248 177 19 4, MacroBlock.mk 99602 24 20 0, MacroBlock.mk 99650 177 19 5, MacroBlock.mk 100004 24 20 0,
  MacroBlock.mk 100052 177 20 4, MacroBlock.mk 100406 24 20 3, MacroBlock.mk 100454 177 22 4
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 99248 100808 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 100808 24 23 2, MacroBlock.mk 100856 177 22 4, MacroBlock.mk 101210 24 23 0, MacroBlock.mk 101258 177 23 4
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 100808 101612 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 101612 24 25 4, MacroBlock.mk 101660 177 22 4, MacroBlock.mk 102014 24 21 0, MacroBlock.mk 102062 178 22 3,
  MacroBlock.mk 102418 24 22 0
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 101612 102466 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 102466 177 22 4, MacroBlock.mk 102820 24 23 0, MacroBlock.mk 102868 177 22 3, MacroBlock.mk 103222 24 21 2,
  MacroBlock.mk 103270 177 21 4
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 102466 103624 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 103624 24 22 0, MacroBlock.mk 103672 177 21 3, MacroBlock.mk 104026 24 21 0, MacroBlock.mk 104074 177 21 3,
  MacroBlock.mk 104428 24 21 0, MacroBlock.mk 104476 177 20 4
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 103624 104830 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 104830 24 20 0, MacroBlock.mk 104878 177 19 5, MacroBlock.mk 105232 24 19 0, MacroBlock.mk 105280 177 19 3,
  MacroBlock.mk 105634 24 19 0, MacroBlock.mk 105682 177 19 4, MacroBlock.mk 106036 24 20 0
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 104830 106084 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 106084 177 20 3, MacroBlock.mk 106438 24 20 0, MacroBlock.mk 106486 177 20 4, MacroBlock.mk 106840 24 21 0,
  MacroBlock.mk 106888 177 20 4, MacroBlock.mk 107242 24 21 0
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 106084 107290 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 107290 177 20 4, MacroBlock.mk 107644 24 20 0, MacroBlock.mk 107692 177 20 3, MacroBlock.mk 108046 24 20 0,
  MacroBlock.mk 108094 177 20 3, MacroBlock.mk 108448 24 20 0
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 107290 108496 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 108496 178 20 4, MacroBlock.mk 108852 24 21 0, MacroBlock.mk 108900 177 20 3, MacroBlock.mk 109254 24 20 0,
  MacroBlock.mk 109302 177 20 3, MacroBlock.mk 109656 24 20 0
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 108496 109704 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 109704 177 20 3, MacroBlock.mk 110058 24 20 0, MacroBlock.mk 110106 177 20 3, MacroBlock.mk 110460 24 20 0,
  MacroBlock.mk 110508 177 21 3, MacroBlock.mk 110862 24 21 0
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 109704 110910 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 110910 177 21 4, MacroBlock.mk 111264 24 22 0, MacroBlock.mk 111312 177 22 5, MacroBlock.mk 111666 24 25 0,
  MacroBlock.mk 111714 177 22 5
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 110910 112068 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 112068 24 22 0, MacroBlock.mk 112116 177 21 4, MacroBlock.mk 112470 24 22 0, MacroBlock.mk 112518 177 21 3,
  MacroBlock.mk 112872 24 21 0
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 112068 112920 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 112920 177 23 4, MacroBlock.mk 113274 24 25 4, MacroBlock.mk 113322 177 23 4, MacroBlock.mk 113676 24 25 2
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 112920 113724 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 113724 177 22 4, MacroBlock.mk 114078 24 21 0, MacroBlock.mk 114126 177 20 4, MacroBlock.mk 114480 24 19 0,
  MacroBlock.mk 114528 177 19 3, MacroBlock.mk 114882 24 19 0
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 113724 114930 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 114930 178 19 3, MacroBlock.mk 115286 24 20 0, MacroBlock.mk 115334 177 19 4, MacroBlock.mk 115688 24 20 0,
  MacroBlock.mk 115736 177 21 3, MacroBlock.mk 116090 24 22 0
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 114930 116138 exitSegmentBlocks = true := by
  decide +kernel


end CertificateCentralMidLowerBandInternal

open CertificateCentralMidLowerBandInternal
def centralMidLowerBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem centralMidLowerBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 97994 116138 centralMidLowerBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
