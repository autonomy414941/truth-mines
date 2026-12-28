module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[31290 / 64, 46924 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateLowerSubMidBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 31290 177 22 4, MacroBlock.mk 31644 24 23 0, MacroBlock.mk 31692 177 22 4, MacroBlock.mk 32046 24 23 0,
  MacroBlock.mk 32094 177 22 4
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 31290 32448 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 32448 24 25 5, MacroBlock.mk 32496 177 23 4, MacroBlock.mk 32850 24 22 0, MacroBlock.mk 32898 177 21 4,
  MacroBlock.mk 33252 24 21 3
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 32448 33300 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 33300 177 21 4, MacroBlock.mk 33654 24 22 0, MacroBlock.mk 33702 177 22 3, MacroBlock.mk 34056 24 23 0,
  MacroBlock.mk 34104 177 22 4
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 33300 34458 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 34458 24 25 5, MacroBlock.mk 34506 177 23 4, MacroBlock.mk 34860 24 23 2, MacroBlock.mk 34908 177 22 4
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 34458 35262 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 35262 24 21 0, MacroBlock.mk 35310 177 21 3, MacroBlock.mk 35664 24 22 0, MacroBlock.mk 35712 177 22 3,
  MacroBlock.mk 36066 24 23 0, MacroBlock.mk 36114 177 23 4
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 35262 36468 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 36468 24 25 5, MacroBlock.mk 36516 177 22 4, MacroBlock.mk 36870 24 21 0, MacroBlock.mk 36918 177 20 4
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 36468 37272 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 37272 24 21 0, MacroBlock.mk 37320 178 21 4, MacroBlock.mk 37676 24 23 0, MacroBlock.mk 37724 177 22 4,
  MacroBlock.mk 38078 24 22 2
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 37272 38126 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 38126 177 22 3, MacroBlock.mk 38480 24 23 0, MacroBlock.mk 38528 177 22 4, MacroBlock.mk 38882 24 25 5,
  MacroBlock.mk 38930 177 23 4
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 38126 39284 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 39284 24 22 2, MacroBlock.mk 39332 177 23 4, MacroBlock.mk 39686 24 25 5, MacroBlock.mk 39734 177 23 4
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 39284 40088 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 40088 24 21 0, MacroBlock.mk 40136 177 21 4, MacroBlock.mk 40490 24 22 0, MacroBlock.mk 40538 177 21 4,
  MacroBlock.mk 40892 24 21 0, MacroBlock.mk 40940 177 21 3
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 40088 41294 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 41294 24 22 0, MacroBlock.mk 41342 177 22 4, MacroBlock.mk 41696 24 25 5, MacroBlock.mk 41744 177 23 4,
  MacroBlock.mk 42098 24 21 3
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 41294 42146 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 42146 177 22 4, MacroBlock.mk 42500 24 25 5, MacroBlock.mk 42548 177 23 4, MacroBlock.mk 42902 24 23 3
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 42146 42950 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 42950 177 22 5, MacroBlock.mk 43304 24 23 0, MacroBlock.mk 43352 177 22 4, MacroBlock.mk 43706 24 23 0,
  MacroBlock.mk 43754 178 23 4
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 42950 44110 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 44110 24 25 5, MacroBlock.mk 44158 177 22 4, MacroBlock.mk 44512 24 22 0, MacroBlock.mk 44560 177 21 4,
  MacroBlock.mk 44914 24 21 0
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 44110 44962 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 44962 177 21 3, MacroBlock.mk 45316 24 21 0, MacroBlock.mk 45364 177 22 3, MacroBlock.mk 45718 24 22 0,
  MacroBlock.mk 45766 177 23 4
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 44962 46120 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 46120 24 25 5, MacroBlock.mk 46168 177 22 4, MacroBlock.mk 46522 24 22 0, MacroBlock.mk 46570 177 22 3
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 46120 46924 exitSegmentBlocks = true := by
  decide +kernel


end CertificateLowerSubMidBandInternal

open CertificateLowerSubMidBandInternal
def lowerSubMidBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem lowerSubMidBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 31290 46924 lowerSubMidBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
