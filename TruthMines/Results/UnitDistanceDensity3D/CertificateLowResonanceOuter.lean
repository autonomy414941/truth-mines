module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[17214 / 64, 31290 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateLowResonanceOuterInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 17214 177 24 4, MacroBlock.mk 17568 24 25 5, MacroBlock.mk 17616 178 24 5, MacroBlock.mk 17972 24 25 6,
  MacroBlock.mk 18020 177 23 4
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 17214 18374 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 18374 24 24 1, MacroBlock.mk 18422 177 24 4, MacroBlock.mk 18776 24 25 6, MacroBlock.mk 18824 177 23 5
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 18374 19178 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 19178 24 25 5, MacroBlock.mk 19226 177 23 4, MacroBlock.mk 19580 24 23 2, MacroBlock.mk 19628 177 23 4
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 19178 19982 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 19982 24 25 6, MacroBlock.mk 20030 177 23 4, MacroBlock.mk 20384 24 25 5, MacroBlock.mk 20432 177 24 4
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 19982 20786 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 20786 24 25 6, MacroBlock.mk 20834 177 23 4, MacroBlock.mk 21188 24 25 2, MacroBlock.mk 21236 177 23 5
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 20786 21590 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 21590 24 25 5, MacroBlock.mk 21638 177 23 4, MacroBlock.mk 21992 24 24 2, MacroBlock.mk 22040 177 22 4,
  MacroBlock.mk 22394 24 23 2
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 21590 22442 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 22442 177 23 5, MacroBlock.mk 22796 24 25 6, MacroBlock.mk 22844 177 23 4, MacroBlock.mk 23198 24 25 5
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 22442 23246 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 23246 177 23 4, MacroBlock.mk 23600 24 23 1, MacroBlock.mk 23648 177 23 4, MacroBlock.mk 24002 24 25 6
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 23246 24050 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 24050 178 23 4, MacroBlock.mk 24406 24 23 2, MacroBlock.mk 24454 177 23 4, MacroBlock.mk 24808 24 25 6
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 24050 24856 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 24856 177 22 4, MacroBlock.mk 25210 24 22 3, MacroBlock.mk 25258 177 23 4, MacroBlock.mk 25612 24 25 6,
  MacroBlock.mk 25660 177 23 4
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 24856 26014 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 26014 24 25 5, MacroBlock.mk 26062 177 22 4, MacroBlock.mk 26416 24 22 1, MacroBlock.mk 26464 177 21 3,
  MacroBlock.mk 26818 24 21 0
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 26014 26866 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 26866 177 21 3, MacroBlock.mk 27220 24 21 0, MacroBlock.mk 27268 177 22 5, MacroBlock.mk 27622 24 25 6,
  MacroBlock.mk 27670 177 23 4
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 26866 28024 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 28024 24 25 5, MacroBlock.mk 28072 177 23 4, MacroBlock.mk 28426 24 25 5, MacroBlock.mk 28474 177 22 4
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 28024 28828 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 28828 24 20 0, MacroBlock.mk 28876 177 22 3, MacroBlock.mk 29230 24 22 0, MacroBlock.mk 29278 177 22 3,
  MacroBlock.mk 29632 24 23 2
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 28828 29680 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 29680 177 22 4, MacroBlock.mk 30034 24 23 0, MacroBlock.mk 30082 177 23 4, MacroBlock.mk 30436 24 25 5
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 29680 30484 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 30484 178 22 4, MacroBlock.mk 30840 24 23 0, MacroBlock.mk 30888 177 23 4, MacroBlock.mk 31242 24 25 5
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 30484 31290 exitSegmentBlocks = true := by
  decide +kernel


end CertificateLowResonanceOuterInternal

open CertificateLowResonanceOuterInternal
def lowResonanceOuterBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem lowResonanceOuterChain_valid :
    checkBlockChain certHeader certRadii certTiers 17214 31290 lowResonanceOuterBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
