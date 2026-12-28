module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[133830 / 64, 153534 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateUpperMidCoreBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 133830 177 21 5, MacroBlock.mk 134184 24 21 0, MacroBlock.mk 134232 177 21 3, MacroBlock.mk 134586 24 20 0,
  MacroBlock.mk 134634 178 20 6, MacroBlock.mk 134990 24 21 0
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 133830 135038 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 135038 177 21 4, MacroBlock.mk 135392 24 22 0, MacroBlock.mk 135440 177 21 3, MacroBlock.mk 135794 24 21 0,
  MacroBlock.mk 135842 177 21 3, MacroBlock.mk 136196 24 21 0
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 135038 136244 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 136244 177 20 5, MacroBlock.mk 136598 24 21 0, MacroBlock.mk 136646 177 20 4, MacroBlock.mk 137000 24 21 0,
  MacroBlock.mk 137048 177 21 4, MacroBlock.mk 137402 24 22 0
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 136244 137450 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 137450 177 21 6, MacroBlock.mk 137804 24 22 0, MacroBlock.mk 137852 177 21 4, MacroBlock.mk 138206 24 20 2,
  MacroBlock.mk 138254 177 20 3
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 137450 138608 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 138608 24 20 0, MacroBlock.mk 138656 177 19 4, MacroBlock.mk 139010 24 19 0, MacroBlock.mk 139058 177 19 4,
  MacroBlock.mk 139412 24 20 0, MacroBlock.mk 139460 177 19 4, MacroBlock.mk 139814 24 19 0
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 138608 139862 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 139862 177 19 3, MacroBlock.mk 140216 24 20 0, MacroBlock.mk 140264 177 19 4, MacroBlock.mk 140618 24 19 0,
  MacroBlock.mk 140666 177 19 3, MacroBlock.mk 141020 24 19 0, MacroBlock.mk 141068 178 19 3
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 139862 141424 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 141424 24 19 0, MacroBlock.mk 141472 177 19 3, MacroBlock.mk 141826 24 19 0, MacroBlock.mk 141874 177 19 3,
  MacroBlock.mk 142228 24 19 0, MacroBlock.mk 142276 177 19 3, MacroBlock.mk 142630 24 19 0, MacroBlock.mk 142678 177 19 3
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 141424 143032 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 143032 24 18 0, MacroBlock.mk 143080 177 18 3, MacroBlock.mk 143434 24 18 0, MacroBlock.mk 143482 177 18 3,
  MacroBlock.mk 143836 24 18 0, MacroBlock.mk 143884 177 18 3, MacroBlock.mk 144238 24 18 0, MacroBlock.mk 144286 177 19 3
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 143032 144640 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 144640 24 19 0, MacroBlock.mk 144688 177 19 3, MacroBlock.mk 145042 24 19 0, MacroBlock.mk 145090 177 19 3,
  MacroBlock.mk 145444 24 19 0, MacroBlock.mk 145492 177 20 3, MacroBlock.mk 145846 24 21 1
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 144640 145894 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 145894 177 21 3, MacroBlock.mk 146248 24 20 0, MacroBlock.mk 146296 177 21 4, MacroBlock.mk 146650 24 22 2,
  MacroBlock.mk 146698 177 22 4, MacroBlock.mk 147052 24 21 0
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 145894 147100 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 147100 177 21 4, MacroBlock.mk 147454 24 22 0, MacroBlock.mk 147502 178 22 3, MacroBlock.mk 147858 24 21 0,
  MacroBlock.mk 147906 177 21 3
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 147100 148260 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 148260 24 20 0, MacroBlock.mk 148308 177 20 3, MacroBlock.mk 148662 24 20 0, MacroBlock.mk 148710 177 20 3,
  MacroBlock.mk 149064 24 20 0, MacroBlock.mk 149112 177 20 3
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 148260 149466 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 149466 24 21 0, MacroBlock.mk 149514 177 20 4, MacroBlock.mk 149868 24 20 0, MacroBlock.mk 149916 177 20 4,
  MacroBlock.mk 150270 24 21 1, MacroBlock.mk 150318 177 21 4
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 149466 150672 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 150672 24 21 0, MacroBlock.mk 150720 177 21 4, MacroBlock.mk 151074 24 23 1, MacroBlock.mk 151122 177 23 4,
  MacroBlock.mk 151476 24 22 1
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 150672 151524 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 151524 177 22 4, MacroBlock.mk 151878 24 22 0, MacroBlock.mk 151926 177 21 4, MacroBlock.mk 152280 24 22 0,
  MacroBlock.mk 152328 177 21 4
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 151524 152682 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 152682 24 21 0, MacroBlock.mk 152730 177 21 4, MacroBlock.mk 153084 24 22 0, MacroBlock.mk 153132 177 21 4,
  MacroBlock.mk 153486 24 22 0
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 152682 153534 exitSegmentBlocks = true := by
  decide +kernel


end CertificateUpperMidCoreBandInternal

open CertificateUpperMidCoreBandInternal
def upperMidCoreBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem upperMidCoreBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 133830 153534 upperMidCoreBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
