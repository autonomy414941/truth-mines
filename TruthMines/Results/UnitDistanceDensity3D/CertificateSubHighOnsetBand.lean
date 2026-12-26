module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[173238 / 64, 195758 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateSubHighOnsetBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 173238 177 21 4, MacroBlock.mk 173592 24 21 0, MacroBlock.mk 173640 178 21 3, MacroBlock.mk 173996 24 20 0,
  MacroBlock.mk 174044 177 21 3, MacroBlock.mk 174398 24 21 0
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 173238 174446 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 174446 177 21 3, MacroBlock.mk 174800 24 21 1, MacroBlock.mk 174848 177 23 4, MacroBlock.mk 175202 24 25 4,
  MacroBlock.mk 175250 177 22 4
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 174446 175604 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 175604 24 22 0, MacroBlock.mk 175652 177 21 4, MacroBlock.mk 176006 24 22 0, MacroBlock.mk 176054 177 21 4,
  MacroBlock.mk 176408 24 21 0
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 175604 176456 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 176456 177 20 5, MacroBlock.mk 176810 24 20 0, MacroBlock.mk 176858 177 21 3, MacroBlock.mk 177212 24 21 0,
  MacroBlock.mk 177260 177 20 4, MacroBlock.mk 177614 24 21 0
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 176456 177662 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 177662 177 21 4, MacroBlock.mk 178016 24 22 0, MacroBlock.mk 178064 177 21 3, MacroBlock.mk 178418 24 21 0,
  MacroBlock.mk 178466 177 21 4
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 177662 178820 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 178820 24 22 0, MacroBlock.mk 178868 177 23 4, MacroBlock.mk 179222 24 23 2, MacroBlock.mk 179270 177 22 4,
  MacroBlock.mk 179624 24 22 0
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 178820 179672 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 179672 177 21 3, MacroBlock.mk 180026 24 21 0, MacroBlock.mk 180074 178 20 3, MacroBlock.mk 180430 24 19 0,
  MacroBlock.mk 180478 177 19 3, MacroBlock.mk 180832 24 19 0
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 179672 180880 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 180880 177 19 3, MacroBlock.mk 181234 24 19 0, MacroBlock.mk 181282 177 19 3, MacroBlock.mk 181636 24 19 1,
  MacroBlock.mk 181684 177 19 3, MacroBlock.mk 182038 24 19 0, MacroBlock.mk 182086 177 20 4
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 180880 182440 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 182440 24 20 2, MacroBlock.mk 182488 177 20 3, MacroBlock.mk 182842 24 21 0, MacroBlock.mk 182890 177 20 4,
  MacroBlock.mk 183244 24 19 0, MacroBlock.mk 183292 177 19 3, MacroBlock.mk 183646 24 18 0
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 182440 183694 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 183694 177 18 3, MacroBlock.mk 184048 24 18 0, MacroBlock.mk 184096 177 18 3, MacroBlock.mk 184450 24 18 0,
  MacroBlock.mk 184498 177 18 3, MacroBlock.mk 184852 24 19 0, MacroBlock.mk 184900 177 18 3, MacroBlock.mk 185254 24 18 0,
  MacroBlock.mk 185302 177 18 3
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 183694 185656 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 185656 24 18 0, MacroBlock.mk 185704 177 18 3, MacroBlock.mk 186058 24 18 0, MacroBlock.mk 186106 177 18 3,
  MacroBlock.mk 186460 24 18 0, MacroBlock.mk 186508 178 18 3, MacroBlock.mk 186864 24 18 0, MacroBlock.mk 186912 177 18 3
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 185656 187266 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 187266 24 18 0, MacroBlock.mk 187314 177 18 3, MacroBlock.mk 187668 24 19 0, MacroBlock.mk 187716 177 18 3,
  MacroBlock.mk 188070 24 18 0, MacroBlock.mk 188118 177 18 3, MacroBlock.mk 188472 24 18 0, MacroBlock.mk 188520 177 18 2,
  MacroBlock.mk 188874 24 18 0
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 187266 188922 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 188922 177 18 3, MacroBlock.mk 189276 24 18 0, MacroBlock.mk 189324 177 18 3, MacroBlock.mk 189678 24 17 0,
  MacroBlock.mk 189726 177 17 3, MacroBlock.mk 190080 24 17 0, MacroBlock.mk 190128 177 17 4, MacroBlock.mk 190482 24 18 0,
  MacroBlock.mk 190530 177 18 3
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 188922 190884 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 190884 24 18 0, MacroBlock.mk 190932 177 19 3, MacroBlock.mk 191286 24 19 0, MacroBlock.mk 191334 177 19 2,
  MacroBlock.mk 191688 24 18 0, MacroBlock.mk 191736 177 19 3, MacroBlock.mk 192090 24 19 0, MacroBlock.mk 192138 177 19 3
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 190884 192492 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 192492 24 20 0, MacroBlock.mk 192540 177 19 3, MacroBlock.mk 192894 24 19 0, MacroBlock.mk 192942 178 18 3,
  MacroBlock.mk 193298 24 18 0, MacroBlock.mk 193346 177 17 3, MacroBlock.mk 193700 24 17 0, MacroBlock.mk 193748 177 17 4
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 192492 194102 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 194102 24 18 0, MacroBlock.mk 194150 177 18 3, MacroBlock.mk 194504 24 18 0, MacroBlock.mk 194552 177 18 3,
  MacroBlock.mk 194906 24 18 0, MacroBlock.mk 194954 177 17 4, MacroBlock.mk 195308 24 18 0, MacroBlock.mk 195356 177 18 2,
  MacroBlock.mk 195710 24 17 0
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 194102 195758 exitSegmentBlocks = true := by
  decide +kernel


end CertificateSubHighOnsetBandInternal

open CertificateSubHighOnsetBandInternal
def subHighOnsetBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem subHighOnsetBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 173238 195758 subHighOnsetBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
