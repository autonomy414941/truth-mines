module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[195758 / 64, 235118 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateSubHighCoreBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 195758 177 17 3, MacroBlock.mk 196112 24 17 0, MacroBlock.mk 196160 177 17 3, MacroBlock.mk 196514 24 17 0,
  MacroBlock.mk 196562 177 17 3, MacroBlock.mk 196916 24 17 0, MacroBlock.mk 196964 177 17 3, MacroBlock.mk 197318 24 17 0,
  MacroBlock.mk 197366 177 17 3, MacroBlock.mk 197720 24 17 0, MacroBlock.mk 197768 177 16 4, MacroBlock.mk 198122 24 16 0
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 195758 198170 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 198170 177 16 3, MacroBlock.mk 198524 24 15 0, MacroBlock.mk 198572 177 16 2, MacroBlock.mk 198926 24 16 0,
  MacroBlock.mk 198974 177 17 2, MacroBlock.mk 199328 24 17 0, MacroBlock.mk 199376 178 17 2, MacroBlock.mk 199732 24 16 0,
  MacroBlock.mk 199780 177 17 3, MacroBlock.mk 200134 24 17 0, MacroBlock.mk 200182 177 17 2, MacroBlock.mk 200536 24 17 0
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 198170 200584 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 200584 177 17 2, MacroBlock.mk 200938 24 17 0, MacroBlock.mk 200986 177 17 2, MacroBlock.mk 201340 24 17 0,
  MacroBlock.mk 201388 177 17 2, MacroBlock.mk 201742 24 17 0, MacroBlock.mk 201790 177 16 3, MacroBlock.mk 202144 24 16 0,
  MacroBlock.mk 202192 177 16 3, MacroBlock.mk 202546 24 15 0, MacroBlock.mk 202594 177 15 2, MacroBlock.mk 202948 24 15 0,
  MacroBlock.mk 202996 177 15 2
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 200584 203350 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 203350 24 15 0, MacroBlock.mk 203398 177 15 2, MacroBlock.mk 203752 24 15 0, MacroBlock.mk 203800 177 15 2,
  MacroBlock.mk 204154 24 15 0, MacroBlock.mk 204202 177 15 2, MacroBlock.mk 204556 24 15 0, MacroBlock.mk 204604 177 15 2,
  MacroBlock.mk 204958 24 15 0, MacroBlock.mk 205006 177 15 3, MacroBlock.mk 205360 24 15 0, MacroBlock.mk 205408 177 16 3,
  MacroBlock.mk 205762 24 16 0, MacroBlock.mk 205810 178 15 3, MacroBlock.mk 206166 24 15 0, MacroBlock.mk 206214 177 16 3,
  MacroBlock.mk 206568 24 16 0
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 203350 206616 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 206616 177 16 3, MacroBlock.mk 206970 24 17 0, MacroBlock.mk 207018 177 16 3, MacroBlock.mk 207372 24 16 0,
  MacroBlock.mk 207420 177 16 3, MacroBlock.mk 207774 24 16 0, MacroBlock.mk 207822 177 16 3, MacroBlock.mk 208176 24 16 0,
  MacroBlock.mk 208224 177 16 3, MacroBlock.mk 208578 24 16 0, MacroBlock.mk 208626 177 16 3, MacroBlock.mk 208980 24 16 0,
  MacroBlock.mk 209028 177 16 2, MacroBlock.mk 209382 24 16 0
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 206616 209430 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 209430 177 16 2, MacroBlock.mk 209784 24 16 0, MacroBlock.mk 209832 177 16 2, MacroBlock.mk 210186 24 16 0,
  MacroBlock.mk 210234 177 16 3, MacroBlock.mk 210588 24 17 0, MacroBlock.mk 210636 177 17 2, MacroBlock.mk 210990 24 17 0,
  MacroBlock.mk 211038 177 17 3, MacroBlock.mk 211392 24 17 0, MacroBlock.mk 211440 177 17 3, MacroBlock.mk 211794 24 17 0
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 209430 211842 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 211842 177 17 3, MacroBlock.mk 212196 24 17 0, MacroBlock.mk 212244 177 17 2, MacroBlock.mk 212598 24 16 0,
  MacroBlock.mk 212646 178 16 3, MacroBlock.mk 213002 24 16 0, MacroBlock.mk 213050 177 17 2, MacroBlock.mk 213404 24 17 0,
  MacroBlock.mk 213452 177 17 2, MacroBlock.mk 213806 24 16 0, MacroBlock.mk 213854 177 16 3, MacroBlock.mk 214208 24 16 0,
  MacroBlock.mk 214256 177 16 3
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 211842 214610 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 214610 24 15 0, MacroBlock.mk 214658 177 17 2, MacroBlock.mk 215012 24 17 0, MacroBlock.mk 215060 177 17 2,
  MacroBlock.mk 215414 24 17 0, MacroBlock.mk 215462 177 17 2, MacroBlock.mk 215816 24 17 0, MacroBlock.mk 215864 177 16 4,
  MacroBlock.mk 216218 24 16 0, MacroBlock.mk 216266 177 16 3, MacroBlock.mk 216620 24 16 0, MacroBlock.mk 216668 177 16 4
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 214610 217022 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 217022 24 17 0, MacroBlock.mk 217070 177 16 5, MacroBlock.mk 217424 24 16 0, MacroBlock.mk 217472 177 17 2,
  MacroBlock.mk 217826 24 17 0, MacroBlock.mk 217874 177 17 3, MacroBlock.mk 218228 24 17 0, MacroBlock.mk 218276 177 18 3,
  MacroBlock.mk 218630 24 18 0, MacroBlock.mk 218678 177 18 3, MacroBlock.mk 219032 24 18 0
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 217022 219080 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 219080 178 18 3, MacroBlock.mk 219436 24 18 0, MacroBlock.mk 219484 177 17 3, MacroBlock.mk 219838 24 17 0,
  MacroBlock.mk 219886 177 17 3, MacroBlock.mk 220240 24 17 0, MacroBlock.mk 220288 177 17 2, MacroBlock.mk 220642 24 17 0,
  MacroBlock.mk 220690 177 17 2, MacroBlock.mk 221044 24 17 0
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 219080 221092 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 221092 177 17 2, MacroBlock.mk 221446 24 17 0, MacroBlock.mk 221494 177 17 2, MacroBlock.mk 221848 24 16 0,
  MacroBlock.mk 221896 177 16 3, MacroBlock.mk 222250 24 16 0, MacroBlock.mk 222298 177 17 2, MacroBlock.mk 222652 24 17 0,
  MacroBlock.mk 222700 177 17 2, MacroBlock.mk 223054 24 17 0, MacroBlock.mk 223102 177 17 3, MacroBlock.mk 223456 24 18 0
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 221092 223504 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 223504 177 17 3, MacroBlock.mk 223858 24 17 0, MacroBlock.mk 223906 177 17 2, MacroBlock.mk 224260 24 16 0,
  MacroBlock.mk 224308 177 16 3, MacroBlock.mk 224662 24 16 0, MacroBlock.mk 224710 177 16 3, MacroBlock.mk 225064 24 16 0,
  MacroBlock.mk 225112 177 16 3, MacroBlock.mk 225466 24 16 0, MacroBlock.mk 225514 178 16 3, MacroBlock.mk 225870 24 16 0,
  MacroBlock.mk 225918 177 16 3
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 223504 226272 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 226272 24 16 0, MacroBlock.mk 226320 177 16 3, MacroBlock.mk 226674 24 17 0, MacroBlock.mk 226722 177 16 3,
  MacroBlock.mk 227076 24 16 0, MacroBlock.mk 227124 177 17 2, MacroBlock.mk 227478 24 17 0, MacroBlock.mk 227526 177 17 3,
  MacroBlock.mk 227880 24 17 0, MacroBlock.mk 227928 177 17 3, MacroBlock.mk 228282 24 17 0, MacroBlock.mk 228330 177 17 3
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 226272 228684 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 228684 24 17 0, MacroBlock.mk 228732 177 17 2, MacroBlock.mk 229086 24 16 0, MacroBlock.mk 229134 177 16 3,
  MacroBlock.mk 229488 24 17 0, MacroBlock.mk 229536 177 17 2, MacroBlock.mk 229890 24 17 0, MacroBlock.mk 229938 177 17 2,
  MacroBlock.mk 230292 24 17 0, MacroBlock.mk 230340 177 17 2, MacroBlock.mk 230694 24 17 0
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 228684 230742 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 230742 177 16 3, MacroBlock.mk 231096 24 17 0, MacroBlock.mk 231144 177 17 3, MacroBlock.mk 231498 24 17 0,
  MacroBlock.mk 231546 177 17 3, MacroBlock.mk 231900 24 18 0, MacroBlock.mk 231948 178 17 3, MacroBlock.mk 232304 24 17 0,
  MacroBlock.mk 232352 177 17 3, MacroBlock.mk 232706 24 17 0, MacroBlock.mk 232754 177 17 3
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 230742 233108 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 233108 24 18 0, MacroBlock.mk 233156 177 17 3, MacroBlock.mk 233510 24 17 0, MacroBlock.mk 233558 177 17 3,
  MacroBlock.mk 233912 24 17 0, MacroBlock.mk 233960 177 17 3, MacroBlock.mk 234314 24 17 0, MacroBlock.mk 234362 177 17 4,
  MacroBlock.mk 234716 24 18 0, MacroBlock.mk 234764 177 18 2
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 233108 235118 exitSegmentBlocks = true := by
  decide +kernel


end CertificateSubHighCoreBandInternal

open CertificateSubHighCoreBandInternal
def subHighCoreBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem subHighCoreBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 195758 235118 subHighCoreBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
