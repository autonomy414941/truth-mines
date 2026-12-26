module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[235118 / 64, 278548 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateHighLowerBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 235118 24 18 0, MacroBlock.mk 235166 177 17 3, MacroBlock.mk 235520 24 17 0, MacroBlock.mk 235568 177 17 4,
  MacroBlock.mk 235922 24 18 0, MacroBlock.mk 235970 177 17 4, MacroBlock.mk 236324 24 18 0, MacroBlock.mk 236372 177 17 4,
  MacroBlock.mk 236726 24 17 0, MacroBlock.mk 236774 177 17 3, MacroBlock.mk 237128 24 17 0
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 235118 237176 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 237176 177 17 3, MacroBlock.mk 237530 24 17 0, MacroBlock.mk 237578 177 17 2, MacroBlock.mk 237932 24 17 0,
  MacroBlock.mk 237980 177 17 2, MacroBlock.mk 238334 24 17 0, MacroBlock.mk 238382 178 17 2, MacroBlock.mk 238738 24 17 0,
  MacroBlock.mk 238786 177 17 2, MacroBlock.mk 239140 24 17 0
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 237176 239188 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 239188 177 17 3, MacroBlock.mk 239542 24 18 0, MacroBlock.mk 239590 177 17 3, MacroBlock.mk 239944 24 18 0,
  MacroBlock.mk 239992 177 17 4, MacroBlock.mk 240346 24 17 0, MacroBlock.mk 240394 177 17 3, MacroBlock.mk 240748 24 17 0,
  MacroBlock.mk 240796 177 16 6, MacroBlock.mk 241150 24 17 0, MacroBlock.mk 241198 177 17 2
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 239188 241552 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 241552 24 17 0, MacroBlock.mk 241600 177 16 3, MacroBlock.mk 241954 24 17 0, MacroBlock.mk 242002 177 16 3,
  MacroBlock.mk 242356 24 16 0, MacroBlock.mk 242404 177 16 3, MacroBlock.mk 242758 24 16 0, MacroBlock.mk 242806 177 16 3,
  MacroBlock.mk 243160 24 16 0, MacroBlock.mk 243208 177 16 6, MacroBlock.mk 243562 24 17 0, MacroBlock.mk 243610 177 17 2,
  MacroBlock.mk 243964 24 17 0
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 241552 244012 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 244012 177 17 2, MacroBlock.mk 244366 24 17 0, MacroBlock.mk 244414 177 17 2, MacroBlock.mk 244768 24 17 0,
  MacroBlock.mk 244816 178 17 3, MacroBlock.mk 245172 24 17 0, MacroBlock.mk 245220 177 16 3, MacroBlock.mk 245574 24 17 0,
  MacroBlock.mk 245622 177 16 3, MacroBlock.mk 245976 24 16 0, MacroBlock.mk 246024 177 16 2, MacroBlock.mk 246378 24 15 0
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 244012 246426 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 246426 177 15 3, MacroBlock.mk 246780 24 15 0, MacroBlock.mk 246828 177 15 4, MacroBlock.mk 247182 24 16 0,
  MacroBlock.mk 247230 177 16 3, MacroBlock.mk 247584 24 16 0, MacroBlock.mk 247632 177 16 3, MacroBlock.mk 247986 24 15 0,
  MacroBlock.mk 248034 177 15 3, MacroBlock.mk 248388 24 15 0, MacroBlock.mk 248436 177 15 3, MacroBlock.mk 248790 24 15 0,
  MacroBlock.mk 248838 177 15 3, MacroBlock.mk 249192 24 16 0, MacroBlock.mk 249240 177 16 2
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 246426 249594 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 249594 24 15 0, MacroBlock.mk 249642 177 15 3, MacroBlock.mk 249996 24 15 0, MacroBlock.mk 250044 177 15 3,
  MacroBlock.mk 250398 24 15 0, MacroBlock.mk 250446 177 15 3, MacroBlock.mk 250800 24 15 0, MacroBlock.mk 250848 177 15 3,
  MacroBlock.mk 251202 24 16 0, MacroBlock.mk 251250 178 16 3, MacroBlock.mk 251606 24 16 0, MacroBlock.mk 251654 177 16 3,
  MacroBlock.mk 252008 24 16 0, MacroBlock.mk 252056 177 16 3, MacroBlock.mk 252410 24 16 0, MacroBlock.mk 252458 177 15 4
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 249594 252812 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 252812 24 15 0, MacroBlock.mk 252860 177 15 3, MacroBlock.mk 253214 24 15 0, MacroBlock.mk 253262 177 15 3,
  MacroBlock.mk 253616 24 15 0, MacroBlock.mk 253664 177 16 2, MacroBlock.mk 254018 24 16 0, MacroBlock.mk 254066 177 16 2,
  MacroBlock.mk 254420 24 16 0, MacroBlock.mk 254468 177 15 4, MacroBlock.mk 254822 24 15 0, MacroBlock.mk 254870 177 16 2,
  MacroBlock.mk 255224 24 16 0, MacroBlock.mk 255272 177 16 3, MacroBlock.mk 255626 24 16 0, MacroBlock.mk 255674 177 17 2
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 252812 256028 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 256028 24 17 0, MacroBlock.mk 256076 177 16 3, MacroBlock.mk 256430 24 17 0, MacroBlock.mk 256478 177 17 2,
  MacroBlock.mk 256832 24 17 0, MacroBlock.mk 256880 177 16 3, MacroBlock.mk 257234 24 16 0, MacroBlock.mk 257282 177 16 3,
  MacroBlock.mk 257636 24 16 0, MacroBlock.mk 257684 177 15 4, MacroBlock.mk 258038 24 16 0, MacroBlock.mk 258086 178 15 3,
  MacroBlock.mk 258442 24 15 3
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 256028 258490 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 258490 177 16 3, MacroBlock.mk 258844 24 16 0, MacroBlock.mk 258892 177 16 3, MacroBlock.mk 259246 24 16 0,
  MacroBlock.mk 259294 177 16 3, MacroBlock.mk 259648 24 16 0, MacroBlock.mk 259696 177 16 3, MacroBlock.mk 260050 24 16 0,
  MacroBlock.mk 260098 177 16 3, MacroBlock.mk 260452 24 16 0, MacroBlock.mk 260500 177 16 3, MacroBlock.mk 260854 24 16 0,
  MacroBlock.mk 260902 177 16 3, MacroBlock.mk 261256 24 16 0
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 258490 261304 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 261304 177 16 3, MacroBlock.mk 261658 24 16 0, MacroBlock.mk 261706 177 16 3, MacroBlock.mk 262060 24 16 0,
  MacroBlock.mk 262108 177 16 3, MacroBlock.mk 262462 24 16 0, MacroBlock.mk 262510 177 16 3, MacroBlock.mk 262864 24 17 0,
  MacroBlock.mk 262912 177 17 2, MacroBlock.mk 263266 24 17 0, MacroBlock.mk 263314 177 17 3, MacroBlock.mk 263668 24 17 0,
  MacroBlock.mk 263716 177 17 3
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 261304 264070 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 264070 24 17 0, MacroBlock.mk 264118 177 17 2, MacroBlock.mk 264472 24 16 0, MacroBlock.mk 264520 178 16 3,
  MacroBlock.mk 264876 24 17 0, MacroBlock.mk 264924 177 16 4, MacroBlock.mk 265278 24 17 0, MacroBlock.mk 265326 177 17 3,
  MacroBlock.mk 265680 24 17 0, MacroBlock.mk 265728 177 17 3, MacroBlock.mk 266082 24 17 0
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 264070 266130 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 266130 177 16 4, MacroBlock.mk 266484 24 16 0, MacroBlock.mk 266532 177 16 3, MacroBlock.mk 266886 24 16 0,
  MacroBlock.mk 266934 177 16 3, MacroBlock.mk 267288 24 16 0, MacroBlock.mk 267336 177 16 3, MacroBlock.mk 267690 24 16 0,
  MacroBlock.mk 267738 177 16 3, MacroBlock.mk 268092 24 16 0, MacroBlock.mk 268140 177 17 3, MacroBlock.mk 268494 24 17 0,
  MacroBlock.mk 268542 177 17 3
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 266130 268896 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 268896 24 16 0, MacroBlock.mk 268944 177 16 3, MacroBlock.mk 269298 24 16 0, MacroBlock.mk 269346 177 16 3,
  MacroBlock.mk 269700 24 16 0, MacroBlock.mk 269748 177 16 3, MacroBlock.mk 270102 24 16 0, MacroBlock.mk 270150 177 16 3,
  MacroBlock.mk 270504 24 16 0, MacroBlock.mk 270552 177 16 3, MacroBlock.mk 270906 24 15 0, MacroBlock.mk 270954 178 16 3,
  MacroBlock.mk 271310 24 16 0, MacroBlock.mk 271358 177 16 3, MacroBlock.mk 271712 24 15 0
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 268896 271760 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 271760 177 15 3, MacroBlock.mk 272114 24 15 0, MacroBlock.mk 272162 177 15 3, MacroBlock.mk 272516 24 15 0,
  MacroBlock.mk 272564 177 15 3, MacroBlock.mk 272918 24 15 0, MacroBlock.mk 272966 177 16 3, MacroBlock.mk 273320 24 16 0,
  MacroBlock.mk 273368 177 15 4, MacroBlock.mk 273722 24 15 0, MacroBlock.mk 273770 177 15 3, MacroBlock.mk 274124 24 15 0,
  MacroBlock.mk 274172 177 15 2, MacroBlock.mk 274526 24 15 0, MacroBlock.mk 274574 177 15 3, MacroBlock.mk 274928 24 16 0
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 271760 274976 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 274976 177 15 3, MacroBlock.mk 275330 24 15 0, MacroBlock.mk 275378 177 15 2, MacroBlock.mk 275732 24 15 0,
  MacroBlock.mk 275780 177 15 3, MacroBlock.mk 276134 24 15 0, MacroBlock.mk 276182 177 15 3, MacroBlock.mk 276536 24 15 0,
  MacroBlock.mk 276584 177 15 3, MacroBlock.mk 276938 24 15 0, MacroBlock.mk 276986 177 15 2, MacroBlock.mk 277340 24 14 0,
  MacroBlock.mk 277388 178 15 2, MacroBlock.mk 277744 24 15 0, MacroBlock.mk 277792 177 15 2, MacroBlock.mk 278146 24 15 0,
  MacroBlock.mk 278194 177 15 2
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 274976 278548 exitSegmentBlocks = true := by
  decide +kernel


end CertificateHighLowerBandInternal

open CertificateHighLowerBandInternal
def highLowerBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem highLowerBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 235118 278548 highLowerBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
