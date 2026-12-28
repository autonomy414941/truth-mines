module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[153534 / 64, 173238 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateUpperMidCrestBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 153534 177 22 3, MacroBlock.mk 153888 24 21 0, MacroBlock.mk 153936 178 22 4, MacroBlock.mk 154292 24 24 2,
  MacroBlock.mk 154340 177 23 4
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 153534 154694 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 154694 24 21 0, MacroBlock.mk 154742 177 20 5, MacroBlock.mk 155096 24 21 0, MacroBlock.mk 155144 177 20 5,
  MacroBlock.mk 155498 24 21 0, MacroBlock.mk 155546 177 21 3
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 154694 155900 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 155900 24 21 0, MacroBlock.mk 155948 177 22 3, MacroBlock.mk 156302 24 22 0, MacroBlock.mk 156350 177 23 4,
  MacroBlock.mk 156704 24 25 4
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 155900 156752 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 156752 177 23 4, MacroBlock.mk 157106 24 22 0, MacroBlock.mk 157154 177 21 4, MacroBlock.mk 157508 24 20 0,
  MacroBlock.mk 157556 177 19 4
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 156752 157910 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 157910 24 20 0, MacroBlock.mk 157958 177 19 4, MacroBlock.mk 158312 24 19 0, MacroBlock.mk 158360 177 19 3,
  MacroBlock.mk 158714 24 19 0, MacroBlock.mk 158762 177 19 3, MacroBlock.mk 159116 24 18 0
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 157910 159164 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 159164 177 18 3, MacroBlock.mk 159518 24 18 0, MacroBlock.mk 159566 177 18 3, MacroBlock.mk 159920 24 18 0,
  MacroBlock.mk 159968 177 18 3, MacroBlock.mk 160322 24 18 0, MacroBlock.mk 160370 178 19 3, MacroBlock.mk 160726 24 19 0
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 159164 160774 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 160774 177 19 3, MacroBlock.mk 161128 24 19 0, MacroBlock.mk 161176 177 20 4, MacroBlock.mk 161530 24 21 0,
  MacroBlock.mk 161578 177 21 3, MacroBlock.mk 161932 24 21 0, MacroBlock.mk 161980 177 20 5
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 160774 162334 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 162334 24 19 0, MacroBlock.mk 162382 177 19 3, MacroBlock.mk 162736 24 19 0, MacroBlock.mk 162784 177 18 4,
  MacroBlock.mk 163138 24 18 0, MacroBlock.mk 163186 177 19 3, MacroBlock.mk 163540 24 19 0
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 162334 163588 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 163588 177 19 3, MacroBlock.mk 163942 24 18 0, MacroBlock.mk 163990 177 18 3, MacroBlock.mk 164344 24 18 0,
  MacroBlock.mk 164392 177 18 3, MacroBlock.mk 164746 24 18 0, MacroBlock.mk 164794 177 18 6, MacroBlock.mk 165148 24 19 0
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 163588 165196 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 165196 177 19 4, MacroBlock.mk 165550 24 20 0, MacroBlock.mk 165598 177 20 4, MacroBlock.mk 165952 24 21 0,
  MacroBlock.mk 166000 177 22 3, MacroBlock.mk 166354 24 22 2
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 165196 166402 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 166402 177 23 4, MacroBlock.mk 166756 24 24 2, MacroBlock.mk 166804 177 22 4, MacroBlock.mk 167158 24 22 0,
  MacroBlock.mk 167206 178 21 3
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 166402 167562 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 167562 24 20 0, MacroBlock.mk 167610 177 20 4, MacroBlock.mk 167964 24 21 0, MacroBlock.mk 168012 177 20 4,
  MacroBlock.mk 168366 24 20 0, MacroBlock.mk 168414 177 20 4
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 167562 168768 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 168768 24 21 0, MacroBlock.mk 168816 177 20 4, MacroBlock.mk 169170 24 18 0, MacroBlock.mk 169218 177 18 3,
  MacroBlock.mk 169572 24 18 0, MacroBlock.mk 169620 177 18 3, MacroBlock.mk 169974 24 19 0
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 168768 170022 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 170022 177 19 3, MacroBlock.mk 170376 24 19 0, MacroBlock.mk 170424 177 20 3, MacroBlock.mk 170778 24 20 0,
  MacroBlock.mk 170826 177 20 4, MacroBlock.mk 171180 24 21 0, MacroBlock.mk 171228 177 22 4
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 170022 171582 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 171582 24 25 4, MacroBlock.mk 171630 177 23 4, MacroBlock.mk 171984 24 21 0, MacroBlock.mk 172032 177 21 3
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 171582 172386 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 172386 24 21 0, MacroBlock.mk 172434 177 21 3, MacroBlock.mk 172788 24 22 0, MacroBlock.mk 172836 177 22 3,
  MacroBlock.mk 173190 24 22 2
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 172386 173238 exitSegmentBlocks = true := by
  decide +kernel


end CertificateUpperMidCrestBandInternal

open CertificateUpperMidCrestBandInternal
def upperMidCrestBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem upperMidCrestBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 153534 173238 upperMidCrestBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
