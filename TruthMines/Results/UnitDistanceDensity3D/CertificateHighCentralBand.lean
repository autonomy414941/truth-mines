module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[278548 / 64, 372242 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateHighCentralBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 278548 24 14 0, MacroBlock.mk 278596 177 14 2, MacroBlock.mk 278950 24 14 0, MacroBlock.mk 278998 177 13 3,
  MacroBlock.mk 279352 24 13 0, MacroBlock.mk 279400 177 14 2, MacroBlock.mk 279754 24 14 0, MacroBlock.mk 279802 177 14 2,
  MacroBlock.mk 280156 24 14 0, MacroBlock.mk 280204 177 14 2, MacroBlock.mk 280558 24 14 0, MacroBlock.mk 280606 177 14 2,
  MacroBlock.mk 280960 24 14 0, MacroBlock.mk 281008 177 13 2, MacroBlock.mk 281362 24 13 0, MacroBlock.mk 281410 177 13 2,
  MacroBlock.mk 281764 24 13 0, MacroBlock.mk 281812 177 13 2, MacroBlock.mk 282166 24 13 0, MacroBlock.mk 282214 177 13 3,
  MacroBlock.mk 282568 24 13 0, MacroBlock.mk 282616 177 13 3, MacroBlock.mk 282970 24 13 0, MacroBlock.mk 283018 177 13 3,
  MacroBlock.mk 283372 24 13 0
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 278548 283420 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 283420 177 13 3, MacroBlock.mk 283774 24 13 0, MacroBlock.mk 283822 178 13 3, MacroBlock.mk 284178 24 13 0,
  MacroBlock.mk 284226 177 13 3, MacroBlock.mk 284580 24 14 0, MacroBlock.mk 284628 177 13 3, MacroBlock.mk 284982 24 13 0,
  MacroBlock.mk 285030 177 13 3, MacroBlock.mk 285384 24 13 0, MacroBlock.mk 285432 177 13 2, MacroBlock.mk 285786 24 13 0,
  MacroBlock.mk 285834 177 13 2, MacroBlock.mk 286188 24 13 0, MacroBlock.mk 286236 177 13 2, MacroBlock.mk 286590 24 13 0,
  MacroBlock.mk 286638 177 13 3, MacroBlock.mk 286992 24 14 0, MacroBlock.mk 287040 177 14 2, MacroBlock.mk 287394 24 14 0,
  MacroBlock.mk 287442 177 14 2, MacroBlock.mk 287796 24 13 0, MacroBlock.mk 287844 177 13 2, MacroBlock.mk 288198 24 13 0,
  MacroBlock.mk 288246 177 13 2, MacroBlock.mk 288600 24 13 0
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 283420 288648 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 288648 177 13 2, MacroBlock.mk 289002 24 13 0, MacroBlock.mk 289050 177 13 3, MacroBlock.mk 289404 24 13 0,
  MacroBlock.mk 289452 177 14 2, MacroBlock.mk 289806 24 14 0, MacroBlock.mk 289854 177 14 2, MacroBlock.mk 290208 24 13 0,
  MacroBlock.mk 290256 178 14 2, MacroBlock.mk 290612 24 14 0, MacroBlock.mk 290660 177 13 3, MacroBlock.mk 291014 24 13 0,
  MacroBlock.mk 291062 177 14 2, MacroBlock.mk 291416 24 14 0, MacroBlock.mk 291464 177 14 2, MacroBlock.mk 291818 24 14 0,
  MacroBlock.mk 291866 177 14 2, MacroBlock.mk 292220 24 14 0, MacroBlock.mk 292268 177 14 2, MacroBlock.mk 292622 24 14 0,
  MacroBlock.mk 292670 177 13 3, MacroBlock.mk 293024 24 13 0, MacroBlock.mk 293072 177 13 2, MacroBlock.mk 293426 24 13 0
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 288648 293474 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 293474 177 13 3, MacroBlock.mk 293828 24 13 0, MacroBlock.mk 293876 177 13 3, MacroBlock.mk 294230 24 13 0,
  MacroBlock.mk 294278 177 13 3, MacroBlock.mk 294632 24 13 0, MacroBlock.mk 294680 177 13 3, MacroBlock.mk 295034 24 13 0,
  MacroBlock.mk 295082 177 13 3, MacroBlock.mk 295436 24 13 0, MacroBlock.mk 295484 177 14 2, MacroBlock.mk 295838 24 14 0,
  MacroBlock.mk 295886 177 14 2, MacroBlock.mk 296240 24 14 0, MacroBlock.mk 296288 177 14 2, MacroBlock.mk 296642 24 14 0,
  MacroBlock.mk 296690 178 14 2, MacroBlock.mk 297046 24 15 0, MacroBlock.mk 297094 177 14 2, MacroBlock.mk 297448 24 14 0,
  MacroBlock.mk 297496 177 14 2, MacroBlock.mk 297850 24 13 0, MacroBlock.mk 297898 177 13 3
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 293474 298252 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 298252 24 13 0, MacroBlock.mk 298300 177 13 2, MacroBlock.mk 298654 24 13 0, MacroBlock.mk 298702 177 13 2,
  MacroBlock.mk 299056 24 14 0, MacroBlock.mk 299104 177 14 2, MacroBlock.mk 299458 24 13 0, MacroBlock.mk 299506 177 13 2,
  MacroBlock.mk 299860 24 13 0, MacroBlock.mk 299908 177 13 2, MacroBlock.mk 300262 24 12 0, MacroBlock.mk 300310 177 12 3,
  MacroBlock.mk 300664 24 13 0, MacroBlock.mk 300712 177 13 2, MacroBlock.mk 301066 24 13 0, MacroBlock.mk 301114 177 13 2,
  MacroBlock.mk 301468 24 13 0, MacroBlock.mk 301516 177 13 2, MacroBlock.mk 301870 24 14 0, MacroBlock.mk 301918 177 13 3,
  MacroBlock.mk 302272 24 13 0, MacroBlock.mk 302320 177 13 3, MacroBlock.mk 302674 24 14 0, MacroBlock.mk 302722 177 13 3,
  MacroBlock.mk 303076 24 13 0, MacroBlock.mk 303124 177 13 3, MacroBlock.mk 303478 24 13 0, MacroBlock.mk 303526 178 13 3
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 298252 303882 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 303882 24 13 0, MacroBlock.mk 303930 177 13 3, MacroBlock.mk 304284 24 13 0, MacroBlock.mk 304332 177 13 2,
  MacroBlock.mk 304686 24 13 0, MacroBlock.mk 304734 177 13 2, MacroBlock.mk 305088 24 13 0, MacroBlock.mk 305136 177 13 2,
  MacroBlock.mk 305490 24 13 0, MacroBlock.mk 305538 177 13 2, MacroBlock.mk 305892 24 13 0, MacroBlock.mk 305940 177 13 2,
  MacroBlock.mk 306294 24 13 0, MacroBlock.mk 306342 177 13 2, MacroBlock.mk 306696 24 13 0, MacroBlock.mk 306744 177 13 2,
  MacroBlock.mk 307098 24 13 0, MacroBlock.mk 307146 177 13 2, MacroBlock.mk 307500 24 13 0, MacroBlock.mk 307548 177 13 3,
  MacroBlock.mk 307902 24 13 0, MacroBlock.mk 307950 177 14 2, MacroBlock.mk 308304 24 14 0, MacroBlock.mk 308352 177 14 2,
  MacroBlock.mk 308706 24 14 0, MacroBlock.mk 308754 177 14 2
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 303882 309108 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 309108 24 14 0, MacroBlock.mk 309156 177 14 2, MacroBlock.mk 309510 24 13 0, MacroBlock.mk 309558 177 13 3,
  MacroBlock.mk 309912 24 13 0, MacroBlock.mk 309960 178 13 2, MacroBlock.mk 310316 24 13 0, MacroBlock.mk 310364 177 13 2,
  MacroBlock.mk 310718 24 13 0, MacroBlock.mk 310766 177 13 2, MacroBlock.mk 311120 24 13 0, MacroBlock.mk 311168 177 12 5,
  MacroBlock.mk 311522 24 13 0, MacroBlock.mk 311570 177 13 2, MacroBlock.mk 311924 24 13 0, MacroBlock.mk 311972 177 13 2,
  MacroBlock.mk 312326 24 13 0, MacroBlock.mk 312374 177 13 2, MacroBlock.mk 312728 24 13 0, MacroBlock.mk 312776 177 13 2,
  MacroBlock.mk 313130 24 13 0, MacroBlock.mk 313178 177 13 2, MacroBlock.mk 313532 24 13 0, MacroBlock.mk 313580 177 13 2,
  MacroBlock.mk 313934 24 13 0, MacroBlock.mk 313982 177 13 2, MacroBlock.mk 314336 24 13 0
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 309108 314384 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 314384 177 13 2, MacroBlock.mk 314738 24 12 0, MacroBlock.mk 314786 177 12 3, MacroBlock.mk 315140 24 13 0,
  MacroBlock.mk 315188 177 13 2, MacroBlock.mk 315542 24 13 0, MacroBlock.mk 315590 177 13 2, MacroBlock.mk 315944 24 13 0,
  MacroBlock.mk 315992 177 13 2, MacroBlock.mk 316346 24 13 0, MacroBlock.mk 316394 178 13 2, MacroBlock.mk 316750 24 13 0,
  MacroBlock.mk 316798 177 13 2, MacroBlock.mk 317152 24 13 0, MacroBlock.mk 317200 177 13 2, MacroBlock.mk 317554 24 13 0,
  MacroBlock.mk 317602 177 13 2, MacroBlock.mk 317956 24 13 0, MacroBlock.mk 318004 177 13 2, MacroBlock.mk 318358 24 13 0,
  MacroBlock.mk 318406 177 13 2, MacroBlock.mk 318760 24 13 0, MacroBlock.mk 318808 177 13 2, MacroBlock.mk 319162 24 12 3,
  MacroBlock.mk 319210 177 12 3, MacroBlock.mk 319564 24 12 0, MacroBlock.mk 319612 177 12 3, MacroBlock.mk 319966 24 12 0,
  MacroBlock.mk 320014 177 12 3, MacroBlock.mk 320368 24 12 0
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 314384 320416 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 320416 177 12 3, MacroBlock.mk 320770 24 12 0, MacroBlock.mk 320818 177 12 2, MacroBlock.mk 321172 24 12 0,
  MacroBlock.mk 321220 177 12 2, MacroBlock.mk 321574 24 12 0, MacroBlock.mk 321622 177 12 3, MacroBlock.mk 321976 24 12 0,
  MacroBlock.mk 322024 177 13 2, MacroBlock.mk 322378 24 13 0, MacroBlock.mk 322426 177 13 2, MacroBlock.mk 322780 24 13 0,
  MacroBlock.mk 322828 178 13 2, MacroBlock.mk 323184 24 13 0, MacroBlock.mk 323232 177 13 2, MacroBlock.mk 323586 24 13 0,
  MacroBlock.mk 323634 177 13 2, MacroBlock.mk 323988 24 13 0, MacroBlock.mk 324036 177 13 2, MacroBlock.mk 324390 24 12 0,
  MacroBlock.mk 324438 177 12 3, MacroBlock.mk 324792 24 12 0, MacroBlock.mk 324840 177 12 3, MacroBlock.mk 325194 24 12 0,
  MacroBlock.mk 325242 177 12 3, MacroBlock.mk 325596 24 12 0, MacroBlock.mk 325644 177 12 3, MacroBlock.mk 325998 24 12 0,
  MacroBlock.mk 326046 177 12 3, MacroBlock.mk 326400 24 12 0, MacroBlock.mk 326448 177 12 3, MacroBlock.mk 326802 24 12 0,
  MacroBlock.mk 326850 177 12 3, MacroBlock.mk 327204 24 13 0, MacroBlock.mk 327252 177 13 2
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 320416 327606 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 327606 24 13 0, MacroBlock.mk 327654 177 13 2, MacroBlock.mk 328008 24 13 0, MacroBlock.mk 328056 177 13 2,
  MacroBlock.mk 328410 24 13 0, MacroBlock.mk 328458 177 13 2, MacroBlock.mk 328812 24 13 0, MacroBlock.mk 328860 177 13 2,
  MacroBlock.mk 329214 24 13 0, MacroBlock.mk 329262 178 13 2, MacroBlock.mk 329618 24 13 0, MacroBlock.mk 329666 177 13 2,
  MacroBlock.mk 330020 24 13 0, MacroBlock.mk 330068 177 13 2, MacroBlock.mk 330422 24 13 0, MacroBlock.mk 330470 177 13 2,
  MacroBlock.mk 330824 24 13 0, MacroBlock.mk 330872 177 12 3, MacroBlock.mk 331226 24 13 0, MacroBlock.mk 331274 177 12 3,
  MacroBlock.mk 331628 24 13 0, MacroBlock.mk 331676 177 13 2, MacroBlock.mk 332030 24 13 0, MacroBlock.mk 332078 177 13 2,
  MacroBlock.mk 332432 24 13 0, MacroBlock.mk 332480 177 12 6, MacroBlock.mk 332834 24 13 0, MacroBlock.mk 332882 177 13 2
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 327606 333236 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 333236 24 13 0, MacroBlock.mk 333284 177 13 2, MacroBlock.mk 333638 24 13 0, MacroBlock.mk 333686 177 13 2,
  MacroBlock.mk 334040 24 13 0, MacroBlock.mk 334088 177 13 2, MacroBlock.mk 334442 24 13 0, MacroBlock.mk 334490 177 12 3,
  MacroBlock.mk 334844 24 12 0, MacroBlock.mk 334892 177 12 3, MacroBlock.mk 335246 24 12 0, MacroBlock.mk 335294 177 12 3,
  MacroBlock.mk 335648 24 12 0, MacroBlock.mk 335696 178 12 3, MacroBlock.mk 336052 24 12 0, MacroBlock.mk 336100 177 12 3,
  MacroBlock.mk 336454 24 12 0, MacroBlock.mk 336502 177 13 2, MacroBlock.mk 336856 24 13 0, MacroBlock.mk 336904 177 13 2,
  MacroBlock.mk 337258 24 13 0, MacroBlock.mk 337306 177 13 2, MacroBlock.mk 337660 24 13 0, MacroBlock.mk 337708 177 13 2,
  MacroBlock.mk 338062 24 13 0, MacroBlock.mk 338110 177 13 2, MacroBlock.mk 338464 24 12 0, MacroBlock.mk 338512 177 12 2,
  MacroBlock.mk 338866 24 12 0, MacroBlock.mk 338914 177 11 3, MacroBlock.mk 339268 24 12 0, MacroBlock.mk 339316 177 12 2,
  MacroBlock.mk 339670 24 12 0
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 333236 339718 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 339718 177 12 2, MacroBlock.mk 340072 24 12 0, MacroBlock.mk 340120 177 12 2, MacroBlock.mk 340474 24 12 0,
  MacroBlock.mk 340522 177 12 2, MacroBlock.mk 340876 24 12 0, MacroBlock.mk 340924 177 12 2, MacroBlock.mk 341278 24 13 0,
  MacroBlock.mk 341326 177 12 3, MacroBlock.mk 341680 24 13 0, MacroBlock.mk 341728 177 12 3, MacroBlock.mk 342082 24 13 0,
  MacroBlock.mk 342130 177 12 3, MacroBlock.mk 342484 24 12 0, MacroBlock.mk 342532 178 12 2, MacroBlock.mk 342888 24 11 0,
  MacroBlock.mk 342936 177 11 2, MacroBlock.mk 343290 24 11 0, MacroBlock.mk 343338 177 11 2, MacroBlock.mk 343692 24 11 0,
  MacroBlock.mk 343740 177 11 2, MacroBlock.mk 344094 24 11 0, MacroBlock.mk 344142 177 11 2, MacroBlock.mk 344496 24 11 0,
  MacroBlock.mk 344544 177 11 2, MacroBlock.mk 344898 24 11 0, MacroBlock.mk 344946 177 11 2, MacroBlock.mk 345300 24 11 0,
  MacroBlock.mk 345348 177 11 2, MacroBlock.mk 345702 24 11 0, MacroBlock.mk 345750 177 11 2, MacroBlock.mk 346104 24 12 0,
  MacroBlock.mk 346152 177 12 2, MacroBlock.mk 346506 24 12 0, MacroBlock.mk 346554 177 12 2, MacroBlock.mk 346908 24 12 0,
  MacroBlock.mk 346956 177 12 2, MacroBlock.mk 347310 24 12 0, MacroBlock.mk 347358 177 12 2, MacroBlock.mk 347712 24 12 0,
  MacroBlock.mk 347760 177 12 2, MacroBlock.mk 348114 24 12 0, MacroBlock.mk 348162 177 12 3
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 339718 348516 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 348516 24 12 0, MacroBlock.mk 348564 177 13 2, MacroBlock.mk 348918 24 13 0, MacroBlock.mk 348966 178 13 2,
  MacroBlock.mk 349322 24 13 0, MacroBlock.mk 349370 177 13 2, MacroBlock.mk 349724 24 12 0, MacroBlock.mk 349772 177 12 3,
  MacroBlock.mk 350126 24 12 0, MacroBlock.mk 350174 177 12 3, MacroBlock.mk 350528 24 12 0, MacroBlock.mk 350576 177 13 2,
  MacroBlock.mk 350930 24 13 0, MacroBlock.mk 350978 177 13 2, MacroBlock.mk 351332 24 13 0, MacroBlock.mk 351380 177 13 2,
  MacroBlock.mk 351734 24 13 0, MacroBlock.mk 351782 177 13 2, MacroBlock.mk 352136 24 13 0, MacroBlock.mk 352184 177 13 2,
  MacroBlock.mk 352538 24 13 0, MacroBlock.mk 352586 177 13 2, MacroBlock.mk 352940 24 13 0, MacroBlock.mk 352988 177 13 2,
  MacroBlock.mk 353342 24 13 0, MacroBlock.mk 353390 177 13 2, MacroBlock.mk 353744 24 13 0, MacroBlock.mk 353792 177 13 2,
  MacroBlock.mk 354146 24 13 0
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 348516 354194 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 354194 177 13 2, MacroBlock.mk 354548 24 13 0, MacroBlock.mk 354596 177 13 2, MacroBlock.mk 354950 24 12 0,
  MacroBlock.mk 354998 177 12 3, MacroBlock.mk 355352 24 12 0, MacroBlock.mk 355400 178 12 2, MacroBlock.mk 355756 24 12 0,
  MacroBlock.mk 355804 177 12 3, MacroBlock.mk 356158 24 12 0, MacroBlock.mk 356206 177 12 2, MacroBlock.mk 356560 24 12 0,
  MacroBlock.mk 356608 177 12 2, MacroBlock.mk 356962 24 12 0, MacroBlock.mk 357010 177 12 2, MacroBlock.mk 357364 24 12 0,
  MacroBlock.mk 357412 177 13 2, MacroBlock.mk 357766 24 13 0, MacroBlock.mk 357814 177 13 2, MacroBlock.mk 358168 24 13 0,
  MacroBlock.mk 358216 177 13 2, MacroBlock.mk 358570 24 13 0, MacroBlock.mk 358618 177 13 2, MacroBlock.mk 358972 24 13 0,
  MacroBlock.mk 359020 177 13 2, MacroBlock.mk 359374 24 12 0, MacroBlock.mk 359422 177 12 3, MacroBlock.mk 359776 24 12 0,
  MacroBlock.mk 359824 177 12 2, MacroBlock.mk 360178 24 12 0, MacroBlock.mk 360226 177 12 2, MacroBlock.mk 360580 24 12 0,
  MacroBlock.mk 360628 177 12 3, MacroBlock.mk 360982 24 12 0, MacroBlock.mk 361030 177 12 2
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 354194 361384 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 361384 24 12 0, MacroBlock.mk 361432 177 13 2, MacroBlock.mk 361786 24 13 0, MacroBlock.mk 361834 178 13 2,
  MacroBlock.mk 362190 24 13 0, MacroBlock.mk 362238 177 13 2, MacroBlock.mk 362592 24 13 0, MacroBlock.mk 362640 177 13 2,
  MacroBlock.mk 362994 24 13 0, MacroBlock.mk 363042 177 13 2, MacroBlock.mk 363396 24 13 0, MacroBlock.mk 363444 177 13 2,
  MacroBlock.mk 363798 24 13 0, MacroBlock.mk 363846 177 13 2, MacroBlock.mk 364200 24 13 0, MacroBlock.mk 364248 177 12 3,
  MacroBlock.mk 364602 24 12 0, MacroBlock.mk 364650 177 12 3, MacroBlock.mk 365004 24 12 0, MacroBlock.mk 365052 177 12 3,
  MacroBlock.mk 365406 24 12 0, MacroBlock.mk 365454 177 13 2, MacroBlock.mk 365808 24 13 0, MacroBlock.mk 365856 177 13 2,
  MacroBlock.mk 366210 24 13 0, MacroBlock.mk 366258 177 13 2, MacroBlock.mk 366612 24 13 0, MacroBlock.mk 366660 177 13 2,
  MacroBlock.mk 367014 24 13 0, MacroBlock.mk 367062 177 13 2
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 361384 367416 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 367416 24 13 0, MacroBlock.mk 367464 177 13 2, MacroBlock.mk 367818 24 13 0, MacroBlock.mk 367866 177 14 2,
  MacroBlock.mk 368220 24 14 0, MacroBlock.mk 368268 178 13 3, MacroBlock.mk 368624 24 14 0, MacroBlock.mk 368672 177 13 3,
  MacroBlock.mk 369026 24 13 0, MacroBlock.mk 369074 177 13 2, MacroBlock.mk 369428 24 13 0, MacroBlock.mk 369476 177 13 2,
  MacroBlock.mk 369830 24 13 0, MacroBlock.mk 369878 177 14 2, MacroBlock.mk 370232 24 14 0, MacroBlock.mk 370280 177 14 2,
  MacroBlock.mk 370634 24 14 0, MacroBlock.mk 370682 177 14 2, MacroBlock.mk 371036 24 14 0, MacroBlock.mk 371084 177 13 3,
  MacroBlock.mk 371438 24 13 0, MacroBlock.mk 371486 177 13 3, MacroBlock.mk 371840 24 13 0, MacroBlock.mk 371888 177 14 2
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 367416 372242 exitSegmentBlocks = true := by
  decide +kernel


end CertificateHighCentralBandInternal

open CertificateHighCentralBandInternal
def highCentralBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem highCentralBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 278548 372242 highCentralBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
