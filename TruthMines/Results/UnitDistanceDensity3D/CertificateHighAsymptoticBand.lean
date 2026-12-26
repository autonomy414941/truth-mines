module

public import TruthMines.Results.UnitDistanceDensity3D.CertificateData

/-!
# Certified Frequency-Band Macro-Block Chain (`[372242 / 64, 667648 / 64]`)

Kernel-verified macro-block Taylor positivity certificate on this radial-frequency band.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

namespace CertificateHighAsymptoticBandInternal

def onsetSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 372242 24 14 0, MacroBlock.mk 372290 177 14 2, MacroBlock.mk 372644 24 14 0, MacroBlock.mk 372692 177 14 2,
  MacroBlock.mk 373046 24 14 0, MacroBlock.mk 373094 177 14 2, MacroBlock.mk 373448 24 14 0, MacroBlock.mk 373496 177 14 2,
  MacroBlock.mk 373850 24 14 0, MacroBlock.mk 373898 177 14 2, MacroBlock.mk 374252 24 14 0, MacroBlock.mk 374300 177 14 3,
  MacroBlock.mk 374654 24 14 0, MacroBlock.mk 374702 178 14 3, MacroBlock.mk 375058 24 14 0, MacroBlock.mk 375106 177 14 3,
  MacroBlock.mk 375460 24 14 0, MacroBlock.mk 375508 177 14 3, MacroBlock.mk 375862 24 14 0, MacroBlock.mk 375910 177 14 2,
  MacroBlock.mk 376264 24 14 0, MacroBlock.mk 376312 177 14 2
]

set_option maxRecDepth 200000 in
private theorem onsetSegment_valid : checkBlockChain certHeader certRadii certTiers 372242 376666 onsetSegmentBlocks = true := by
  decide +kernel

def entrySegmentBlocks : List MacroBlock := [
  MacroBlock.mk 376666 24 14 0, MacroBlock.mk 376714 177 14 2, MacroBlock.mk 377068 24 14 0, MacroBlock.mk 377116 177 14 2,
  MacroBlock.mk 377470 24 14 0, MacroBlock.mk 377518 177 14 2, MacroBlock.mk 377872 24 14 0, MacroBlock.mk 377920 177 14 2,
  MacroBlock.mk 378274 24 13 0, MacroBlock.mk 378322 177 13 2, MacroBlock.mk 378676 24 13 0, MacroBlock.mk 378724 177 13 2,
  MacroBlock.mk 379078 24 12 0, MacroBlock.mk 379126 177 13 2, MacroBlock.mk 379480 24 13 0, MacroBlock.mk 379528 177 13 2,
  MacroBlock.mk 379882 24 13 0, MacroBlock.mk 379930 177 13 2, MacroBlock.mk 380284 24 13 0, MacroBlock.mk 380332 177 13 2,
  MacroBlock.mk 380686 24 13 0, MacroBlock.mk 380734 177 13 2, MacroBlock.mk 381088 24 13 0, MacroBlock.mk 381136 178 13 2,
  MacroBlock.mk 381492 24 13 0
]

set_option maxRecDepth 200000 in
private theorem entrySegment_valid : checkBlockChain certHeader certRadii certTiers 376666 381540 entrySegmentBlocks = true := by
  decide +kernel

def lowerOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 381540 177 13 2, MacroBlock.mk 381894 24 13 0, MacroBlock.mk 381942 177 13 2, MacroBlock.mk 382296 24 13 0,
  MacroBlock.mk 382344 177 13 2, MacroBlock.mk 382698 24 12 0, MacroBlock.mk 382746 177 12 3, MacroBlock.mk 383100 24 12 0,
  MacroBlock.mk 383148 177 12 2, MacroBlock.mk 383502 24 11 0, MacroBlock.mk 383550 177 11 3, MacroBlock.mk 383904 24 11 0,
  MacroBlock.mk 383952 177 11 3, MacroBlock.mk 384306 24 11 0, MacroBlock.mk 384354 177 11 3, MacroBlock.mk 384708 24 12 0,
  MacroBlock.mk 384756 177 12 2, MacroBlock.mk 385110 24 12 0, MacroBlock.mk 385158 177 12 2, MacroBlock.mk 385512 24 12 0,
  MacroBlock.mk 385560 177 12 3, MacroBlock.mk 385914 24 12 0, MacroBlock.mk 385962 177 13 2, MacroBlock.mk 386316 24 13 0,
  MacroBlock.mk 386364 177 13 2, MacroBlock.mk 386718 24 13 0, MacroBlock.mk 386766 177 13 2, MacroBlock.mk 387120 24 13 0,
  MacroBlock.mk 387168 177 13 2, MacroBlock.mk 387522 24 13 0, MacroBlock.mk 387570 177 12 3, MacroBlock.mk 387924 24 12 0,
  MacroBlock.mk 387972 178 12 2, MacroBlock.mk 388328 24 12 0, MacroBlock.mk 388376 177 12 2
]

set_option maxRecDepth 200000 in
private theorem lowerOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 381540 388730 lowerOuterSegmentBlocks = true := by
  decide +kernel

def lowerMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 388730 24 11 0, MacroBlock.mk 388778 177 11 2, MacroBlock.mk 389132 24 11 0, MacroBlock.mk 389180 177 11 2,
  MacroBlock.mk 389534 24 11 0, MacroBlock.mk 389582 177 11 3, MacroBlock.mk 389936 24 11 0, MacroBlock.mk 389984 177 12 2,
  MacroBlock.mk 390338 24 12 0, MacroBlock.mk 390386 177 12 2, MacroBlock.mk 390740 24 12 0, MacroBlock.mk 390788 177 12 3,
  MacroBlock.mk 391142 24 12 0, MacroBlock.mk 391190 177 13 2, MacroBlock.mk 391544 24 13 0, MacroBlock.mk 391592 177 13 2,
  MacroBlock.mk 391946 24 13 0, MacroBlock.mk 391994 177 12 3, MacroBlock.mk 392348 24 13 0, MacroBlock.mk 392396 177 12 3,
  MacroBlock.mk 392750 24 12 0, MacroBlock.mk 392798 177 11 3, MacroBlock.mk 393152 24 11 0, MacroBlock.mk 393200 177 11 3,
  MacroBlock.mk 393554 24 11 0, MacroBlock.mk 393602 177 11 2, MacroBlock.mk 393956 24 11 0, MacroBlock.mk 394004 177 12 2,
  MacroBlock.mk 394358 24 12 0, MacroBlock.mk 394406 178 12 2, MacroBlock.mk 394762 24 12 0, MacroBlock.mk 394810 177 12 2,
  MacroBlock.mk 395164 24 12 0, MacroBlock.mk 395212 177 12 2, MacroBlock.mk 395566 24 12 0, MacroBlock.mk 395614 177 12 2,
  MacroBlock.mk 395968 24 12 0, MacroBlock.mk 396016 177 12 3, MacroBlock.mk 396370 24 13 0, MacroBlock.mk 396418 177 13 2
]

set_option maxRecDepth 200000 in
private theorem lowerMidSegment_valid : checkBlockChain certHeader certRadii certTiers 388730 396772 lowerMidSegmentBlocks = true := by
  decide +kernel

def lowerInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 396772 24 13 0, MacroBlock.mk 396820 177 13 2, MacroBlock.mk 397174 24 13 0, MacroBlock.mk 397222 177 13 2,
  MacroBlock.mk 397576 24 12 0, MacroBlock.mk 397624 177 12 2, MacroBlock.mk 397978 24 12 0, MacroBlock.mk 398026 177 12 2,
  MacroBlock.mk 398380 24 12 0, MacroBlock.mk 398428 177 12 2, MacroBlock.mk 398782 24 12 0, MacroBlock.mk 398830 177 12 3,
  MacroBlock.mk 399184 24 12 0, MacroBlock.mk 399232 177 12 2, MacroBlock.mk 399586 24 12 0, MacroBlock.mk 399634 177 12 2,
  MacroBlock.mk 399988 24 12 0, MacroBlock.mk 400036 177 11 4, MacroBlock.mk 400390 24 12 0, MacroBlock.mk 400438 177 12 2,
  MacroBlock.mk 400792 24 12 0, MacroBlock.mk 400840 178 12 3, MacroBlock.mk 401196 24 12 0, MacroBlock.mk 401244 177 13 2,
  MacroBlock.mk 401598 24 13 0, MacroBlock.mk 401646 177 13 2, MacroBlock.mk 402000 24 13 0, MacroBlock.mk 402048 177 13 2,
  MacroBlock.mk 402402 24 13 0, MacroBlock.mk 402450 177 13 2, MacroBlock.mk 402804 24 13 0, MacroBlock.mk 402852 177 12 4,
  MacroBlock.mk 403206 24 12 0, MacroBlock.mk 403254 177 12 3
]

set_option maxRecDepth 200000 in
private theorem lowerInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 396772 403608 lowerInnerSegmentBlocks = true := by
  decide +kernel

def lowerCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 403608 24 12 0, MacroBlock.mk 403656 177 12 2, MacroBlock.mk 404010 24 12 0, MacroBlock.mk 404058 177 12 2,
  MacroBlock.mk 404412 24 12 0, MacroBlock.mk 404460 177 11 3, MacroBlock.mk 404814 24 11 0, MacroBlock.mk 404862 177 11 3,
  MacroBlock.mk 405216 24 11 0, MacroBlock.mk 405264 177 11 3, MacroBlock.mk 405618 24 12 0, MacroBlock.mk 405666 177 12 2,
  MacroBlock.mk 406020 24 12 0, MacroBlock.mk 406068 177 12 3, MacroBlock.mk 406422 24 13 0, MacroBlock.mk 406470 177 12 3,
  MacroBlock.mk 406824 24 12 0, MacroBlock.mk 406872 177 12 3, MacroBlock.mk 407226 24 12 0, MacroBlock.mk 407274 178 12 3,
  MacroBlock.mk 407630 24 12 0, MacroBlock.mk 407678 177 12 2, MacroBlock.mk 408032 24 12 0, MacroBlock.mk 408080 177 11 3,
  MacroBlock.mk 408434 24 11 0, MacroBlock.mk 408482 177 11 2, MacroBlock.mk 408836 24 11 0, MacroBlock.mk 408884 177 11 2,
  MacroBlock.mk 409238 24 11 0, MacroBlock.mk 409286 177 10 3, MacroBlock.mk 409640 24 10 0, MacroBlock.mk 409688 177 10 3,
  MacroBlock.mk 410042 24 10 0, MacroBlock.mk 410090 177 10 3, MacroBlock.mk 410444 24 10 0, MacroBlock.mk 410492 177 10 4,
  MacroBlock.mk 410846 24 11 0, MacroBlock.mk 410894 177 11 2, MacroBlock.mk 411248 24 11 0, MacroBlock.mk 411296 177 11 2,
  MacroBlock.mk 411650 24 11 0, MacroBlock.mk 411698 177 11 2, MacroBlock.mk 412052 24 11 0, MacroBlock.mk 412100 177 11 2,
  MacroBlock.mk 412454 24 11 0, MacroBlock.mk 412502 177 11 2, MacroBlock.mk 412856 24 11 0
]

set_option maxRecDepth 200000 in
private theorem lowerCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 403608 412904 lowerCoreSegmentBlocks = true := by
  decide +kernel

def preMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 412904 177 10 3, MacroBlock.mk 413258 24 10 0, MacroBlock.mk 413306 177 10 3, MacroBlock.mk 413660 24 10 0,
  MacroBlock.mk 413708 178 10 3, MacroBlock.mk 414064 24 10 0, MacroBlock.mk 414112 177 10 3, MacroBlock.mk 414466 24 11 0,
  MacroBlock.mk 414514 177 10 2, MacroBlock.mk 414868 24 11 0, MacroBlock.mk 414916 177 11 2, MacroBlock.mk 415270 24 11 0,
  MacroBlock.mk 415318 177 11 2, MacroBlock.mk 415672 24 11 0, MacroBlock.mk 415720 177 11 2, MacroBlock.mk 416074 24 11 0,
  MacroBlock.mk 416122 177 11 2, MacroBlock.mk 416476 24 11 0, MacroBlock.mk 416524 177 11 2, MacroBlock.mk 416878 24 11 0,
  MacroBlock.mk 416926 177 11 2, MacroBlock.mk 417280 24 11 0, MacroBlock.mk 417328 177 11 2, MacroBlock.mk 417682 24 11 0,
  MacroBlock.mk 417730 177 11 2, MacroBlock.mk 418084 24 11 0, MacroBlock.mk 418132 177 11 2, MacroBlock.mk 418486 24 11 0,
  MacroBlock.mk 418534 177 10 3, MacroBlock.mk 418888 24 10 0, MacroBlock.mk 418936 177 10 3, MacroBlock.mk 419290 24 10 0,
  MacroBlock.mk 419338 177 10 3, MacroBlock.mk 419692 24 10 0, MacroBlock.mk 419740 177 11 2, MacroBlock.mk 420094 24 11 0,
  MacroBlock.mk 420142 178 11 2, MacroBlock.mk 420498 24 11 0, MacroBlock.mk 420546 177 11 2, MacroBlock.mk 420900 24 11 0,
  MacroBlock.mk 420948 177 11 2, MacroBlock.mk 421302 24 11 0, MacroBlock.mk 421350 177 11 2, MacroBlock.mk 421704 24 11 0,
  MacroBlock.mk 421752 177 11 2, MacroBlock.mk 422106 24 11 0, MacroBlock.mk 422154 177 11 2, MacroBlock.mk 422508 24 11 0,
  MacroBlock.mk 422556 177 11 2, MacroBlock.mk 422910 24 11 0, MacroBlock.mk 422958 177 10 5, MacroBlock.mk 423312 24 11 0,
  MacroBlock.mk 423360 177 10 3, MacroBlock.mk 423714 24 10 0, MacroBlock.mk 423762 177 10 3, MacroBlock.mk 424116 24 10 0,
  MacroBlock.mk 424164 177 11 2
]

set_option maxRecDepth 200000 in
private theorem preMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 412904 424518 preMedianSegmentBlocks = true := by
  decide +kernel

def lowerMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 424518 24 11 0, MacroBlock.mk 424566 177 11 2, MacroBlock.mk 424920 24 11 0, MacroBlock.mk 424968 177 11 2,
  MacroBlock.mk 425322 24 11 0, MacroBlock.mk 425370 177 11 2, MacroBlock.mk 425724 24 11 0, MacroBlock.mk 425772 177 11 2,
  MacroBlock.mk 426126 24 11 0, MacroBlock.mk 426174 177 11 2, MacroBlock.mk 426528 24 11 0, MacroBlock.mk 426576 178 11 2,
  MacroBlock.mk 426932 24 11 0, MacroBlock.mk 426980 177 11 2, MacroBlock.mk 427334 24 11 0, MacroBlock.mk 427382 177 11 2,
  MacroBlock.mk 427736 24 11 0, MacroBlock.mk 427784 177 11 2, MacroBlock.mk 428138 24 11 0, MacroBlock.mk 428186 177 10 4,
  MacroBlock.mk 428540 24 10 0, MacroBlock.mk 428588 177 10 3, MacroBlock.mk 428942 24 10 0, MacroBlock.mk 428990 177 10 2,
  MacroBlock.mk 429344 24 10 0, MacroBlock.mk 429392 177 10 3, MacroBlock.mk 429746 24 10 0, MacroBlock.mk 429794 177 11 2,
  MacroBlock.mk 430148 24 11 0, MacroBlock.mk 430196 177 11 2, MacroBlock.mk 430550 24 11 0, MacroBlock.mk 430598 177 11 2,
  MacroBlock.mk 430952 24 11 0, MacroBlock.mk 431000 177 11 2, MacroBlock.mk 431354 24 12 0, MacroBlock.mk 431402 177 12 2,
  MacroBlock.mk 431756 24 12 0, MacroBlock.mk 431804 177 12 2, MacroBlock.mk 432158 24 12 0, MacroBlock.mk 432206 177 12 2,
  MacroBlock.mk 432560 24 11 0, MacroBlock.mk 432608 177 11 2, MacroBlock.mk 432962 24 11 0, MacroBlock.mk 433010 177 11 2,
  MacroBlock.mk 433364 24 11 0, MacroBlock.mk 433412 178 11 2, MacroBlock.mk 433768 24 11 0, MacroBlock.mk 433816 177 10 2,
  MacroBlock.mk 434170 24 10 0, MacroBlock.mk 434218 177 11 2, MacroBlock.mk 434572 24 11 0, MacroBlock.mk 434620 177 11 2
]

set_option maxRecDepth 200000 in
private theorem lowerMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 424518 434974 lowerMedianSegmentBlocks = true := by
  decide +kernel

def upperMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 434974 24 11 0, MacroBlock.mk 435022 177 11 2, MacroBlock.mk 435376 24 11 0, MacroBlock.mk 435424 177 11 2,
  MacroBlock.mk 435778 24 11 0, MacroBlock.mk 435826 177 11 2, MacroBlock.mk 436180 24 11 0, MacroBlock.mk 436228 177 11 2,
  MacroBlock.mk 436582 24 11 0, MacroBlock.mk 436630 177 11 2, MacroBlock.mk 436984 24 11 0, MacroBlock.mk 437032 177 11 2,
  MacroBlock.mk 437386 24 11 0, MacroBlock.mk 437434 177 10 3, MacroBlock.mk 437788 24 10 0, MacroBlock.mk 437836 177 10 2,
  MacroBlock.mk 438190 24 10 0, MacroBlock.mk 438238 177 10 2, MacroBlock.mk 438592 24 10 0, MacroBlock.mk 438640 177 10 2,
  MacroBlock.mk 438994 24 10 0, MacroBlock.mk 439042 177 10 2, MacroBlock.mk 439396 24 10 0, MacroBlock.mk 439444 177 9 3,
  MacroBlock.mk 439798 24 9 0, MacroBlock.mk 439846 178 10 2, MacroBlock.mk 440202 24 10 0, MacroBlock.mk 440250 177 10 2,
  MacroBlock.mk 440604 24 10 0, MacroBlock.mk 440652 177 10 2, MacroBlock.mk 441006 24 10 0, MacroBlock.mk 441054 177 9 6,
  MacroBlock.mk 441408 24 10 0, MacroBlock.mk 441456 177 10 2, MacroBlock.mk 441810 24 10 0, MacroBlock.mk 441858 177 10 2,
  MacroBlock.mk 442212 24 10 0, MacroBlock.mk 442260 177 10 2, MacroBlock.mk 442614 24 10 0, MacroBlock.mk 442662 177 9 5,
  MacroBlock.mk 443016 24 10 0, MacroBlock.mk 443064 177 9 5, MacroBlock.mk 443418 24 10 0, MacroBlock.mk 443466 177 9 4,
  MacroBlock.mk 443820 24 10 0, MacroBlock.mk 443868 177 9 4, MacroBlock.mk 444222 24 10 0, MacroBlock.mk 444270 177 10 2,
  MacroBlock.mk 444624 24 10 0, MacroBlock.mk 444672 177 10 2, MacroBlock.mk 445026 24 11 0, MacroBlock.mk 445074 177 11 2,
  MacroBlock.mk 445428 24 11 0, MacroBlock.mk 445476 177 11 2, MacroBlock.mk 445830 24 11 0, MacroBlock.mk 445878 177 11 2,
  MacroBlock.mk 446232 24 11 0, MacroBlock.mk 446280 178 10 3, MacroBlock.mk 446636 24 11 0, MacroBlock.mk 446684 177 10 3,
  MacroBlock.mk 447038 24 10 0, MacroBlock.mk 447086 177 10 3, MacroBlock.mk 447440 24 10 0, MacroBlock.mk 447488 177 10 3,
  MacroBlock.mk 447842 24 10 0
]

set_option maxRecDepth 200000 in
private theorem upperMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 434974 447890 upperMedianSegmentBlocks = true := by
  decide +kernel

def postMedianSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 447890 177 10 3, MacroBlock.mk 448244 24 10 0, MacroBlock.mk 448292 177 10 3, MacroBlock.mk 448646 24 10 0,
  MacroBlock.mk 448694 177 10 3, MacroBlock.mk 449048 24 11 0, MacroBlock.mk 449096 177 10 4, MacroBlock.mk 449450 24 11 0,
  MacroBlock.mk 449498 177 10 4, MacroBlock.mk 449852 24 11 0, MacroBlock.mk 449900 177 11 2, MacroBlock.mk 450254 24 11 0,
  MacroBlock.mk 450302 177 11 2, MacroBlock.mk 450656 24 11 0, MacroBlock.mk 450704 177 11 2, MacroBlock.mk 451058 24 11 0,
  MacroBlock.mk 451106 177 11 2, MacroBlock.mk 451460 24 11 0, MacroBlock.mk 451508 177 11 2, MacroBlock.mk 451862 24 11 0,
  MacroBlock.mk 451910 177 11 2, MacroBlock.mk 452264 24 11 0, MacroBlock.mk 452312 177 11 2, MacroBlock.mk 452666 24 11 0,
  MacroBlock.mk 452714 178 11 2, MacroBlock.mk 453070 24 11 0, MacroBlock.mk 453118 177 11 2, MacroBlock.mk 453472 24 11 0,
  MacroBlock.mk 453520 177 11 2, MacroBlock.mk 453874 24 11 0, MacroBlock.mk 453922 177 11 2, MacroBlock.mk 454276 24 11 0,
  MacroBlock.mk 454324 177 11 2, MacroBlock.mk 454678 24 11 0, MacroBlock.mk 454726 177 11 2, MacroBlock.mk 455080 24 11 0,
  MacroBlock.mk 455128 177 10 4, MacroBlock.mk 455482 24 11 0, MacroBlock.mk 455530 177 11 2, MacroBlock.mk 455884 24 11 0,
  MacroBlock.mk 455932 177 11 2, MacroBlock.mk 456286 24 11 0, MacroBlock.mk 456334 177 11 2, MacroBlock.mk 456688 24 11 0,
  MacroBlock.mk 456736 177 11 2, MacroBlock.mk 457090 24 11 0, MacroBlock.mk 457138 177 11 2, MacroBlock.mk 457492 24 11 0,
  MacroBlock.mk 457540 177 11 2, MacroBlock.mk 457894 24 11 0, MacroBlock.mk 457942 177 11 2, MacroBlock.mk 458296 24 10 0,
  MacroBlock.mk 458344 177 10 2, MacroBlock.mk 458698 24 11 0
]

set_option maxRecDepth 200000 in
private theorem postMedianSegment_valid : checkBlockChain certHeader certRadii certTiers 447890 458746 postMedianSegmentBlocks = true := by
  decide +kernel

def upperCoreSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 458746 177 10 2, MacroBlock.mk 459100 24 10 0, MacroBlock.mk 459148 178 10 2, MacroBlock.mk 459504 24 10 0,
  MacroBlock.mk 459552 177 10 2, MacroBlock.mk 459906 24 10 0, MacroBlock.mk 459954 177 10 3, MacroBlock.mk 460308 24 10 0,
  MacroBlock.mk 460356 177 10 3, MacroBlock.mk 460710 24 10 0, MacroBlock.mk 460758 177 10 3, MacroBlock.mk 461112 24 10 0,
  MacroBlock.mk 461160 177 9 5, MacroBlock.mk 461514 24 9 0, MacroBlock.mk 461562 177 9 3, MacroBlock.mk 461916 24 9 0,
  MacroBlock.mk 461964 177 9 3, MacroBlock.mk 462318 24 9 0, MacroBlock.mk 462366 177 9 2, MacroBlock.mk 462720 24 9 0,
  MacroBlock.mk 462768 177 9 2, MacroBlock.mk 463122 24 9 0, MacroBlock.mk 463170 177 9 2, MacroBlock.mk 463524 24 9 0,
  MacroBlock.mk 463572 177 9 2, MacroBlock.mk 463926 24 9 0, MacroBlock.mk 463974 177 9 3, MacroBlock.mk 464328 24 9 0,
  MacroBlock.mk 464376 177 9 3, MacroBlock.mk 464730 24 9 0, MacroBlock.mk 464778 177 10 2, MacroBlock.mk 465132 24 10 0,
  MacroBlock.mk 465180 177 10 2, MacroBlock.mk 465534 24 10 0, MacroBlock.mk 465582 178 10 2, MacroBlock.mk 465938 24 10 0,
  MacroBlock.mk 465986 177 10 2, MacroBlock.mk 466340 24 10 0, MacroBlock.mk 466388 177 9 2, MacroBlock.mk 466742 24 9 0,
  MacroBlock.mk 466790 177 9 2, MacroBlock.mk 467144 24 9 0, MacroBlock.mk 467192 177 9 2, MacroBlock.mk 467546 24 9 0,
  MacroBlock.mk 467594 177 9 2, MacroBlock.mk 467948 24 9 0, MacroBlock.mk 467996 177 9 2, MacroBlock.mk 468350 24 9 0,
  MacroBlock.mk 468398 177 9 2, MacroBlock.mk 468752 24 9 0, MacroBlock.mk 468800 177 9 2, MacroBlock.mk 469154 24 9 0,
  MacroBlock.mk 469202 177 9 2, MacroBlock.mk 469556 24 9 0, MacroBlock.mk 469604 177 9 2, MacroBlock.mk 469958 24 9 0,
  MacroBlock.mk 470006 177 9 2, MacroBlock.mk 470360 24 10 0, MacroBlock.mk 470408 177 10 2, MacroBlock.mk 470762 24 10 0,
  MacroBlock.mk 470810 177 10 2, MacroBlock.mk 471164 24 10 0, MacroBlock.mk 471212 177 9 2, MacroBlock.mk 471566 24 10 0,
  MacroBlock.mk 471614 177 10 2, MacroBlock.mk 471968 24 10 0, MacroBlock.mk 472016 178 10 2, MacroBlock.mk 472372 24 9 0,
  MacroBlock.mk 472420 177 9 2, MacroBlock.mk 472774 24 9 0, MacroBlock.mk 472822 177 8 2, MacroBlock.mk 473176 24 8 0,
  MacroBlock.mk 473224 177 8 2, MacroBlock.mk 473578 24 8 0, MacroBlock.mk 473626 177 8 2, MacroBlock.mk 473980 24 8 0,
  MacroBlock.mk 474028 177 8 3, MacroBlock.mk 474382 24 8 0, MacroBlock.mk 474430 177 8 3, MacroBlock.mk 474784 24 8 0,
  MacroBlock.mk 474832 177 9 2, MacroBlock.mk 475186 24 9 0, MacroBlock.mk 475234 177 9 2, MacroBlock.mk 475588 24 9 0,
  MacroBlock.mk 475636 177 9 2
]

set_option maxRecDepth 200000 in
private theorem upperCoreSegment_valid : checkBlockChain certHeader certRadii certTiers 458746 475990 upperCoreSegmentBlocks = true := by
  decide +kernel

def upperInnerSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 475990 24 9 0, MacroBlock.mk 476038 177 8 3, MacroBlock.mk 476392 24 8 0, MacroBlock.mk 476440 177 8 3,
  MacroBlock.mk 476794 24 9 0, MacroBlock.mk 476842 177 9 2, MacroBlock.mk 477196 24 9 0, MacroBlock.mk 477244 177 8 2,
  MacroBlock.mk 477598 24 8 0, MacroBlock.mk 477646 177 7 3, MacroBlock.mk 478000 24 7 0, MacroBlock.mk 478048 177 7 3,
  MacroBlock.mk 478402 24 7 0, MacroBlock.mk 478450 177 7 3, MacroBlock.mk 478804 24 7 0, MacroBlock.mk 478852 178 7 3,
  MacroBlock.mk 479208 24 7 0, MacroBlock.mk 479256 177 8 2, MacroBlock.mk 479610 24 8 0, MacroBlock.mk 479658 177 9 2,
  MacroBlock.mk 480012 24 9 0, MacroBlock.mk 480060 177 9 2, MacroBlock.mk 480414 24 9 0, MacroBlock.mk 480462 177 9 2,
  MacroBlock.mk 480816 24 9 0, MacroBlock.mk 480864 177 9 2, MacroBlock.mk 481218 24 8 0, MacroBlock.mk 481266 177 8 2,
  MacroBlock.mk 481620 24 8 0, MacroBlock.mk 481668 177 7 3, MacroBlock.mk 482022 24 7 0, MacroBlock.mk 482070 177 7 3,
  MacroBlock.mk 482424 24 7 0, MacroBlock.mk 482472 177 7 3, MacroBlock.mk 482826 24 7 0, MacroBlock.mk 482874 177 7 3,
  MacroBlock.mk 483228 24 7 0, MacroBlock.mk 483276 177 7 3, MacroBlock.mk 483630 24 7 0, MacroBlock.mk 483678 177 7 3,
  MacroBlock.mk 484032 24 7 0, MacroBlock.mk 484080 177 7 3, MacroBlock.mk 484434 24 8 0, MacroBlock.mk 484482 177 8 2,
  MacroBlock.mk 484836 24 8 0, MacroBlock.mk 484884 177 8 3, MacroBlock.mk 485238 24 8 0, MacroBlock.mk 485286 178 8 3,
  MacroBlock.mk 485642 24 8 0, MacroBlock.mk 485690 177 8 3, MacroBlock.mk 486044 24 8 0, MacroBlock.mk 486092 177 8 3,
  MacroBlock.mk 486446 24 8 0, MacroBlock.mk 486494 177 8 2, MacroBlock.mk 486848 24 8 0, MacroBlock.mk 486896 177 7 3,
  MacroBlock.mk 487250 24 7 0, MacroBlock.mk 487298 177 7 3, MacroBlock.mk 487652 24 7 0, MacroBlock.mk 487700 177 7 3,
  MacroBlock.mk 488054 24 7 0, MacroBlock.mk 488102 177 7 3, MacroBlock.mk 488456 24 7 0, MacroBlock.mk 488504 177 8 2,
  MacroBlock.mk 488858 24 9 0, MacroBlock.mk 488906 177 8 2, MacroBlock.mk 489260 24 9 0, MacroBlock.mk 489308 177 9 2,
  MacroBlock.mk 489662 24 9 0, MacroBlock.mk 489710 177 8 2, MacroBlock.mk 490064 24 9 0, MacroBlock.mk 490112 177 9 2,
  MacroBlock.mk 490466 24 8 0, MacroBlock.mk 490514 177 8 2, MacroBlock.mk 490868 24 8 0, MacroBlock.mk 490916 177 8 2,
  MacroBlock.mk 491270 24 8 0, MacroBlock.mk 491318 177 8 2, MacroBlock.mk 491672 24 8 0, MacroBlock.mk 491720 178 7 2,
  MacroBlock.mk 492076 24 7 0, MacroBlock.mk 492124 177 7 2, MacroBlock.mk 492478 24 7 0, MacroBlock.mk 492526 177 7 2,
  MacroBlock.mk 492880 24 7 0, MacroBlock.mk 492928 177 7 2, MacroBlock.mk 493282 24 7 0, MacroBlock.mk 493330 177 7 2,
  MacroBlock.mk 493684 24 7 0, MacroBlock.mk 493732 177 7 2, MacroBlock.mk 494086 24 7 0, MacroBlock.mk 494134 177 7 2,
  MacroBlock.mk 494488 24 7 0, MacroBlock.mk 494536 177 7 2, MacroBlock.mk 494890 24 7 0, MacroBlock.mk 494938 177 7 2,
  MacroBlock.mk 495292 24 7 0, MacroBlock.mk 495340 177 7 2, MacroBlock.mk 495694 24 7 0, MacroBlock.mk 495742 177 7 2,
  MacroBlock.mk 496096 24 7 0, MacroBlock.mk 496144 177 6 2, MacroBlock.mk 496498 24 6 0, MacroBlock.mk 496546 177 6 2,
  MacroBlock.mk 496900 24 6 0, MacroBlock.mk 496948 177 5 4, MacroBlock.mk 497302 24 6 0, MacroBlock.mk 497350 177 5 4,
  MacroBlock.mk 497704 24 6 0, MacroBlock.mk 497752 177 5 3, MacroBlock.mk 498106 24 5 2, MacroBlock.mk 498154 178 5 3,
  MacroBlock.mk 498510 24 5 0, MacroBlock.mk 498558 177 5 3, MacroBlock.mk 498912 24 5 0, MacroBlock.mk 498960 177 6 2,
  MacroBlock.mk 499314 24 6 0, MacroBlock.mk 499362 177 5 3, MacroBlock.mk 499716 24 6 0, MacroBlock.mk 499764 177 6 2,
  MacroBlock.mk 500118 24 7 0, MacroBlock.mk 500166 177 6 2, MacroBlock.mk 500520 24 6 0, MacroBlock.mk 500568 177 6 2,
  MacroBlock.mk 500922 24 7 0, MacroBlock.mk 500970 177 6 2, MacroBlock.mk 501324 24 5 0, MacroBlock.mk 501372 177 5 3,
  MacroBlock.mk 501726 24 5 0, MacroBlock.mk 501774 177 5 3, MacroBlock.mk 502128 24 5 0, MacroBlock.mk 502176 177 5 3,
  MacroBlock.mk 502530 24 5 0, MacroBlock.mk 502578 177 5 3
]

set_option maxRecDepth 200000 in
private theorem upperInnerSegment_valid : checkBlockChain certHeader certRadii certTiers 475990 502932 upperInnerSegmentBlocks = true := by
  decide +kernel

def upperMidSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 502932 24 5 0, MacroBlock.mk 502980 177 5 3, MacroBlock.mk 503334 24 5 0, MacroBlock.mk 503382 177 5 3,
  MacroBlock.mk 503736 24 5 0, MacroBlock.mk 503784 177 5 3, MacroBlock.mk 504138 24 5 0, MacroBlock.mk 504186 177 6 2,
  MacroBlock.mk 504540 24 6 0, MacroBlock.mk 504588 178 6 2, MacroBlock.mk 504944 24 6 0, MacroBlock.mk 504992 177 6 2,
  MacroBlock.mk 505346 24 6 0, MacroBlock.mk 505394 177 7 2, MacroBlock.mk 505748 24 7 0, MacroBlock.mk 505796 177 6 2,
  MacroBlock.mk 506150 24 6 0, MacroBlock.mk 506198 177 7 2, MacroBlock.mk 506552 24 7 0, MacroBlock.mk 506600 177 6 2,
  MacroBlock.mk 506954 24 6 0, MacroBlock.mk 507002 177 5 2, MacroBlock.mk 507356 24 5 0, MacroBlock.mk 507404 177 5 2,
  MacroBlock.mk 507758 24 5 0, MacroBlock.mk 507806 177 5 2, MacroBlock.mk 508160 24 5 0, MacroBlock.mk 508208 177 5 2,
  MacroBlock.mk 508562 24 6 0, MacroBlock.mk 508610 177 6 2, MacroBlock.mk 508964 24 6 0, MacroBlock.mk 509012 177 6 2,
  MacroBlock.mk 509366 24 6 0, MacroBlock.mk 509414 177 7 2, MacroBlock.mk 509768 24 7 0, MacroBlock.mk 509816 177 7 2,
  MacroBlock.mk 510170 24 7 0, MacroBlock.mk 510218 177 7 2, MacroBlock.mk 510572 24 7 0, MacroBlock.mk 510620 177 7 2,
  MacroBlock.mk 510974 24 7 0, MacroBlock.mk 511022 178 7 2, MacroBlock.mk 511378 24 7 0, MacroBlock.mk 511426 177 6 2,
  MacroBlock.mk 511780 24 5 0, MacroBlock.mk 511828 177 5 2, MacroBlock.mk 512182 24 5 0, MacroBlock.mk 512230 177 5 2,
  MacroBlock.mk 512584 24 4 0, MacroBlock.mk 512632 177 4 3, MacroBlock.mk 512986 24 4 0, MacroBlock.mk 513034 177 4 3,
  MacroBlock.mk 513388 24 5 0, MacroBlock.mk 513436 177 5 2, MacroBlock.mk 513790 24 5 0, MacroBlock.mk 513838 177 5 2,
  MacroBlock.mk 514192 24 5 0, MacroBlock.mk 514240 177 5 2, MacroBlock.mk 514594 24 5 0, MacroBlock.mk 514642 177 5 2,
  MacroBlock.mk 514996 24 5 0, MacroBlock.mk 515044 177 5 2, MacroBlock.mk 515398 24 6 0, MacroBlock.mk 515446 177 6 2,
  MacroBlock.mk 515800 24 6 0, MacroBlock.mk 515848 177 6 2, MacroBlock.mk 516202 24 6 0, MacroBlock.mk 516250 177 6 2,
  MacroBlock.mk 516604 24 5 0, MacroBlock.mk 516652 177 5 2, MacroBlock.mk 517006 24 5 0, MacroBlock.mk 517054 177 5 2,
  MacroBlock.mk 517408 24 4 0, MacroBlock.mk 517456 178 4 3, MacroBlock.mk 517812 24 4 0, MacroBlock.mk 517860 177 4 3,
  MacroBlock.mk 518214 24 4 0, MacroBlock.mk 518262 177 4 3, MacroBlock.mk 518616 24 4 0, MacroBlock.mk 518664 177 4 3,
  MacroBlock.mk 519018 24 4 0, MacroBlock.mk 519066 177 4 3, MacroBlock.mk 519420 24 4 0, MacroBlock.mk 519468 177 4 3,
  MacroBlock.mk 519822 24 4 0, MacroBlock.mk 519870 177 4 3, MacroBlock.mk 520224 24 4 0, MacroBlock.mk 520272 177 4 3,
  MacroBlock.mk 520626 24 5 0, MacroBlock.mk 520674 177 4 3, MacroBlock.mk 521028 24 4 0, MacroBlock.mk 521076 177 5 2,
  MacroBlock.mk 521430 24 5 0, MacroBlock.mk 521478 177 5 2, MacroBlock.mk 521832 24 4 0, MacroBlock.mk 521880 177 4 2,
  MacroBlock.mk 522234 24 4 0, MacroBlock.mk 522282 177 4 2, MacroBlock.mk 522636 24 4 0, MacroBlock.mk 522684 177 4 2,
  MacroBlock.mk 523038 24 4 0, MacroBlock.mk 523086 177 4 2, MacroBlock.mk 523440 24 4 0, MacroBlock.mk 523488 177 4 2,
  MacroBlock.mk 523842 24 4 0, MacroBlock.mk 523890 177 4 3, MacroBlock.mk 524244 24 4 0, MacroBlock.mk 524292 178 4 3,
  MacroBlock.mk 524648 24 4 0, MacroBlock.mk 524696 177 4 2, MacroBlock.mk 525050 24 4 0, MacroBlock.mk 525098 177 5 2,
  MacroBlock.mk 525452 24 5 0, MacroBlock.mk 525500 177 5 2, MacroBlock.mk 525854 24 5 0, MacroBlock.mk 525902 177 5 2,
  MacroBlock.mk 526256 24 5 0, MacroBlock.mk 526304 177 5 2, MacroBlock.mk 526658 24 5 0, MacroBlock.mk 526706 177 5 2,
  MacroBlock.mk 527060 24 5 0, MacroBlock.mk 527108 177 4 2, MacroBlock.mk 527462 24 4 0, MacroBlock.mk 527510 177 4 2,
  MacroBlock.mk 527864 24 4 0, MacroBlock.mk 527912 177 4 2, MacroBlock.mk 528266 24 4 0, MacroBlock.mk 528314 177 4 2,
  MacroBlock.mk 528668 24 5 0, MacroBlock.mk 528716 177 5 2, MacroBlock.mk 529070 24 5 0, MacroBlock.mk 529118 177 5 2,
  MacroBlock.mk 529472 24 5 0, MacroBlock.mk 529520 177 5 2, MacroBlock.mk 529874 24 5 0, MacroBlock.mk 529922 177 5 2,
  MacroBlock.mk 530276 24 5 0, MacroBlock.mk 530324 177 5 2, MacroBlock.mk 530678 24 5 0, MacroBlock.mk 530726 178 5 2,
  MacroBlock.mk 531082 24 5 0, MacroBlock.mk 531130 177 5 2, MacroBlock.mk 531484 24 4 0, MacroBlock.mk 531532 177 5 2,
  MacroBlock.mk 531886 24 5 0, MacroBlock.mk 531934 177 5 2, MacroBlock.mk 532288 24 5 0, MacroBlock.mk 532336 177 5 2,
  MacroBlock.mk 532690 24 5 0, MacroBlock.mk 532738 177 5 2, MacroBlock.mk 533092 24 5 0, MacroBlock.mk 533140 177 5 2,
  MacroBlock.mk 533494 24 5 0, MacroBlock.mk 533542 177 5 2, MacroBlock.mk 533896 24 5 0, MacroBlock.mk 533944 177 5 2,
  MacroBlock.mk 534298 24 6 0, MacroBlock.mk 534346 177 6 2, MacroBlock.mk 534700 24 6 0, MacroBlock.mk 534748 177 6 2,
  MacroBlock.mk 535102 24 6 0, MacroBlock.mk 535150 177 6 2, MacroBlock.mk 535504 24 5 0, MacroBlock.mk 535552 177 5 2,
  MacroBlock.mk 535906 24 5 0, MacroBlock.mk 535954 177 5 2, MacroBlock.mk 536308 24 5 0, MacroBlock.mk 536356 177 5 2,
  MacroBlock.mk 536710 24 5 0, MacroBlock.mk 536758 177 5 2, MacroBlock.mk 537112 24 5 0, MacroBlock.mk 537160 178 4 3,
  MacroBlock.mk 537516 24 5 0, MacroBlock.mk 537564 177 5 2, MacroBlock.mk 537918 24 5 0, MacroBlock.mk 537966 177 5 2,
  MacroBlock.mk 538320 24 5 0, MacroBlock.mk 538368 177 4 3, MacroBlock.mk 538722 24 4 0, MacroBlock.mk 538770 177 4 3,
  MacroBlock.mk 539124 24 4 0, MacroBlock.mk 539172 177 5 2, MacroBlock.mk 539526 24 5 0, MacroBlock.mk 539574 177 5 2,
  MacroBlock.mk 539928 24 5 0, MacroBlock.mk 539976 177 4 3, MacroBlock.mk 540330 24 4 0, MacroBlock.mk 540378 177 4 3,
  MacroBlock.mk 540732 24 3 0, MacroBlock.mk 540780 177 3 3, MacroBlock.mk 541134 24 3 0, MacroBlock.mk 541182 177 3 3,
  MacroBlock.mk 541536 24 3 0, MacroBlock.mk 541584 177 3 3, MacroBlock.mk 541938 24 3 0, MacroBlock.mk 541986 177 3 3,
  MacroBlock.mk 542340 24 3 0, MacroBlock.mk 542388 177 3 3, MacroBlock.mk 542742 24 4 0, MacroBlock.mk 542790 177 3 3,
  MacroBlock.mk 543144 24 3 0, MacroBlock.mk 543192 177 4 3, MacroBlock.mk 543546 24 4 0, MacroBlock.mk 543594 178 4 3,
  MacroBlock.mk 543950 24 4 0, MacroBlock.mk 543998 177 4 3
]

set_option maxRecDepth 200000 in
private theorem upperMidSegment_valid : checkBlockChain certHeader certRadii certTiers 502932 544352 upperMidSegmentBlocks = true := by
  decide +kernel

def upperOuterSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 544352 24 5 0, MacroBlock.mk 544400 177 4 3, MacroBlock.mk 544754 24 4 0, MacroBlock.mk 544802 177 4 3,
  MacroBlock.mk 545156 24 4 0, MacroBlock.mk 545204 177 4 3, MacroBlock.mk 545558 24 4 0, MacroBlock.mk 545606 177 3 3,
  MacroBlock.mk 545960 24 3 0, MacroBlock.mk 546008 177 4 3, MacroBlock.mk 546362 24 4 0, MacroBlock.mk 546410 177 4 3,
  MacroBlock.mk 546764 24 3 0, MacroBlock.mk 546812 177 3 3, MacroBlock.mk 547166 24 4 0, MacroBlock.mk 547214 177 3 3,
  MacroBlock.mk 547568 24 3 0, MacroBlock.mk 547616 177 4 3, MacroBlock.mk 547970 24 4 0, MacroBlock.mk 548018 177 3 3,
  MacroBlock.mk 548372 24 4 0, MacroBlock.mk 548420 177 3 3, MacroBlock.mk 548774 24 4 0, MacroBlock.mk 548822 177 4 3,
  MacroBlock.mk 549176 24 5 0, MacroBlock.mk 549224 177 5 2, MacroBlock.mk 549578 24 5 0, MacroBlock.mk 549626 177 5 2,
  MacroBlock.mk 549980 24 5 0, MacroBlock.mk 550028 178 5 2, MacroBlock.mk 550384 24 5 0, MacroBlock.mk 550432 177 5 2,
  MacroBlock.mk 550786 24 5 0, MacroBlock.mk 550834 177 5 2, MacroBlock.mk 551188 24 5 0, MacroBlock.mk 551236 177 5 2,
  MacroBlock.mk 551590 24 4 0, MacroBlock.mk 551638 177 4 3, MacroBlock.mk 551992 24 4 0, MacroBlock.mk 552040 177 3 3,
  MacroBlock.mk 552394 24 3 0, MacroBlock.mk 552442 177 4 3, MacroBlock.mk 552796 24 4 0, MacroBlock.mk 552844 177 4 3,
  MacroBlock.mk 553198 24 5 0, MacroBlock.mk 553246 177 5 2, MacroBlock.mk 553600 24 5 0, MacroBlock.mk 553648 177 5 2,
  MacroBlock.mk 554002 24 6 0, MacroBlock.mk 554050 177 6 2, MacroBlock.mk 554404 24 6 0, MacroBlock.mk 554452 177 6 2,
  MacroBlock.mk 554806 24 7 0, MacroBlock.mk 554854 177 6 2, MacroBlock.mk 555208 24 7 0, MacroBlock.mk 555256 177 6 2,
  MacroBlock.mk 555610 24 6 0, MacroBlock.mk 555658 177 6 2, MacroBlock.mk 556012 24 5 0, MacroBlock.mk 556060 177 5 2,
  MacroBlock.mk 556414 24 5 0, MacroBlock.mk 556462 178 4 3, MacroBlock.mk 556818 24 4 0, MacroBlock.mk 556866 177 5 2,
  MacroBlock.mk 557220 24 5 0, MacroBlock.mk 557268 177 4 3, MacroBlock.mk 557622 24 5 0, MacroBlock.mk 557670 177 5 2,
  MacroBlock.mk 558024 24 5 0, MacroBlock.mk 558072 177 4 3, MacroBlock.mk 558426 24 5 0, MacroBlock.mk 558474 177 5 2,
  MacroBlock.mk 558828 24 5 0, MacroBlock.mk 558876 177 5 2, MacroBlock.mk 559230 24 5 0, MacroBlock.mk 559278 177 5 2,
  MacroBlock.mk 559632 24 5 0, MacroBlock.mk 559680 177 5 2, MacroBlock.mk 560034 24 5 0, MacroBlock.mk 560082 177 5 2,
  MacroBlock.mk 560436 24 5 0, MacroBlock.mk 560484 177 5 2, MacroBlock.mk 560838 24 5 0, MacroBlock.mk 560886 177 5 2,
  MacroBlock.mk 561240 24 5 0, MacroBlock.mk 561288 177 5 2, MacroBlock.mk 561642 24 5 0, MacroBlock.mk 561690 177 4 3,
  MacroBlock.mk 562044 24 4 0, MacroBlock.mk 562092 177 5 2, MacroBlock.mk 562446 24 5 0, MacroBlock.mk 562494 177 4 3,
  MacroBlock.mk 562848 24 5 0, MacroBlock.mk 562896 177 4 3, MacroBlock.mk 563250 24 5 0, MacroBlock.mk 563298 178 4 3,
  MacroBlock.mk 563654 24 4 0, MacroBlock.mk 563702 177 4 3, MacroBlock.mk 564056 24 4 0, MacroBlock.mk 564104 177 4 3,
  MacroBlock.mk 564458 24 4 0, MacroBlock.mk 564506 177 4 3, MacroBlock.mk 564860 24 4 0, MacroBlock.mk 564908 177 4 3,
  MacroBlock.mk 565262 24 4 0, MacroBlock.mk 565310 177 5 2, MacroBlock.mk 565664 24 5 0, MacroBlock.mk 565712 177 4 3,
  MacroBlock.mk 566066 24 5 0, MacroBlock.mk 566114 177 4 3, MacroBlock.mk 566468 24 4 0, MacroBlock.mk 566516 177 3 3,
  MacroBlock.mk 566870 24 3 0, MacroBlock.mk 566918 177 3 3, MacroBlock.mk 567272 24 3 0, MacroBlock.mk 567320 177 3 3,
  MacroBlock.mk 567674 24 3 0, MacroBlock.mk 567722 177 3 3, MacroBlock.mk 568076 24 3 0, MacroBlock.mk 568124 177 3 3,
  MacroBlock.mk 568478 24 3 0, MacroBlock.mk 568526 177 4 3, MacroBlock.mk 568880 24 4 0, MacroBlock.mk 568928 177 5 2,
  MacroBlock.mk 569282 24 5 0, MacroBlock.mk 569330 177 4 3, MacroBlock.mk 569684 24 4 0, MacroBlock.mk 569732 178 4 3,
  MacroBlock.mk 570088 24 4 0, MacroBlock.mk 570136 177 5 2, MacroBlock.mk 570490 24 5 0, MacroBlock.mk 570538 177 5 2,
  MacroBlock.mk 570892 24 5 0, MacroBlock.mk 570940 177 5 2, MacroBlock.mk 571294 24 5 0, MacroBlock.mk 571342 177 5 2,
  MacroBlock.mk 571696 24 4 0, MacroBlock.mk 571744 177 4 2, MacroBlock.mk 572098 24 4 0, MacroBlock.mk 572146 177 5 2,
  MacroBlock.mk 572500 24 5 0, MacroBlock.mk 572548 177 5 2, MacroBlock.mk 572902 24 5 0, MacroBlock.mk 572950 177 5 2,
  MacroBlock.mk 573304 24 5 0, MacroBlock.mk 573352 177 5 2, MacroBlock.mk 573706 24 5 0, MacroBlock.mk 573754 177 6 2,
  MacroBlock.mk 574108 24 6 0, MacroBlock.mk 574156 177 6 2, MacroBlock.mk 574510 24 6 0, MacroBlock.mk 574558 177 6 2,
  MacroBlock.mk 574912 24 7 0, MacroBlock.mk 574960 177 6 2, MacroBlock.mk 575314 24 6 0, MacroBlock.mk 575362 177 6 2,
  MacroBlock.mk 575716 24 6 0, MacroBlock.mk 575764 177 5 2, MacroBlock.mk 576118 24 5 0, MacroBlock.mk 576166 178 5 2,
  MacroBlock.mk 576522 24 4 0, MacroBlock.mk 576570 177 4 2, MacroBlock.mk 576924 24 4 0, MacroBlock.mk 576972 177 4 2,
  MacroBlock.mk 577326 24 4 0, MacroBlock.mk 577374 177 4 2, MacroBlock.mk 577728 24 4 0, MacroBlock.mk 577776 177 4 2,
  MacroBlock.mk 578130 24 4 0, MacroBlock.mk 578178 177 4 2, MacroBlock.mk 578532 24 5 0, MacroBlock.mk 578580 177 5 2,
  MacroBlock.mk 578934 24 5 0, MacroBlock.mk 578982 177 5 2, MacroBlock.mk 579336 24 4 0, MacroBlock.mk 579384 177 4 2,
  MacroBlock.mk 579738 24 4 0, MacroBlock.mk 579786 177 3 3, MacroBlock.mk 580140 24 3 0, MacroBlock.mk 580188 177 3 3,
  MacroBlock.mk 580542 24 3 0, MacroBlock.mk 580590 177 3 3, MacroBlock.mk 580944 24 3 0, MacroBlock.mk 580992 177 3 3,
  MacroBlock.mk 581346 24 3 0, MacroBlock.mk 581394 177 3 3, MacroBlock.mk 581748 24 3 0, MacroBlock.mk 581796 177 3 3,
  MacroBlock.mk 582150 24 3 0, MacroBlock.mk 582198 177 3 3, MacroBlock.mk 582552 24 3 0, MacroBlock.mk 582600 178 3 3,
  MacroBlock.mk 582956 24 3 0, MacroBlock.mk 583004 177 3 3, MacroBlock.mk 583358 24 3 0, MacroBlock.mk 583406 177 3 3,
  MacroBlock.mk 583760 24 3 0, MacroBlock.mk 583808 177 3 3, MacroBlock.mk 584162 24 3 0, MacroBlock.mk 584210 177 3 3,
  MacroBlock.mk 584564 24 3 0, MacroBlock.mk 584612 177 3 3, MacroBlock.mk 584966 24 3 0, MacroBlock.mk 585014 177 3 3,
  MacroBlock.mk 585368 24 3 0, MacroBlock.mk 585416 177 3 3, MacroBlock.mk 585770 24 3 0, MacroBlock.mk 585818 177 3 3,
  MacroBlock.mk 586172 24 3 0, MacroBlock.mk 586220 177 3 3, MacroBlock.mk 586574 24 3 0, MacroBlock.mk 586622 177 3 3,
  MacroBlock.mk 586976 24 3 0, MacroBlock.mk 587024 177 3 3, MacroBlock.mk 587378 24 3 0, MacroBlock.mk 587426 177 3 3,
  MacroBlock.mk 587780 24 3 0, MacroBlock.mk 587828 177 3 3, MacroBlock.mk 588182 24 3 0, MacroBlock.mk 588230 177 3 3,
  MacroBlock.mk 588584 24 3 0, MacroBlock.mk 588632 177 3 3, MacroBlock.mk 588986 24 3 0, MacroBlock.mk 589034 178 3 3
]

set_option maxRecDepth 200000 in
private theorem upperOuterSegment_valid : checkBlockChain certHeader certRadii certTiers 544352 589390 upperOuterSegmentBlocks = true := by
  decide +kernel

def crestSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 589390 24 3 0, MacroBlock.mk 589438 177 3 3, MacroBlock.mk 589792 24 3 0, MacroBlock.mk 589840 177 3 3,
  MacroBlock.mk 590194 24 3 0, MacroBlock.mk 590242 177 3 3, MacroBlock.mk 590596 24 3 0, MacroBlock.mk 590644 177 3 3,
  MacroBlock.mk 590998 24 3 0, MacroBlock.mk 591046 177 3 3, MacroBlock.mk 591400 24 3 0, MacroBlock.mk 591448 177 3 3,
  MacroBlock.mk 591802 24 3 0, MacroBlock.mk 591850 177 3 3, MacroBlock.mk 592204 24 3 0, MacroBlock.mk 592252 177 3 3,
  MacroBlock.mk 592606 24 3 0, MacroBlock.mk 592654 177 3 3, MacroBlock.mk 593008 24 3 0, MacroBlock.mk 593056 177 3 3,
  MacroBlock.mk 593410 24 3 0, MacroBlock.mk 593458 177 3 3, MacroBlock.mk 593812 24 3 0, MacroBlock.mk 593860 177 3 3,
  MacroBlock.mk 594214 24 3 0, MacroBlock.mk 594262 177 3 3, MacroBlock.mk 594616 24 3 0, MacroBlock.mk 594664 177 3 3,
  MacroBlock.mk 595018 24 3 0, MacroBlock.mk 595066 177 3 3, MacroBlock.mk 595420 24 3 0, MacroBlock.mk 595468 178 3 3,
  MacroBlock.mk 595824 24 3 0, MacroBlock.mk 595872 177 3 3, MacroBlock.mk 596226 24 3 0, MacroBlock.mk 596274 177 3 3,
  MacroBlock.mk 596628 24 3 0, MacroBlock.mk 596676 177 3 3, MacroBlock.mk 597030 24 3 0, MacroBlock.mk 597078 177 3 3,
  MacroBlock.mk 597432 24 3 0, MacroBlock.mk 597480 177 3 3, MacroBlock.mk 597834 24 3 0, MacroBlock.mk 597882 177 3 3,
  MacroBlock.mk 598236 24 3 0, MacroBlock.mk 598284 177 3 3, MacroBlock.mk 598638 24 4 0, MacroBlock.mk 598686 177 4 2,
  MacroBlock.mk 599040 24 4 0, MacroBlock.mk 599088 177 5 2, MacroBlock.mk 599442 24 5 0, MacroBlock.mk 599490 177 4 2,
  MacroBlock.mk 599844 24 4 0, MacroBlock.mk 599892 177 3 3, MacroBlock.mk 600246 24 4 0, MacroBlock.mk 600294 177 3 3,
  MacroBlock.mk 600648 24 3 4, MacroBlock.mk 600696 177 4 2, MacroBlock.mk 601050 24 4 0, MacroBlock.mk 601098 177 4 2,
  MacroBlock.mk 601452 24 4 0, MacroBlock.mk 601500 177 3 3, MacroBlock.mk 601854 24 4 0, MacroBlock.mk 601902 178 3 4,
  MacroBlock.mk 602258 24 4 0, MacroBlock.mk 602306 177 3 4, MacroBlock.mk 602660 24 4 0, MacroBlock.mk 602708 177 3 4,
  MacroBlock.mk 603062 24 4 0, MacroBlock.mk 603110 177 3 4, MacroBlock.mk 603464 24 4 0, MacroBlock.mk 603512 177 3 4,
  MacroBlock.mk 603866 24 4 0, MacroBlock.mk 603914 177 3 4, MacroBlock.mk 604268 24 4 0, MacroBlock.mk 604316 177 4 2,
  MacroBlock.mk 604670 24 4 0, MacroBlock.mk 604718 177 3 4, MacroBlock.mk 605072 24 4 0, MacroBlock.mk 605120 177 3 4,
  MacroBlock.mk 605474 24 4 0, MacroBlock.mk 605522 177 3 4, MacroBlock.mk 605876 24 4 0, MacroBlock.mk 605924 177 4 2,
  MacroBlock.mk 606278 24 4 0, MacroBlock.mk 606326 177 4 2, MacroBlock.mk 606680 24 4 0, MacroBlock.mk 606728 177 3 4,
  MacroBlock.mk 607082 24 4 0, MacroBlock.mk 607130 177 4 2, MacroBlock.mk 607484 24 4 0, MacroBlock.mk 607532 177 4 2,
  MacroBlock.mk 607886 24 4 0, MacroBlock.mk 607934 177 4 2, MacroBlock.mk 608288 24 4 0, MacroBlock.mk 608336 177 4 2,
  MacroBlock.mk 608690 24 4 0, MacroBlock.mk 608738 178 3 4, MacroBlock.mk 609094 24 4 0, MacroBlock.mk 609142 177 4 2,
  MacroBlock.mk 609496 24 4 0, MacroBlock.mk 609544 177 4 2, MacroBlock.mk 609898 24 5 0, MacroBlock.mk 609946 177 4 2,
  MacroBlock.mk 610300 24 4 0, MacroBlock.mk 610348 177 4 2, MacroBlock.mk 610702 24 4 0, MacroBlock.mk 610750 177 5 2,
  MacroBlock.mk 611104 24 5 0, MacroBlock.mk 611152 177 5 2, MacroBlock.mk 611506 24 5 0, MacroBlock.mk 611554 177 4 2,
  MacroBlock.mk 611908 24 4 0, MacroBlock.mk 611956 177 4 2, MacroBlock.mk 612310 24 4 0, MacroBlock.mk 612358 177 3 4,
  MacroBlock.mk 612712 24 4 0, MacroBlock.mk 612760 177 4 2, MacroBlock.mk 613114 24 4 0, MacroBlock.mk 613162 177 4 2,
  MacroBlock.mk 613516 24 4 0, MacroBlock.mk 613564 177 4 2, MacroBlock.mk 613918 24 5 0, MacroBlock.mk 613966 177 5 2,
  MacroBlock.mk 614320 24 5 0, MacroBlock.mk 614368 177 5 2, MacroBlock.mk 614722 24 5 0, MacroBlock.mk 614770 177 5 2,
  MacroBlock.mk 615124 24 5 0, MacroBlock.mk 615172 178 4 2, MacroBlock.mk 615528 24 5 0, MacroBlock.mk 615576 177 5 2,
  MacroBlock.mk 615930 24 5 0, MacroBlock.mk 615978 177 5 2, MacroBlock.mk 616332 24 4 0, MacroBlock.mk 616380 177 3 5,
  MacroBlock.mk 616734 24 4 0, MacroBlock.mk 616782 177 3 5, MacroBlock.mk 617136 24 4 0, MacroBlock.mk 617184 177 3 5,
  MacroBlock.mk 617538 24 4 0, MacroBlock.mk 617586 177 3 5, MacroBlock.mk 617940 24 4 0, MacroBlock.mk 617988 177 4 2,
  MacroBlock.mk 618342 24 4 0, MacroBlock.mk 618390 177 4 2, MacroBlock.mk 618744 24 4 0, MacroBlock.mk 618792 177 5 2,
  MacroBlock.mk 619146 24 5 0, MacroBlock.mk 619194 177 5 2, MacroBlock.mk 619548 24 5 0, MacroBlock.mk 619596 177 5 2,
  MacroBlock.mk 619950 24 4 0, MacroBlock.mk 619998 177 4 2, MacroBlock.mk 620352 24 4 0, MacroBlock.mk 620400 177 4 2,
  MacroBlock.mk 620754 24 4 0, MacroBlock.mk 620802 177 5 2, MacroBlock.mk 621156 24 5 0, MacroBlock.mk 621204 177 4 2,
  MacroBlock.mk 621558 24 4 0, MacroBlock.mk 621606 178 4 2, MacroBlock.mk 621962 24 4 0, MacroBlock.mk 622010 177 4 2,
  MacroBlock.mk 622364 24 4 0, MacroBlock.mk 622412 177 4 2, MacroBlock.mk 622766 24 4 0, MacroBlock.mk 622814 177 4 2,
  MacroBlock.mk 623168 24 4 0, MacroBlock.mk 623216 177 5 2, MacroBlock.mk 623570 24 5 0, MacroBlock.mk 623618 177 4 2,
  MacroBlock.mk 623972 24 4 0, MacroBlock.mk 624020 177 4 2, MacroBlock.mk 624374 24 4 0, MacroBlock.mk 624422 177 4 2,
  MacroBlock.mk 624776 24 4 0, MacroBlock.mk 624824 177 4 2, MacroBlock.mk 625178 24 4 0, MacroBlock.mk 625226 177 4 2,
  MacroBlock.mk 625580 24 4 0, MacroBlock.mk 625628 177 4 2, MacroBlock.mk 625982 24 4 0, MacroBlock.mk 626030 177 4 2,
  MacroBlock.mk 626384 24 4 0, MacroBlock.mk 626432 177 4 2, MacroBlock.mk 626786 24 4 0, MacroBlock.mk 626834 177 4 2,
  MacroBlock.mk 627188 24 4 0, MacroBlock.mk 627236 177 4 3, MacroBlock.mk 627590 24 5 0, MacroBlock.mk 627638 177 4 3,
  MacroBlock.mk 627992 24 5 0, MacroBlock.mk 628040 178 4 3, MacroBlock.mk 628396 24 4 0, MacroBlock.mk 628444 177 4 3,
  MacroBlock.mk 628798 24 4 0, MacroBlock.mk 628846 177 4 3, MacroBlock.mk 629200 24 4 0, MacroBlock.mk 629248 177 4 3,
  MacroBlock.mk 629602 24 4 0, MacroBlock.mk 629650 177 4 3, MacroBlock.mk 630004 24 4 0, MacroBlock.mk 630052 177 4 3,
  MacroBlock.mk 630406 24 4 0, MacroBlock.mk 630454 177 4 3, MacroBlock.mk 630808 24 4 0, MacroBlock.mk 630856 177 4 3,
  MacroBlock.mk 631210 24 4 0, MacroBlock.mk 631258 177 4 3, MacroBlock.mk 631612 24 4 0, MacroBlock.mk 631660 177 4 3,
  MacroBlock.mk 632014 24 4 0, MacroBlock.mk 632062 177 4 3, MacroBlock.mk 632416 24 4 0, MacroBlock.mk 632464 177 4 3,
  MacroBlock.mk 632818 24 4 0, MacroBlock.mk 632866 177 4 3, MacroBlock.mk 633220 24 4 0, MacroBlock.mk 633268 177 4 3,
  MacroBlock.mk 633622 24 4 0, MacroBlock.mk 633670 177 4 3, MacroBlock.mk 634024 24 5 0, MacroBlock.mk 634072 177 4 3,
  MacroBlock.mk 634426 24 4 0, MacroBlock.mk 634474 178 4 3, MacroBlock.mk 634830 24 4 0, MacroBlock.mk 634878 177 4 3,
  MacroBlock.mk 635232 24 4 0, MacroBlock.mk 635280 177 5 2, MacroBlock.mk 635634 24 5 0, MacroBlock.mk 635682 177 4 3,
  MacroBlock.mk 636036 24 5 0, MacroBlock.mk 636084 177 4 3, MacroBlock.mk 636438 24 4 0, MacroBlock.mk 636486 177 5 2,
  MacroBlock.mk 636840 24 5 0, MacroBlock.mk 636888 177 5 2, MacroBlock.mk 637242 24 5 0
]

set_option maxRecDepth 200000 in
private theorem crestSegment_valid : checkBlockChain certHeader certRadii certTiers 589390 637290 crestSegmentBlocks = true := by
  decide +kernel

def exitSegmentBlocks : List MacroBlock := [
  MacroBlock.mk 637290 177 5 2, MacroBlock.mk 637644 24 5 0, MacroBlock.mk 637692 177 5 2, MacroBlock.mk 638046 24 5 0,
  MacroBlock.mk 638094 177 5 3, MacroBlock.mk 638448 24 5 0, MacroBlock.mk 638496 177 5 3, MacroBlock.mk 638850 24 5 0,
  MacroBlock.mk 638898 177 5 3, MacroBlock.mk 639252 24 5 0, MacroBlock.mk 639300 177 6 2, MacroBlock.mk 639654 24 6 0,
  MacroBlock.mk 639702 177 6 2, MacroBlock.mk 640056 24 6 0, MacroBlock.mk 640104 177 6 2, MacroBlock.mk 640458 24 6 0,
  MacroBlock.mk 640506 177 6 2, MacroBlock.mk 640860 24 6 0, MacroBlock.mk 640908 178 6 2, MacroBlock.mk 641264 24 6 0,
  MacroBlock.mk 641312 177 6 3, MacroBlock.mk 641666 24 6 0, MacroBlock.mk 641714 177 6 3, MacroBlock.mk 642068 24 6 0,
  MacroBlock.mk 642116 177 6 3, MacroBlock.mk 642470 24 6 0, MacroBlock.mk 642518 177 6 3, MacroBlock.mk 642872 24 6 0,
  MacroBlock.mk 642920 177 7 2, MacroBlock.mk 643274 24 7 0, MacroBlock.mk 643322 177 7 2, MacroBlock.mk 643676 24 7 0,
  MacroBlock.mk 643724 177 7 2, MacroBlock.mk 644078 24 7 0, MacroBlock.mk 644126 177 8 2, MacroBlock.mk 644480 24 8 0,
  MacroBlock.mk 644528 177 7 2, MacroBlock.mk 644882 24 7 0, MacroBlock.mk 644930 177 8 2, MacroBlock.mk 645284 24 8 0,
  MacroBlock.mk 645332 177 8 2, MacroBlock.mk 645686 24 8 0, MacroBlock.mk 645734 177 7 2, MacroBlock.mk 646088 24 8 0,
  MacroBlock.mk 646136 177 8 2, MacroBlock.mk 646490 24 8 0, MacroBlock.mk 646538 177 8 2, MacroBlock.mk 646892 24 8 0,
  MacroBlock.mk 646940 177 8 2, MacroBlock.mk 647294 24 8 0, MacroBlock.mk 647342 178 8 2, MacroBlock.mk 647698 24 8 0,
  MacroBlock.mk 647746 177 8 2, MacroBlock.mk 648100 24 8 0, MacroBlock.mk 648148 177 8 2, MacroBlock.mk 648502 24 8 0,
  MacroBlock.mk 648550 177 8 2, MacroBlock.mk 648904 24 9 0, MacroBlock.mk 648952 177 8 2, MacroBlock.mk 649306 24 8 0,
  MacroBlock.mk 649354 177 8 2, MacroBlock.mk 649708 24 8 0, MacroBlock.mk 649756 177 8 2, MacroBlock.mk 650110 24 7 0,
  MacroBlock.mk 650158 177 7 2, MacroBlock.mk 650512 24 7 0, MacroBlock.mk 650560 177 7 2, MacroBlock.mk 650914 24 7 0,
  MacroBlock.mk 650962 177 7 2, MacroBlock.mk 651316 24 8 0, MacroBlock.mk 651364 177 8 2, MacroBlock.mk 651718 24 9 0,
  MacroBlock.mk 651766 177 9 2, MacroBlock.mk 652120 24 9 0, MacroBlock.mk 652168 177 8 2, MacroBlock.mk 652522 24 9 0,
  MacroBlock.mk 652570 177 8 2, MacroBlock.mk 652924 24 8 0, MacroBlock.mk 652972 177 8 2, MacroBlock.mk 653326 24 8 0,
  MacroBlock.mk 653374 177 8 2, MacroBlock.mk 653728 24 7 0, MacroBlock.mk 653776 177 7 2, MacroBlock.mk 654130 24 7 0,
  MacroBlock.mk 654178 178 7 2, MacroBlock.mk 654534 24 7 0, MacroBlock.mk 654582 177 7 2, MacroBlock.mk 654936 24 7 0,
  MacroBlock.mk 654984 177 6 2, MacroBlock.mk 655338 24 6 0, MacroBlock.mk 655386 177 6 2, MacroBlock.mk 655740 24 6 0,
  MacroBlock.mk 655788 177 7 2, MacroBlock.mk 656142 24 7 0, MacroBlock.mk 656190 177 7 2, MacroBlock.mk 656544 24 7 0,
  MacroBlock.mk 656592 177 7 2, MacroBlock.mk 656946 24 7 0, MacroBlock.mk 656994 177 6 2, MacroBlock.mk 657348 24 7 0,
  MacroBlock.mk 657396 177 7 2, MacroBlock.mk 657750 24 7 0, MacroBlock.mk 657798 177 7 2, MacroBlock.mk 658152 24 7 0,
  MacroBlock.mk 658200 177 7 2, MacroBlock.mk 658554 24 6 0, MacroBlock.mk 658602 177 6 2, MacroBlock.mk 658956 24 6 0,
  MacroBlock.mk 659004 177 6 2, MacroBlock.mk 659358 24 6 0, MacroBlock.mk 659406 177 6 2, MacroBlock.mk 659760 24 6 0,
  MacroBlock.mk 659808 177 6 2, MacroBlock.mk 660162 24 5 0, MacroBlock.mk 660210 177 5 3, MacroBlock.mk 660564 24 5 0,
  MacroBlock.mk 660612 178 5 3, MacroBlock.mk 660968 24 5 0, MacroBlock.mk 661016 177 5 3, MacroBlock.mk 661370 24 5 0,
  MacroBlock.mk 661418 177 6 2, MacroBlock.mk 661772 24 6 0, MacroBlock.mk 661820 177 6 2, MacroBlock.mk 662174 24 6 0,
  MacroBlock.mk 662222 177 6 2, MacroBlock.mk 662576 24 6 0, MacroBlock.mk 662624 177 6 2, MacroBlock.mk 662978 24 5 0,
  MacroBlock.mk 663026 177 6 2, MacroBlock.mk 663380 24 6 0, MacroBlock.mk 663428 177 6 2, MacroBlock.mk 663782 24 5 0,
  MacroBlock.mk 663830 177 5 2, MacroBlock.mk 664184 24 6 0, MacroBlock.mk 664232 177 6 2, MacroBlock.mk 664586 24 6 0,
  MacroBlock.mk 664634 177 6 2, MacroBlock.mk 664988 24 6 0, MacroBlock.mk 665036 177 6 2, MacroBlock.mk 665390 24 7 0,
  MacroBlock.mk 665438 177 6 2, MacroBlock.mk 665792 24 6 0, MacroBlock.mk 665840 177 6 2, MacroBlock.mk 666194 24 7 0,
  MacroBlock.mk 666242 177 6 2, MacroBlock.mk 666596 24 6 0, MacroBlock.mk 666644 177 5 2, MacroBlock.mk 666998 24 6 0,
  MacroBlock.mk 667046 178 5 2, MacroBlock.mk 667402 24 6 0, MacroBlock.mk 667450 99 5 1
]

set_option maxRecDepth 200000 in
private theorem exitSegment_valid : checkBlockChain certHeader certRadii certTiers 637290 667648 exitSegmentBlocks = true := by
  decide +kernel


end CertificateHighAsymptoticBandInternal

open CertificateHighAsymptoticBandInternal
def highAsymptoticBandBlocks : List MacroBlock :=
  onsetSegmentBlocks ++ entrySegmentBlocks ++ lowerOuterSegmentBlocks ++ lowerMidSegmentBlocks ++ lowerInnerSegmentBlocks ++ lowerCoreSegmentBlocks ++ preMedianSegmentBlocks ++ lowerMedianSegmentBlocks ++ upperMedianSegmentBlocks ++ postMedianSegmentBlocks ++ upperCoreSegmentBlocks ++ upperInnerSegmentBlocks ++ upperMidSegmentBlocks ++ upperOuterSegmentBlocks ++ crestSegmentBlocks ++ exitSegmentBlocks

theorem highAsymptoticBandChain_valid :
    checkBlockChain certHeader certRadii certTiers 372242 667648 highAsymptoticBandBlocks = true :=
  (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append (checkBlockChain_append onsetSegment_valid entrySegment_valid) lowerOuterSegment_valid) lowerMidSegment_valid) lowerInnerSegment_valid) lowerCoreSegment_valid) preMedianSegment_valid) lowerMedianSegment_valid) upperMedianSegment_valid) postMedianSegment_valid) upperCoreSegment_valid) upperInnerSegment_valid) upperMidSegment_valid) upperOuterSegment_valid) crestSegment_valid) exitSegment_valid)

end TruthMines.Results.UnitDistanceDensity3D
