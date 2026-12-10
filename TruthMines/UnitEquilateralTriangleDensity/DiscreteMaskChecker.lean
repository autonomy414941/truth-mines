import TruthMines.UnitEquilateralTriangleDensity.CoupledSpindlePolyData
import TruthMines.UnitEquilateralTriangleDensity.CoupledSpindleIsoData

/-!
# Pure-Kernel Zero-Mathlib Discrete Orbit, Bijection, and SWAR Zeta Verifiers

Provides Mathlib-free pure-`Nat` decision procedures for the `23`-point coupled Moser-spindle
certificate so all leaf certificate modules compile in `< 2` minutes with `< 1.3 GB` peak RSS:

1. **`checkIsoPath`**: `O(1)` `64`-bit packed `ℤ⁴` linear-action table verification of all
   `45,179` zero-sum planar-isometry congruence classes (`110,379` higher-order monomials),
   explicitly tracking matched anchor indices `(w, packedCoord)` for direct permutation soundness.
2. **`checkEquivPath` & `checkBaseRawEquiv`**: Zero-allocation read-only trie lookup and sequential
   index bijection check (`0 .. 110,654`) equating `singletonRawTerms ++ pairGroupRawTerms ++
   isoTreeRawTerms coupledSpindleIsoTree` to `coupledSpindlePolyTree`.
3. **`checkBasePrefixBound`**: `13`-bit core branch-and-prune coupled with `10`-bit (`1,024`-lane,
   `40`-bit-lane) SWAR GMP fast zeta evaluation certifying `≤ 146,680,780` across all
   triangle-avoiding Boolean masks in `{0, 1}²³`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

noncomputable section

/-! ### Exact Signed-Pair Ring Operations in `ℤ[ω, η]` -/

def sZero : Nat × Nat := (0, 0)

def sOfSignMag (isNeg : Bool) (mag : Nat) : Nat × Nat :=
  if isNeg then (mag, 0) else (0, mag)

def sAdd (x y : Nat × Nat) : Nat × Nat :=
  (Nat.add x.1 y.1, Nat.add x.2 y.2)

def sSub (x y : Nat × Nat) : Nat × Nat :=
  (Nat.add x.1 y.2, Nat.add x.2 y.1)

def sMul (x y : Nat × Nat) : Nat × Nat :=
  (Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1),
   Nat.add (Nat.mul x.2 y.2) (Nat.mul x.1 y.1))

def sScaleNat (c : Nat) (x : Nat × Nat) : Nat × Nat :=
  (Nat.mul c x.1, Nat.mul c x.2)

def sEq (x y : Nat × Nat) : Bool :=
  Nat.beq (Nat.add x.2 y.1) (Nat.add y.2 x.1)

def sZOmegaEtaEq (x y : SZOmegaEta) : Bool :=
  Bool.and (sEq x.a y.a)
    (Bool.and (sEq x.b y.b) (Bool.and (sEq x.c y.c) (sEq x.e y.e)))

def sSqDist144 (p q : SZOmegaEta) : (Nat × Nat) × (Nat × Nat) :=
  let da := sSub p.a q.a
  let db := sSub p.b q.b
  let dc := sSub p.c q.c
  let de := sSub p.e q.e
  let uZero := sAdd (sAdd (sScaleNat 12 da) (sScaleNat 6 db))
    (sAdd (sScaleNat 10 dc) (sScaleNat 5 de))
  let vZero := sAdd (sScaleNat 6 db) (sScaleNat 5 de)
  let wZero := sAdd (sScaleNat 2 dc) de
  let deSq := sMul de de
  let rePart := sAdd (sAdd (sMul uZero uZero) (sScaleNat 33 deSq))
    (sAdd (sScaleNat 3 (sMul vZero vZero)) (sScaleNat 11 (sMul wZero wZero)))
  let radPart := sScaleNat 2 (sSub (sMul vZero wZero) (sMul uZero de))
  (rePart, radPart)

def sCondConjTriple (conj : Bool) (p : SZOmegaEta) : SZOmegaEta :=
  if conj then
    ⟨sAdd (sAdd (sScaleNat 3 p.a) (sScaleNat 3 p.b))
       (sAdd (sScaleNat 5 p.c) (sScaleNat 5 p.e)),
     sSub sZero (sAdd (sScaleNat 3 p.b) (sScaleNat 5 p.e)),
     sSub sZero (sAdd (sScaleNat 3 p.c) (sScaleNat 3 p.e)),
     sScaleNat 3 p.e⟩
  else
    ⟨sScaleNat 3 p.a, sScaleNat 3 p.b, sScaleNat 3 p.c, sScaleNat 3 p.e⟩

def sMulTriple (u q : SZOmegaEta) : SZOmegaEta :=
  let rZeroA := sSub (sMul u.a q.a) (sMul u.b q.b)
  let rZeroB := sAdd (sAdd (sMul u.a q.b) (sMul u.b q.a)) (sMul u.b q.b)
  let rOneA := sAdd (sSub (sMul u.a q.c) (sMul u.b q.e))
    (sSub (sMul u.c q.a) (sMul u.e q.b))
  let rOneB := sAdd
    (sAdd (sAdd (sMul u.a q.e) (sMul u.b q.c)) (sMul u.b q.e))
    (sAdd (sAdd (sMul u.c q.b) (sMul u.e q.a)) (sMul u.e q.b))
  let rTwoA := sSub (sMul u.c q.c) (sMul u.e q.e)
  let rTwoB := sAdd (sAdd (sMul u.c q.e) (sMul u.e q.c)) (sMul u.e q.e)
  ⟨sScaleNat 3 (sSub rZeroA rTwoA),
   sScaleNat 3 (sSub rZeroB rTwoB),
   sAdd (sScaleNat 3 rOneA) (sScaleNat 5 rTwoA),
   sAdd (sScaleNat 3 rOneB) (sScaleNat 5 rTwoB)⟩

def sIsoImageScaled (conj : Bool) (uScaled trScaled p : SZOmegaEta) : SZOmegaEta :=
  let prod := sMulTriple uScaled (sCondConjTriple conj p)
  ⟨sAdd prod.a (sScaleNat 9 trScaled.a),
   sAdd prod.b (sScaleNat 9 trScaled.b),
   sAdd prod.c (sScaleNat 9 trScaled.c),
   sAdd prod.e (sScaleNat 9 trScaled.e)⟩

def sScaleTwentySeven (q : SZOmegaEta) : SZOmegaEta :=
  ⟨sScaleNat 27 q.a, sScaleNat 27 q.b, sScaleNat 27 q.c, sScaleNat 27 q.e⟩

/-! ### Packed `64`-Bit `ℤ⁴` Encoding (`4 × 16`-Bit Biased Lanes) & Precomputed Action Rows -/

def packCoordLane (x : Nat × Nat) : Nat :=
  Nat.sub (Nat.add 32768 x.2) x.1

def packSZQuad (q : SZOmegaEta) : Nat :=
  Nat.add (packCoordLane q.a)
    (Nat.mul 65536 (Nat.add (packCoordLane q.b)
      (Nat.mul 65536 (Nat.add (packCoordLane q.c)
        (Nat.mul 65536 (packCoordLane q.e))))))

def packedQuadBias : Nat := 0x8000800080008000
def lowWordMask : Nat := 0xFFFFFFFFFFFFFFFF
def isoWordMask : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFF

def multActionRow : Nat → Nat
  | 0 => 0x800980fc7fe57ef2800980fc80007ebc802480c67fe57ef2802481327fe57ea1800980e17fe57ef2802480fc7fca7ed77fee811780007ebc7fd380fc801b7ed77fee80e1801b7ed77fd38117801b7ed7803f80fc7fca7ed77fee814d801b7e86802480fc7fe57ef27fee8117801b7ed78024811780007ebc803f80e17fe57ef2803f80c67fe57ef2800980fc801b7ed78009811780007ebc802480e17fe57ef27fee80fc801b7ed7802480fc80007ebc800980e1801b7ed7
  | 1 => 0x801b810e7fdc7f3a8000814480097ee0801b810e7ff77f04801b815f7ff77ee9801b810e7fdc7f1f803681297fca7f0d800081447fee7efb7fe5812980007f0d7fe58129801b7ef27fe5812980007f28803681297fe57f0d7fe5817a801b7ed7801b810e7ff77f3a7fe58129801b7f288000814480247efb801b810e80127f1f801b810e80127f047fe5812980367f0d8000814480097efb801b810e7ff77f1f7fe58129801b7f0d8000814480247ee07fe5812980367ef2
  | 2 => 0x81057ff77ed7801b81057ff77ebc800080ea7fdc7ed7801b81567fdc7e86801b80ea7ff77ed7801b81207fdc7ea18036810580127ebc800080cf802d7ef27fe580cf80127ef27fe580ea802d7ef27fe5813b7fc17ea18036813b80127ea17fe581207fdc7ed7801b810580127ef27fe5813b7fdc7ebc800081207fc17ed7801b81057fc17ed7801b81057ff77ef27fe581207ff77ebc800081057fdc7ed7801b80ea80127ef27fe581207fdc7ebc800080ea7ff77ef27fe5
  | 3 => 0x7fca80007fca7faf7fca7faf7fca7fe57fca7faf7fca80007fe57fca7f947fca7faf7fe57fe57fca7faf7fe57fca7fca7faf7fe57fe57faf7faf7fe580007faf7fca7faf7fe57fe57fca80007fe57f947fe57fca7f947fe57fe57fca7faf7faf80007fe57f947fca80007fe57faf7faf801b7faf7f797fe5801b7faf7f79800080007f947f94801b801b7faf7f947fe57fe57fca7faf7fca7fe57fca7faf7fe57fe57fca7fca7fca80007f947f94800080007f947faf8000
  | 4 => 0x80007fca80517f7980517f79801b7faf80517f7980007fca80367faf80367f5e801b7f9480367faf801b7f9480367f94801b7f9480517f94801b7f9480517faf80517f79801b7fca80007fca806c7f7980367faf801b7f7980367faf80517f5e801b7fe580367f5e801b7fe580517f5e80517fca801b7f5e80517fca80007f79806c7f947fe57faf80517fca801b7f7980367faf80367f7980367faf801b7f9480367faf80367f94806c7f9480007f94806c7f9480007faf
  | 5 => 0x7f048105810e7ed77f04810581447ebc7f3a80ea810e7ed77ece8156815f7e867f1f80ea810e7ed77f04812081297ea17ee9810581447ebc7f0480cf81297ef27f1f80cf81297ef27ee980ea81297ef27f04813b81297ea17eb3813b817a7ea17f048120810e7ed77ee9810581297ef27ee9813b81447ebc7f1f8120810e7ed77f3a8105810e7ed77f04810581297ef27ee9812081447ebc7f1f8105810e7ed77f0480ea81297ef27f04812081447ebc7f1f80ea81297ef2
  | 6 => 0x81297fe57f168024814480007ee97ff781297fe57efb8009817a7fe57ee0800981297fe57efb8024815f7fca7ed78036814480007ee98012810e801b7f0d8000810e801b7f0d7fe5810e801b7f288000815f7fca7ef2801b815f801b7ef27fe581297fe57f318009810e801b7f437fe5814480007f1f7fdc81297fe57f317fee81297fe57f167fee810e801b7f437fca814480007f047ff781297fe57f168009810e801b7f287fe5814480007f047fdc810e801b7f287fca
  | 7 => 0x7ef2812980c67f167ebc814481207ee97ef2812980fc7efb7ea1817a81177ee07ef2812980e17efb7ed7815f80f37ed77ebc814481057ee97ed7810e80f37f0d7ed7810e810e7f0d7ed7810e80d87f287ed7815f80f37ef27e86815f81297ef27ef2812980c67f317ed7810e80d87f437ebc814481057f1f7ef2812980e17f317ef2812980fc7f167ed7810e80f37f437ebc814481057f047ef2812980e17f167ed7810e80f37f287ebc814481207f047ed7810e810e7f28
  | 8 => 0x7fca80367f7980367f7980367faf80367f7980367fca80367faf801b7f5e806c7f9480517faf801b7f9480517f9480367f9480517f94801b7f9480517faf80007f7980367fca801b7fca80367f79801b7faf801b7f79806c7faf801b7f5e80517fe580007f5e806c7fe580007f5e80517fca7fe57f5e80877fca7fe57f7980877f9480007faf806c7fca7fe57f79806c7faf801b7f7980517faf801b7f9480517faf801b7f9480367f9480007f94806c7f9480007faf8051
  | 9 => 0x7f707faf803680007f707f5e803680517f707f79803680517f677f70801b80367f5e7f9d8051801b7f437f9d8051801b7f5e7f828051801b7f797f828051801b7f8b7f5e803680517f8b7f94803680007f677f8b801b80367f827f55801b80367f947f9d8000801b7faf7f828000801b7fa67f5e7fe580517fa67f797fe580517f947f678000806c7fc17f5e7fe580517f827f70801b80367f827f8b801b80367f9d7f70801b80367f947f4c8000806c7faf7f4c8000806c
  | 10 => 0x80517f1f8000803680a27ece7faf808780877ee97faf808780907ed77fca805180637efb7fe5806c80637ee07fe5806c807e7ee07fe5806c807e7efb7fe5806c80a27ee97faf8087806c7f1f8000803680757ef27fca805180ab7ed77fca805180637f317fe5801b807e7f317fe5801b80a27f047faf803680877f1f7faf803680997efb7f94806c80a27f1f7faf803680907ef27fca805180757f0d7fca805180907f0d7fca805180b47ee07f94806c80b47efb7f94806c
  | 11 => 0x7faf80e180007fca7f5e813280517f797f79811780517f797f70812980367faf7f9d8105801b7f947f9d8120801b7f947f828120801b7f947f828105801b7f947f5e811780517f797f9480e180007fca7f8b810e80367faf7f55812980367faf7f9d80cf801b7fe57f8280cf801b7fe57f5e80fc80517fca7f7980e180517fca7f678105806c7f947f5e80e180517fca7f70810e80367faf7f8b80f380367faf7f7080f380367faf7f4c8120806c7f947f4c8105806c7f94
  | 12 => 0x80367fca80877fca80877fca80517fca80877fca80367fca80517fe580a27f94806c7faf80517fe5806c7faf806c7fca806c7faf806c7fe5806c7faf8051800080877fca80367fe580367fca80877fe580517fe580877f9480517fe580a27faf801b800080a27f94801b800080a27faf8036801b80a27f798036801b80877f79806c800080517f948036801b80877f9480517fe580877faf80517fe5806c7faf80517fe5806c7fca806c8000806c7f94806c800080517faf
  | 13 => 0x810e7ed77f3a80ea81447ebc7ee08117810e7ed77f048105815f7e867ee98120810e7ed77f1f810581297ea17f0d812981447ebc7efb811781297ef27f0d80f381297ef27ef280f381297ef27f2880d881297ea17f0d810e817a7ea17ed7810e810e7ed77f3a80cf81297ef27f2880bd81447ebc7efb80e1810e7ed77f1f80cf810e7ed77f0480ea81297ef27f0d80bd81447ebc7efb80fc810e7ed77f1f80ea81297ef27f0d80d881447ebc7ee080fc81297ef27ef280d8
  | 14 => 0x7ed7801b80ea7fdc7ebc8000811780097ed7801b81057ff77e86801b81207ff77ed7801b81057fdc7ea1803681297fca7ebc800081177fee7ef27fe580f380007ef27fe580f3801b7ef27fe580d880007ea18036810e7fe57ea17fe5810e801b7ed7801b80cf7ff77ef27fe580bd801b7ebc800080e180247ed7801b80cf80127ed7801b80ea80127ef27fe580bd80367ebc800080fc80097ed7801b80ea7ff77ef27fe580d8801b7ebc800080fc80247ef27fe580d88036
  | 15 => 0x80fc7efb7ef2812980fc7efb7ebc814480c67f167ef2812981327eaa7ea1817a80e17f167ef2812980fc7ee07ed7815f81177efb7ebc814480fc7f317ed7810e80e17f317ed7810e81177f167ed7810e80fc7ec57ed7815f814d7ec57e86815f80fc7ee07ef2812981177efb7ed7810e81177ec57ebc814480e17ee07ef2812980c67efb7ef2812980fc7efb7ed7810e81177ee07ebc814480e17efb7ef2812980fc7f167ed7810e80fc7ee07ebc814480e17f167ed7810e
  | 16 => 0x800080367faf80877faf80877fe580517faf8087800080367fca80517fca80a27fe5806c7fca80517fe5806c7fca806c7fe5806c7faf806c7fe5806c7faf80517faf80877fe58036800080367f9480877fca80517fe580877fca80517faf80a27fe5801b7fca80a27fe5801b7faf80a27faf80367fe580a27faf8036800080877f94806c801b80517faf80367fe580877fca80517fca80877fca80517fe5806c7fca80517fca806c7f94806c8000806c7f94806c80008051
  | 17 => 0x8036800080368051803680518036801b8036805180368000801b8036806c80368051801b801b80368051801b803680368051801b801b80518051801b8000805180368051801b801b80368000801b806c801b8036806c801b801b8036805180518000801b806c80368000801b805180517fe580518087801b7fe58051808780008000806c806c7fe57fe58051806c801b801b803680518036801b80368051801b801b8036803680368000806c806c80008000806c80518000
  | 18 => 0x7efb800981297fe57efb8009814480007f16802481297fe57eaa8024817a7fe57f16800981297fe57ee08024815f7fca7efb7fee814480007f317fd3810e801b7f317fee810e801b7f167fd3810e801b7ec5803f815f7fca7ec57fee815f801b7ee0802481297fe57efb7fee810e801b7ec58024814480007ee0803f81297fe57efb803f81297fe57efb8009810e801b7ee08009814480007efb802481297fe57f167fee810e801b7ee08024814480007f168009810e801b
  | 19 => 0x7fe57ef2802480c680007ebc7ff781207fe57ef2800980fc7fe57ea1800981177fe57ef2802480e17fca7ed7803680f380007ebc80128105801b7ed7800080f3801b7ed77fe5810e801b7ed7800080d87fca7ed7801b80f3801b7e867fe581297fe57ef2800980c6801b7ed77fe580d880007ebc7fdc81057fe57ef27fee80e17fe57ef27fee80fc801b7ed77fca80f380007ebc7ff781057fe57ef2800980e1801b7ed77fe580f380007ebc7fdc8120801b7ed77fca810e
  | 20 => 0x7ff77f04801b810e7ff77f04800081447fdc7f3a801b810e7fdc7ece801b815f7ff77f1f801b810e7fdc7f048036812980127ee980008144802d7f047fe5812980127f1f7fe58129802d7ee97fe581297fc17f048036812980127eb37fe5817a7fdc7f04801b810e80127ee97fe581297fdc7ee9800081447fc17f1f801b810e7fc17f3a801b810e7ff77f047fe581297ff77ee9800081447fdc7f1f801b810e80127f047fe581297fdc7f04800081447ff77f1f7fe58129
  | 21 => 0x7ed7810e81057f047ebc814481057f047ed7810e80ea7f3a7e86815f81567ece7ed7810e80ea7f1f7ea1812981207f047ebc814481057ee97ef2812980cf7f047ef2812980cf7f1f7ef2812980ea7ee97ea18129813b7f047ea1817a813b7eb37ed7810e81207f047ef2812981057ee97ebc8144813b7ee97ed7810e81207f1f7ed7810e81057f3a7ef2812981057f047ebc814481207ee97ed7810e81057f1f7ef2812980ea7f047ebc814481207f047ef2812980ea7f1f
  | 22 => 0x7fe5812980097efb8000814480097efb7fe5812980247f167fe5817a80247eaa7fe5812980097f167fca815f80247ee0800081447fee7efb801b810e7fd37f31801b810e7fee7f31801b810e7fd37f167fca815f803f7ec5801b815f7fee7ec57fe5812980247ee0801b810e7fee7efb8000814480247ec57fe58129803f7ee07fe58129803f7efb801b810e80097efb8000814480097ee07fe5812980247efb801b810e7fee7f168000814480247ee0801b810e80097f16
  | 23 => 0x7fca803680907f1f7fca808780907ece7fca808780907ee97fe5805180997ed77faf806c80a27efb7faf806c80bd7ee07faf806c80a27ee07faf806c80877efb7fca808780757ee97fca803680757f1f7fe5805180997ef27fe58051807e7ed78000801b806c7f318000801b80517f31801b8036805a7f04801b8036805a7f1f8000806c806c7efb801b8036803f7f1f7fe58051807e7ef27fe58051807e7f0d7fe5805180637f0d8000806c806c7ee08000806c80517efb
  | 24 => 0x7fca800080e17faf7f79805181327f5e7f79805181177f797faf803681297f707f94801b81057f9d7f94801b81207f9d7f94801b81207f827f94801b81057f827f79805181177f5e7fca800080e17f947faf8036810e7f8b7faf803681297f557fe5801b80cf7f9d7fe5801b80cf7f827fca805180fc7f5e7fca805180e17f797f94806c81057f677fca805180e17f5e7faf8036810e7f707faf803680f37f8b7faf803680f37f707f94806c81207f4c7f94806c81057f4c
  | 25 => 0x7ef27fe580fc80097ebc800080fc80097ef27fe580c680247ea17fe5813280247ef27fe580e180097ed77fca80fc80247ebc800081177fee7ed7801b80fc7fd37ed7801b80e17fee7ed7801b81177fd37ed77fca80fc803f7e86801b814d7fee7ef27fe580fc80247ed7801b81177fee7ebc8000811780247ef27fe580e1803f7ef27fe580c6803f7ed7801b80fc80097ebc8000811780097ef27fe580e180247ed7801b80fc7fee7ebc800080fc80247ed7801b80e18009
  | 26 => 0x800080367faf7f70805180367f5e7f70805180367f797f708036801b7f707f67801b80517f9d7f5e801b80517f9d7f43801b80517f827f5e801b80517f827f79805180367f5e7f8b800080367f947f8b8036801b7f8b7f678036801b7f557f82801b80007f9d7f94801b80007f827faf80517fe57f5e7fa680517fe57f797fa6806c80007f677f9480517fe57f5e7fc18036801b7f707f828036801b7f8b7f828036801b7f707f9d806c80007f4c7f94806c80007f4c7faf
  | 27 => 0x80367f7980367fca80367faf80367f7980367fca80367f79806c7f5e801b7faf801b7faf80517f9480367f9480517f94801b7f9480517f9480007faf80517f94801b7fca80367f79801b7f7980367fca806c7f79801b7faf80517f5e801b7faf806c7f5e80007fe580517f5e80007fe580877f5e7fe57fca80877f797fe57fca806c7faf80007f94806c7f797fe57fca80517f79801b7faf80517f94801b7faf80367f94801b7faf806c7f9480007f9480517faf80007f94
  | 28 => 0x80877faf8036800080517fe580877faf8036800080877faf80a27fca80517fca80517fca806c7fe5806c7fca806c7fe5806c7faf806c7fe580517faf806c7fe580367fe580877faf80877f948036800080877fe580517fca80a27faf80517fca80a27fca801b7fe580a27faf801b7fe580a27fe580367faf8087800080367faf8051801b806c7f9480877fe580367faf80877fca80517fca806c7fe580517fca806c7fca80517fca806c8000806c7f9480518000806c7f94
  | 29 => 0x7f7980517fca80007faf801b7f7980517fca80007f7980517f5e80367faf80367faf80367f94801b7f9480367f94801b7f9480517f94801b7faf80517f94801b7fca801b7f7980517f79806c7fca80007f79801b7faf80367f5e80517faf80367f5e80367fe5801b7f5e80517fe5801b7f5e801b7fca80517f7980007fca80517faf7fe57f94806c7f79801b7fca80517f7980367faf80367f94801b7faf80367f9480367faf80367f9480007f94806c7faf80007f94806c
  | 30 => 0x7fca80877fca80367fca80517fca80877fca80367fca80877f9480a27fe580517fe580517faf806c7fca806c7faf806c7fe5806c7faf806c800080517faf806c7fe580367fca80877fe580877fca80367f9480877fe580517faf80a27fe580517f9480a28000801b7faf80a28000801b7f7980a2801b80367f798087801b80367f9480518000806c7f948087801b80367faf80877fe580517faf806c7fe580517fca806c7fe580517f94806c8000806c7faf80518000806c
  | 31 => 0x80007fca805180907faf7fca80a280907faf7fca808780907fca7fe5809080997fe57faf806380a27fe57faf806380bd7fe57faf807e80a27fe57faf807e80877faf7fca80a2807580007fca806c80757fca7fe5807580997fca7fe580ab807e7fe580008063806c7fe58000807e80517faf801b80a2805a7faf801b8087805a7f9480008099806c7faf801b80a2803f7fca7fe58090807e7fca7fe58075807e7fca7fe5809080637f94800080b4806c7f94800080b48051
  | 32 => 0x810e801b7f047ff7814480007f047ff7810e801b7f3a7fdc815f801b7ece7fdc810e801b7f1f7ff7812980367f047fdc814480007ee9801281297fe57f04802d81297fe57f1f801281297fe57ee9802d812980367f047fc1817a7fe57eb38012810e801b7f047fdc81297fe57ee98012814480007ee97fdc810e801b7f1f7fc1810e801b7f3a7fc181297fe57f047ff7814480007ee97ff7810e801b7f1f7fdc81297fe57f048012814480007f047fdc81297fe57f1f7ff7
  | 33 => 0x803680007f1f805180877faf7ece80a280877faf7ee9808780517fca7ed78090806c7fe57efb8063806c7fe57ee08063806c7fe57ee0807e806c7fe57efb807e80877faf7ee980a2803680007f1f806c80517fca7ef2807580517fca7ed780ab801b7fe57f318063801b7fe57f31807e80367faf7f0480a280367faf7f1f8087806c7f947efb809980367faf7f1f80a280517fca7ef2809080517fca7f0d807580517fca7f0d8090806c7f947ee080b4806c7f947efb80b4
  | 34 => 0x80367fca7f7080e180367f797f70813280367f797f708117801b7faf7f67812980517f947f5e810580517f947f43812080517f947f5e812080517f947f79810580367f797f8b811780367fca7f8b80e1801b7faf7f67810e801b7faf7f82812980007fe57f9480cf80007fe57faf80cf7fe57fca7fa680fc7fe57fca7fa680e180007f947f9481057fe57fca7fc180e1801b7faf7f82810e801b7faf7f8280f3801b7faf7f9d80f380007f947f94812080007f947faf8105
  | 35 => 0x801b7ed77ff7810580007ebc7ff78105801b7ed77fdc80ea801b7e867fdc8156801b7ed77ff780ea80367ea17fdc812080007ebc801281057fe57ef2802d80cf7fe57ef2801280cf7fe57ef2802d80ea80367ea17fc1813b7fe57ea18012813b801b7ed77fdc81207fe57ef28012810580007ebc7fdc813b801b7ed77fc18120801b7ed77fc181057fe57ef27ff7810580007ebc7ff78120801b7ed77fdc81057fe57ef2801280ea80007ebc7fdc81207fe57ef27ff780ea
  | _ => 0x81297ef27efb80fc81447ebc7efb80fc81297ef27f1680c6817a7ea17eaa813281297ef27f1680e1815f7ed77ee080fc81447ebc7efb8117810e7ed77f3180fc810e7ed77f3180e1810e7ed77f168117815f7ed77ec580fc815f7e867ec5814d81297ef27ee080fc810e7ed77efb811781447ebc7ec5811781297ef27ee080e181297ef27efb80c6810e7ed77efb80fc81447ebc7ee0811781297ef27efb80e1810e7ed77f1680fc81447ebc7ee080fc810e7ed77f1680e1

def ptScaledRow : Nat := 0x8036800080368051803680518036801b8036805180368000801b8036806c80368051801b801b80368051801b803680368051801b801b80518051801b8000805180368051801b801b80368000801b806c801b8036806c801b801b8036805180518000801b806c80368000801b805180517fe580518087801b7fe58051808780008000806c806c7fe57fe58051806c801b801b803680518036801b80368051801b801b8036803680368000806c806c80008000806c80518000

def getRowSlot (row idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight row (Nat.mul 64 idx)) lowWordMask

def packTranslationScaled (ta tb tc te : Nat) : Nat :=
  let pa := Nat.add (Nat.mul 9 ta) 31616
  let pb := Nat.add (Nat.mul 9 tb) 31616
  let pc := Nat.add (Nat.mul 9 tc) 31616
  let pe := Nat.add (Nat.mul 9 te) 31616
  Nat.add pa (Nat.mul 65536 (Nat.add pb (Nat.mul 65536 (Nat.add pc (Nat.mul 65536 pe)))))

/-! ### Mask Decoding & Raw Monomial Stream -/

def maskToFinListAux : (d offset : Nat) → offset + d ≤ 23 → Nat → List (Fin 23)
  | 0, _, _, _ => []
  | d + 1, offset, _, mask =>
      let rest := maskToFinListAux d (Nat.succ offset) (by omega) (Nat.div mask 2)
      if Nat.beq (Nat.mod mask 2) 1 then ⟨offset, by omega⟩ :: rest else rest

def maskToFinList (mask : Nat) : List (Fin 23) :=
  maskToFinListAux 23 0 (by decide) mask

def decodeIsoWord (w : Nat) : Bool × Nat × Bool × Nat × Nat × SZOmegaEta :=
  let isStart := Nat.beq (Nat.land w 1) 1
  let mask := Nat.land (Nat.shiftRight w 1) 0x7FFFFF
  let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 24) 1) 1
  let mag := Nat.land (Nat.shiftRight w 25) 0xFFFFFFF
  let midx := Nat.land (Nat.shiftRight w 53) 63
  let ta := Nat.land (Nat.shiftRight w 59) 255
  let tb := Nat.land (Nat.shiftRight w 67) 255
  let tc := Nat.land (Nat.shiftRight w 75) 255
  let te := Nat.land (Nat.shiftRight w 83) 255
  (isStart, mask, isNeg, mag, midx, ⟨(128, ta), (128, tb), (128, tc), (128, te)⟩)

def isoChunkRawTerms : Nat → Nat → List (Bool × Nat × Nat)
  | 0, _ => []
  | k + 1, blob =>
      let w := Nat.land blob isoWordMask
      let rest := Nat.shiftRight blob 96
      let mask := Nat.land (Nat.shiftRight w 1) 0x7FFFFF
      let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 24) 1) 1
      let mag := Nat.land (Nat.shiftRight w 25) 0xFFFFFFF
      (isNeg, mag, mask) :: isoChunkRawTerms k rest

def isoChunksRawTerms : List (Nat × Nat) → List (Bool × Nat × Nat)
  | [] => []
  | (cnt, blob) :: cs => isoChunkRawTerms cnt blob ++ isoChunksRawTerms cs

def isoTreeRawTerms : IsoChunkTree → List (Bool × Nat × Nat)
  | .leaf cs => isoChunksRawTerms cs
  | .branch l r => isoTreeRawTerms l ++ isoTreeRawTerms r

def singletonRawTerms : List (Bool × Nat × Nat) :=
  singletonWeightsS.map fun (i, isNeg, mag) => (isNeg, mag, Nat.pow 2 i)

def pairGroupRawTerms : List (Bool × Nat × Nat) :=
  pairDistanceGroupsS.flatMap fun (_, _, _, pairs) =>
    pairs.map fun (i, j, isNeg, mag) =>
      (isNeg, mag, Nat.add (Nat.pow 2 i) (Nat.pow 2 j))

def rawTermsOf (it : IsoChunkTree) : List (Bool × Nat × Nat) :=
  singletonRawTerms ++ pairGroupRawTerms ++ isoTreeRawTerms it

/-! ### Fast `64`-Bit Planar Isometry Orbit Checker -/

def buildPackedAnchorPairs : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | d + 1, off, mask =>
      let rest := buildPackedAnchorPairs d (Nat.succ off) (Nat.div mask 2)
      if Nat.beq (Nat.mod mask 2) 1 then (off, getRowSlot ptScaledRow off) :: rest else rest

def extractPackedPair (target : Nat) :
    List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => .none
  | p :: ps =>
      if Nat.beq target p.2 then .some (p.1, ps)
      else
        match extractPackedPair target ps with
        | .none => .none
        | .some (w, rem) => .some (w, p :: rem)

def checkMaskPacked (row trPacked : Nat) : Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | d + 1, off, mask, rem =>
      let mHalf := Nat.div mask 2
      let nextOff := Nat.succ off
      if Nat.beq (Nat.mod mask 2) 0 then
        checkMaskPacked row trPacked d nextOff mHalf rem
      else
        let img := Nat.sub (Nat.add (getRowSlot row off) trPacked) packedQuadBias
        match extractPackedPair img rem with
        | .none => false
        | .some (_, rem') => checkMaskPacked row trPacked d nextOff mHalf rem'

def stepIsoChunk : Nat → Nat → Bool → List (Nat × Nat) → Nat → Nat →
    Option (Bool × List (Nat × Nat) × Nat × Nat)
  | 0, _, hasA, anc, nS, pS => .some (hasA, anc, nS, pS)
  | k + 1, blob, hasA, anc, nS, pS =>
      let w := Nat.land blob isoWordMask
      let rest := Nat.shiftRight blob 96
      let isStart := Nat.beq (Nat.land w 1) 1
      let mask := Nat.land (Nat.shiftRight w 1) 0x7FFFFF
      let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 24) 1) 1
      let mag := Nat.land (Nat.shiftRight w 25) 0xFFFFFFF
      let midx := Nat.land (Nat.shiftRight w 53) 63
      let ta := Nat.land (Nat.shiftRight w 59) 255
      let tb := Nat.land (Nat.shiftRight w 67) 255
      let tc := Nat.land (Nat.shiftRight w 75) 255
      let te := Nat.land (Nat.shiftRight w 83) 255
      let row := multActionRow midx
      let trPacked := packTranslationScaled ta tb tc te
      if isStart then
        if !(Nat.beq nS pS) then .none
        else
          let newA := buildPackedAnchorPairs 23 0 mask
          if !(checkMaskPacked row trPacked 23 0 mask newA) then .none
          else if isNeg then stepIsoChunk k rest true newA mag 0
          else stepIsoChunk k rest true newA 0 mag
      else
        if !hasA then .none
        else if !(checkMaskPacked row trPacked 23 0 mask anc) then .none
        else if isNeg then stepIsoChunk k rest true anc (Nat.add nS mag) pS
        else stepIsoChunk k rest true anc nS (Nat.add pS mag)

def checkIsoChunks : List (Nat × Nat) → Bool → List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _, nS, pS => Nat.beq nS pS
  | (cnt, blob) :: cs, hasA, anc, nS, pS =>
      match stepIsoChunk cnt blob hasA anc nS pS with
      | .none => false
      | .some (hasA', anc', nS', pS') => checkIsoChunks cs hasA' anc' nS' pS'

def checkIsoTree : IsoChunkTree → Bool
  | .leaf cs => checkIsoChunks cs false [] 0 0
  | .branch l r => if checkIsoTree l then checkIsoTree r else false

def checkIsoPath : List Bool → IsoChunkTree → Bool
  | [], t => checkIsoTree t
  | false :: bs, .branch l _ => checkIsoPath bs l
  | true :: bs, .branch _ r => checkIsoPath bs r
  | _ :: _, .leaf _ => false

theorem checkIsoPath_merge (p : List Bool) (it : IsoChunkTree)
    (hL : checkIsoPath (p ++ [false]) it = true)
    (hR : checkIsoPath (p ++ [true]) it = true) :
    checkIsoPath p it = true := by
  induction p generalizing it with
  | nil =>
      cases it with
      | leaf _ => cases hL
      | branch l r =>
          simp only [List.nil_append] at hL hR
          unfold checkIsoPath at hL hR
          unfold checkIsoPath at hL hR ⊢
          unfold checkIsoTree
          rw [hL, hR]
          rfl
  | cons b bs ih =>
      cases it with
      | leaf _ => cases b <;> cases hL
      | branch l r =>
          cases b
          · exact ih l hL hR
          · exact ih r hL hR

/-! ### Read-Only Bijective `PolyBucketTree` Equivalence Checker -/

def lookupBucketWord (targetTail : Nat) : Nat → Nat → Option (Bool × Nat × Nat)
  | 0, _ => .none
  | k + 1, blob =>
      let w := Nat.land blob lowWordMask
      let tailIdx := Nat.land w 1023
      if Nat.beq tailIdx targetTail then
        let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 10) 1) 1
        let mag := Nat.land (Nat.shiftRight w 11) 0x1FFFFFFF
        let seqIdx := Nat.shiftRight w 40
        .some (isNeg, mag, seqIdx)
      else
        lookupBucketWord targetTail k (Nat.shiftRight blob 64)

def lookupPolyTree : Nat → Nat → PolyBucketTree → Option (Bool × Nat × Nat)
  | _, _, .zero => .none
  | 0, hi, .leaf cnt blob => lookupBucketWord hi cnt blob
  | d + 1, m, .branch l r =>
      if Nat.beq (Nat.mod m 2) 0 then lookupPolyTree d (Nat.div m 2) l
      else lookupPolyTree d (Nat.div m 2) r
  | _, _, _ => .none

def checkRawListEquivOf (pt : PolyBucketTree) : List (Bool × Nat × Nat) → Nat → Option Nat
  | [], idx => .some idx
  | (isNeg, mag, mask) :: rest, idx =>
      if !(Nat.ble mask 0x7FFFFF) then .none
      else
        match lookupPolyTree 13 mask pt with
        | .none => .none
        | .some (fNeg, fMag, fIdx) =>
            if Bool.and (Bool.beq isNeg fNeg) (Bool.and (Nat.beq mag fMag) (Nat.beq idx fIdx)) then
              checkRawListEquivOf pt rest (Nat.succ idx)
            else .none

def checkBaseRawEquiv : Option Nat :=
  checkRawListEquivOf coupledSpindlePolyTree (singletonRawTerms ++ pairGroupRawTerms) 0

def checkEquivChunkOf (pt : PolyBucketTree) : Nat → Nat → Nat → Option Nat
  | 0, _, idx => .some idx
  | k + 1, blob, idx =>
      let w := Nat.land blob isoWordMask
      let rest := Nat.shiftRight blob 96
      let mask := Nat.land (Nat.shiftRight w 1) 0x7FFFFF
      let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 24) 1) 1
      let mag := Nat.land (Nat.shiftRight w 25) 0xFFFFFFF
      match lookupPolyTree 13 mask pt with
      | .none => .none
      | .some (fNeg, fMag, fIdx) =>
          if Bool.and (Bool.beq isNeg fNeg) (Bool.and (Nat.beq mag fMag) (Nat.beq idx fIdx)) then
            checkEquivChunkOf pt k rest (Nat.succ idx)
          else .none

def checkEquivChunksOf (pt : PolyBucketTree) : List (Nat × Nat) → Nat → Option Nat
  | [], idx => .some idx
  | (cnt, blob) :: cs, idx =>
      match checkEquivChunkOf pt cnt blob idx with
      | .none => .none
      | .some idx' => checkEquivChunksOf pt cs idx'

def checkEquivTreeOf (pt : PolyBucketTree) : IsoChunkTree → Nat → Option Nat
  | .leaf cs, idx => checkEquivChunksOf pt cs idx
  | .branch l r, idx =>
      match checkEquivTreeOf pt l idx with
      | .none => .none
      | .some idx' => checkEquivTreeOf pt r idx'

def checkEquivPathOf (pt : PolyBucketTree) : List Bool → IsoChunkTree → Nat → Option Nat
  | [], t, idx => checkEquivTreeOf pt t idx
  | false :: bs, .branch l _, idx => checkEquivPathOf pt bs l idx
  | true :: bs, .branch _ r, idx => checkEquivPathOf pt bs r idx
  | _ :: _, .leaf _, _ => .none

def checkEquivPath (p : List Bool) (it : IsoChunkTree) (idx : Nat) : Option Nat :=
  checkEquivPathOf coupledSpindlePolyTree p it idx

theorem checkEquivPath_merge (p : List Bool) (it : IsoChunkTree) (i0 i1 i2 : Nat)
    (hL : checkEquivPath (p ++ [false]) it i0 = .some i1)
    (hR : checkEquivPath (p ++ [true]) it i1 = .some i2) :
    checkEquivPath p it i0 = .some i2 := by
  unfold checkEquivPath at hL hR ⊢
  induction p generalizing it with
  | nil =>
      cases it with
      | leaf _ => cases hL
      | branch l r =>
          simp only [List.nil_append] at hL hR
          unfold checkEquivPathOf at hL hR
          unfold checkEquivPathOf at hL hR ⊢
          unfold checkEquivTreeOf
          rw [hL]
          exact hR
  | cons b bs ih =>
      cases it with
      | leaf _ => cases b <;> cases hL
      | branch l r =>
          cases b
          · exact ih l hL hR
          · exact ih r hL hR

/-- Verifies that every leaf in `PolyBucketTree` has strictly increasing `10`-bit `tailIdx < 1024`,
positive magnitude `< 2^29`, and returns `(entryCount, totalAbsMag)`. -/
def checkBucketWordsWF : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, cntAcc, absAcc => .some (cntAcc, absAcc)
  | k + 1, blob, minTail, cntAcc, absAcc =>
      let w := Nat.land blob lowWordMask
      let rest := Nat.shiftRight blob 64
      let tailIdx := Nat.land w 1023
      let mag := Nat.land (Nat.shiftRight w 11) 0x1FFFFFFF
      if Bool.and (Nat.ble minTail tailIdx)
           (Bool.and (Nat.ble tailIdx 1023)
             (Bool.and (Nat.ble 1 mag) (Nat.ble mag 0x1FFFFFFF))) then
        checkBucketWordsWF k rest (Nat.succ tailIdx) (Nat.succ cntAcc) (Nat.add absAcc mag)
      else .none

def checkPolyTreeWF : Nat → PolyBucketTree → Option (Nat × Nat)
  | _, .zero => .some (0, 0)
  | 0, .leaf cnt blob => checkBucketWordsWF cnt blob 0 0 0
  | d + 1, .branch l r =>
      match checkPolyTreeWF d l, checkPolyTreeWF d r with
      | .some (cL, aL), .some (cR, aR) => .some (Nat.add cL cR, Nat.add aL aR)
      | _, _ => .none
  | _, _ => .none

/-! ### `13`-Bit Core + `10`-Bit (`40`-Bit-Lane) SWAR GMP Fast Zeta Bound Verifier -/

inductive SwarVecTree where
  | zero : SwarVecTree
  | leaf : Nat → SwarVecTree
  | branch : SwarVecTree → SwarVecTree → SwarVecTree

def unpackBucketSwar : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, pAcc, nAcc => (pAcc, nAcc)
  | k + 1, blob, pAcc, nAcc =>
      let w := Nat.land blob lowWordMask
      let rest := Nat.shiftRight blob 64
      let tailIdx := Nat.land w 1023
      let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 10) 1) 1
      let mag := Nat.land (Nat.shiftRight w 11) 0x1FFFFFFF
      let sh := Nat.shiftLeft mag (Nat.mul 40 tailIdx)
      if isNeg then unpackBucketSwar k rest pAcc (Nat.add nAcc sh)
      else unpackBucketSwar k rest (Nat.add pAcc sh) nAcc

def repeatLaneSwar (u : Nat) : Nat :=
  let sA := Nat.lor u (Nat.shiftLeft u 40)
  let sB := Nat.lor sA (Nat.shiftLeft sA 80)
  let sC := Nat.lor sB (Nat.shiftLeft sB 160)
  let sD := Nat.lor sC (Nat.shiftLeft sC 320)
  let sE := Nat.lor sD (Nat.shiftLeft sD 640)
  let sF := Nat.lor sE (Nat.shiftLeft sE 1280)
  let sG := Nat.lor sF (Nat.shiftLeft sF 2560)
  let sH := Nat.lor sG (Nat.shiftLeft sG 5120)
  let sI := Nat.lor sH (Nat.shiftLeft sH 10240)
  Nat.lor sI (Nat.shiftLeft sI 20480)

def laneBiasSwar : Nat := Nat.shiftLeft 1 38
def zeroVecSwar : Nat := repeatLaneSwar laneBiasSwar
def hiBitVecSwar : Nat := repeatLaneSwar (Nat.shiftLeft 1 39)
def deltaVecSwar (B : Nat) : Nat := repeatLaneSwar (Nat.sub (Nat.sub laneBiasSwar 1) B)

def stepMaskSwarAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | f + 1, stride, acc =>
      stepMaskSwarAux f (Nat.mul 2 stride) (Nat.lor acc (Nat.shiftLeft acc stride))

def stepMaskSwar (k : Nat) : Nat :=
  let blockBits := Nat.mul 40 (Nat.shiftLeft 1 k)
  stepMaskSwarAux (Nat.sub 9 k) (Nat.mul 2 blockBits) (Nat.sub (Nat.shiftLeft 1 blockBits) 1)

def zetaSwarStep (zVec w k : Nat) : Nat :=
  let m := stepMaskSwar k
  let sh := Nat.mul 40 (Nat.shiftLeft 1 k)
  Nat.sub (Nat.add w (Nat.shiftLeft (Nat.land w m) sh)) (Nat.shiftLeft (Nat.land zVec m) sh)

def runZetaSwar (zVec w : Nat) : Nat :=
  let w := zetaSwarStep zVec w 0
  let w := zetaSwarStep zVec w 1
  let w := zetaSwarStep zVec w 2
  let w := zetaSwarStep zVec w 3
  let w := zetaSwarStep zVec w 4
  let w := zetaSwarStep zVec w 5
  let w := zetaSwarStep zVec w 6
  let w := zetaSwarStep zVec w 7
  let w := zetaSwarStep zVec w 8
  zetaSwarStep zVec w 9

def toSwarVecTree (zV : Nat) : PolyBucketTree → SwarVecTree
  | .zero => .zero
  | .leaf cnt blob =>
      match unpackBucketSwar cnt blob 0 0 with
      | (posV, negV) => .leaf (Nat.sub (Nat.add zV posV) negV)
  | .branch l r => .branch (toSwarVecTree zV l) (toSwarVecTree zV r)

def addSwarVecTree (zV : Nat) : SwarVecTree → SwarVecTree → SwarVecTree
  | t, .zero => t
  | .zero, t => t
  | .leaf a, .leaf b => .leaf (Nat.sub (Nat.add a b) zV)
  | .branch lA rA, .branch lB rB =>
      .branch (addSwarVecTree zV lA lB) (addSwarVecTree zV rA rB)
  | t, _ => t

def sliceSwarSubtree (zV : Nat) : Nat → Nat → PolyBucketTree → SwarVecTree
  | _, _, .zero => .zero
  | 0, _, sub => toSwarVecTree zV sub
  | d + 1, p, .branch l r =>
      let vl := sliceSwarSubtree zV d (Nat.div p 2) l
      if Nat.beq (Nat.mod p 2) 0 then vl
      else addSwarVecTree zV vl (sliceSwarSubtree zV d (Nat.div p 2) r)
  | _, _, _ => .zero

def coreTrisAt : Nat → List (Nat × Nat)
  | 0 => [(1, 6), (2, 5), (2, 14)]
  | 1 => [(4, 8), (4, 21)]
  | 2 => [(3, 4), (5, 9), (9, 13), (13, 15), (14, 15)]
  | 3 => [(4, 12), (6, 7), (6, 20), (7, 10), (10, 22), (18, 20), (18, 22)]
  | 4 => [(11, 19), (12, 19), (16, 21)]
  | 5 => [(7, 8)]
  | _ => []

def tailOnlyTris : List (Nat × Nat × Nat) := [(1, 7, 8), (2, 3, 5), (3, 4, 5)]

def tailBitOneHiMask (hiV b : Nat) : Nat :=
  Nat.sub hiV (Nat.land hiV (stepMaskSwar b))

def baseValidTailHiMask (hiV : Nat) : Nat :=
  tailOnlyTris.foldl (fun valid (a, b, c) =>
    let bad := Nat.land (tailBitOneHiMask hiV a)
                 (Nat.land (tailBitOneHiMask hiV b) (tailBitOneHiMask hiV c))
    Nat.sub valid (Nat.land valid bad)) hiV

def applyForbidHiMask (hiV : Nat) (fv : List Nat) (fp : List (Nat × Nat)) (baseValid : Nat) : Nat :=
  let afterVerts := fv.foldl (fun acc u =>
    if Nat.ble 13 u then
      Nat.sub acc (Nat.land acc (tailBitOneHiMask hiV (Nat.sub u 13)))
    else acc) baseValid
  fp.foldl (fun acc (a, b) =>
    if Bool.and (Nat.ble 13 a) (Nat.ble 13 b) then
      let bad := Nat.land (tailBitOneHiMask hiV (Nat.sub a 13))
                   (tailBitOneHiMask hiV (Nat.sub b 13))
      Nat.sub acc (Nat.land acc bad)
    else acc) afterVerts

def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memNatList x ys

def advanceForbidPairs (v : Nat) : List (Nat × Nat) → List Nat → List Nat
  | [], acc => acc
  | (a, b) :: rest, acc =>
      if Nat.beq v a then advanceForbidPairs v rest (b :: acc)
      else advanceForbidPairs v rest acc

def filterPairsAfter (v : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (a, b) :: rest =>
      if Nat.ble a v then filterPairsAfter v rest else (a, b) :: filterPairsAfter v rest

def initBasePrefixState : Nat → Nat → Nat → List Nat → List (Nat × Nat) →
    Option (List Nat × List (Nat × Nat))
  | 0, _, _, fv, fp => .some (fv, fp)
  | d + 1, v, pref, fv, fp =>
      let cleanFp := filterPairsAfter v fp
      if Nat.beq (Nat.mod pref 2) 0 then
        initBasePrefixState d (Nat.succ v) (Nat.div pref 2) fv cleanFp
      else if memNatList v fv then .none
      else
        initBasePrefixState d (Nat.succ v) (Nat.div pref 2)
          (advanceForbidPairs v fp fv) (List.append (coreTrisAt v) cleanFp)

def checkSwarHybrid (zV hiV dV baseValid : Nat) :
    Nat → Nat → List Nat → List (Nat × Nat) → SwarVecTree → Bool
  | 0, _, fv, fp, .zero =>
      Nat.beq (Nat.land (Nat.add zV dV) (applyForbidHiMask hiV fv fp baseValid)) 0
  | 0, _, fv, fp, .leaf w =>
      Nat.beq (Nat.land (Nat.add (runZetaSwar zV w) dV)
        (applyForbidHiMask hiV fv fp baseValid)) 0
  | _ + 1, _, _, _, .zero => true
  | d + 1, v, fv, fp, .branch l r =>
      let cleanFp := filterPairsAfter v fp
      if !(checkSwarHybrid zV hiV dV baseValid d (Nat.succ v) fv cleanFp l) then false
      else if memNatList v fv then true
      else
        checkSwarHybrid zV hiV dV baseValid d (Nat.succ v)
          (advanceForbidPairs v fp fv) (List.append (coreTrisAt v) cleanFp)
          (addSwarVecTree zV r l)
  | _, _, _, _, _ => false

def checkBaseSliceOf (pt : PolyBucketTree) (B basePref : Nat) : Bool :=
  match initBasePrefixState 4 0 basePref [] [] with
  | .none => true
  | .some (fv, fp) =>
      let zV := zeroVecSwar
      let hiV := hiBitVecSwar
      let dV := deltaVecSwar B
      checkSwarHybrid zV hiV dV (baseValidTailHiMask hiV) 9 4 fv fp
        (sliceSwarSubtree zV 4 basePref pt)

def checkBaseSlice (B basePref : Nat) : Bool :=
  checkBaseSliceOf coupledSpindlePolyTree B basePref

def checkBaseSliceListOf (pt : PolyBucketTree) (B : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
      match checkBaseSliceOf pt B p with
      | true => checkBaseSliceListOf pt B ps
      | false => false

def checkBaseSliceList (B : Nat) (ps : List Nat) : Bool :=
  checkBaseSliceListOf coupledSpindlePolyTree B ps

theorem checkBaseSliceList_append {B : Nat} {xs ys : List Nat}
    (hx : checkBaseSliceList B xs = true) (hy : checkBaseSliceList B ys = true) :
    checkBaseSliceList B (xs ++ ys) = true := by
  unfold checkBaseSliceList at hx hy ⊢
  induction xs with
  | nil => simpa only [List.nil_append] using hy
  | cons p ps ih =>
      rw [List.cons_append]
      unfold checkBaseSliceListOf at hx ⊢
      revert hx
      cases checkBaseSliceOf coupledSpindlePolyTree B p
      · intro hx; cases hx
      · intro hx; exact ih hx

end

end TruthMines.UnitEquilateralTriangleDensity
