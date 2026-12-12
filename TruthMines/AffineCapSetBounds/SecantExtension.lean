import TruthMines.AffineCapSetBounds.ReflectionAndExtendedProducts

/-!
# An affine secant extension of Hill's cap

Partition the 112 points into two colours. We exhibit another cap of size 42,
disjoint from Hill's cap, hit only by bichromatic secants. The secants of
the 42-cap may meet either colour. The three-piece product accommodates
this asymmetry.
-/

namespace TruthMines.AffineCapSetBounds.SecantExtension

/-- A base-three point code is present exactly when its bit is set. -/
def codes (xs : List ℕ) (c : Fin 729) : Bool :=
  (xs.foldl (fun (n : ℕ) k => n ||| (1 <<< k)) 0).testBit c.val

namespace Hill

/-- Two colour labels in {0, 1, 2} index a box by 3i+j. Labels 1 and 2
are colours on Hill's cap, and 0 marks an extension. The single-colouring
construction below uses just the first label and discards extensions in
the second. The full table is certified in `HillColourings`. -/
def addresses : Fin 9 → List ℕ
  | 0 => [8, 51, 119, 140, 342, 347, 363, 380, 419, 440, 490, 538, 552, 591, 624, 663,
          682]
  | 1 => [4, 102, 196, 235, 237, 294, 296, 310, 311, 345, 366, 382, 383, 385, 417, 532,
          587, 592, 603, 604, 606, 657, 664, 726]
  | 2 => [67, 99, 171, 236, 247, 307, 314, 348, 367, 494, 533, 537, 550, 660, 661, 681,
          725, 727]
  | 3 => [4, 6, 45, 175, 189, 235, 237, 248, 292, 294, 296, 311, 343, 383, 385, 436,
          486, 492, 603, 604, 622, 657, 721, 726]
  | 4 => [13, 14, 16, 17, 31, 32, 34, 35, 100, 126, 144, 172, 181, 182, 195, 198,
          219, 222, 234, 255, 258, 271, 272, 306, 315, 325, 326, 327, 330, 374, 376, 392,
          394, 446, 448, 498, 501, 514, 515, 558, 568, 569, 570, 573, 608, 616, 620, 634,
          638, 688, 692, 724, 728]
  | 5 => [141, 192]
  | 6 => [48, 99, 120, 125, 142, 171, 236, 238, 247, 348, 349, 386, 494, 537, 660, 679,
          681, 727]
  | 7 => [288, 549]
  | 8 => [22, 23, 25, 26, 58, 59, 61, 62, 91, 92, 101, 111, 114, 117, 138, 153,
          173, 207, 225, 264, 267, 279, 298, 299, 364, 368, 400, 404, 406, 407, 408, 411,
          454, 458, 472, 476, 482, 484, 507, 510, 522, 531, 541, 542, 610, 644, 646, 649,
          650, 651, 654, 698, 700, 716, 718]

def pred (i : Fin 9) := codes (addresses i)

end Hill

private def redCode (c : Fin 729) := Hill.pred 4 c || Hill.pred 5 c
private def blueCode (c : Fin 729) := Hill.pred 7 c || Hill.pred 8 c
private def extraCode (c : Fin 729) := Hill.pred 1 c || Hill.pred 2 c

def red := liftSix redCode
def blue := liftSix blueCode
def extra := liftSix extraCode

theorem red_card : red.card = 55 := by rw [red, card_liftSix]; decide
theorem blue_card : blue.card = 57 := by rw [blue, card_liftSix]; decide
theorem extra_card : extra.card = 42 := by rw [extra, card_liftSix]; decide

theorem red_blue : Disjoint red blue := disjoint_liftSix (by decide)
theorem red_extra : Disjoint red extra := disjoint_liftSix (by decide)
theorem blue_extra : Disjoint blue extra := disjoint_liftSix (by decide)

theorem partition : red ∪ blue = hillCap := by
  have check : allSix (fun c =>
      (redCode c || blueCode c) == (predHillSparse c || predEvenCube c)) = true := by decide
  rw [red, blue, union_liftSix, hillCap, hillSparseSet, evenCubeSet, union_liftSix]
  exact congrArg liftSix (funext fun c => eq_of_beq ((allSix_eq_true_iff _).mp check c))

def checkSecants (p q : Fin 729 → Bool) : Bool :=
  (collectSix p).all fun a =>
    (collectSix p).all fun b => a == b || !(q (negSumSix a b))

lemma third_code {x y z : TernarySpace 6} (hs : x + y + z = 0) :
    negSumSix (encodeSix x) (encodeSix y) = encodeSix z := by
  apply decodeSix_injective
  rw [decodeSix_negSumSix, decodeSix_encodeSix, decodeSix_encodeSix, decodeSix_encodeSix]
  exact (eq_neg_of_add_eq_zero_right hs).symm

theorem checkSecants_sound {p q : Fin 729 → Bool} (h : checkSecants p q = true)
    {x y z : TernarySpace 6} (hx : x ∈ liftSix p) (hy : y ∈ liftSix p)
    (hz : z ∈ liftSix q) (hs : x + y + z = 0) : x = y := by
  have hx' := mem_collectSix.mpr (mem_liftSix.mp hx)
  have hy' := mem_collectSix.mpr (mem_liftSix.mp hy)
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp h _ hx') _ hy'
  rw [third_code hs, mem_liftSix.mp hz] at hxy
  have hc : encodeSix x = encodeSix y := by simpa using hxy
  exact Function.LeftInverse.injective decodeSix_encodeSix hc

set_option maxHeartbeats 2000000 in
theorem extra_cap : IsCapSet extra := by
  have h : checkSecants extraCode extraCode = true := by decide +kernel
  intro x hx y hy z hz hs
  obtain rfl := checkSecants_sound h hx hy hz hs
  exact ⟨rfl, (ternarySpace_eq_of_two_add_eq_zero hs).symm⟩

private theorem avoid {p : Fin 729 → Bool} (h : checkSecants p extraCode = true)
    (hd : Disjoint (liftSix p) extra) :
    ∀ x ∈ liftSix p, ∀ y ∈ liftSix p, ∀ z ∈ extra, x + y + z ≠ 0 := by
  intro x hx y hy z hz hs
  obtain rfl := checkSecants_sound h hx hy hz hs
  obtain rfl := ternarySpace_eq_of_two_add_eq_zero hs
  exact Finset.disjoint_left.mp hd hx hz

set_option maxHeartbeats 3000000 in
theorem avoid_red : ∀ x ∈ red, ∀ y ∈ red, ∀ z ∈ extra, x + y + z ≠ 0 :=
  avoid (p := redCode) (by decide +kernel) red_extra

set_option maxHeartbeats 3000000 in
theorem avoid_blue : ∀ x ∈ blue, ∀ y ∈ blue, ∀ z ∈ extra, x + y + z ≠ 0 :=
  avoid (p := blueCode) (by decide +kernel) blue_extra

end TruthMines.AffineCapSetBounds.SecantExtension
