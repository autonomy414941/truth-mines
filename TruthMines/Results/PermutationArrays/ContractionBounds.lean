module

public import TruthMines.Results.PermutationArrays.ContractionCurves
public import TruthMines.Results.PermutationArrays.SplitHyperbolas
public import TruthMines.Results.PermutationArrays.OcticParabolas
import Mathlib.Data.Fin.VecNotation

/-!
# Permutation array lower bounds one below a prime

See `Contraction.md` for the comparison and construction. The coefficients
here and in `OcticParabolas.lean` suffice to reconstruct all rows. Kernel evaluation
checks the field tests, including the diagonal and both orders of each pair.
The comparison values are from Bereg, Miah and Islam, Table 1 of
*Efficient Decoding of Permutation Arrays in the Hamming Metric*.
-/

@[expose] public section

open Function Fintype

namespace TruthMines.Results.PermutationArrays.Contraction

private theorem split_prime {p m n : ℕ} [Fact p.Prime] (h g : ℕ)
    (s c : Fin m → ZMod p) (a : Bool → Fin n → ZMod p)
    (hk : 3 ≤ p := by decide)
    (hn : 2 * h = p - 1 := by decide)
    (ho : (-1 : ZMod p) ≠ 1 := by decide +kernel)
    (hg : (g : ZMod p) ^ h = -1 := by decide +kernel)
    (hs : ∀ i, s i = 1 ∨ s i = -1 := by decide +kernel)
    (hc : ∀ i, c i ≠ 0 := by decide +kernel)
    (hi : ∀ i j, s i = s j → c i ^ 2 = c j ^ 2 → i = j := by decide +kernel)
    (hd : ∀ i j, Blocks h (s i) (s j) (c i) (c j) := by decide +kernel)
    (ha : ∀ b j, a b j ≠ 0 := by decide +kernel)
    (ai : ∀ b j k, a b j ^ 2 = a b k ^ 2 → j = k := by decide +kernel)
    (ad : ∀ i b j, Blocks h (s i) (if b then 1 else -1) (c i) (a b j) := by decide +kernel) :
    HasArray (p - 1) ((m + 1) * h + n) := by
  simpa only [ZMod.card, card_fin, Nat.succ_mul, add_assoc, add_comm n h] using
    split_hyperbola_bound (by rw [ZMod.card]; exact hk) (by rw [ZMod.card]; exact hn)
      ho g hg s c hs hc hi hd a ha ai ad

section

private local instance : Fact (Nat.Prime 311) := ⟨by decide +kernel⟩

private def roots311 : Fin 13 → ZMod 311 :=
  ![1, 33, 35, 37, 51, 125, 142, 32, 79, 98, 103, 106, 124]

private def extra311 (b : Bool) : Fin 9 → ZMod 311 :=
  if b then ![1, 33, 35, 37, 51, 125, 142, 68, 91]
  else ![32, 79, 98, 103, 106, 124, 22, 77, 100]

theorem length310 : HasArray 310 2179 :=
  split_prime 155 17 (fun i => if i.val < 7 then 1 else -1) roots311 extra311

end

section

private local instance : Fact (Nat.Prime 347) := ⟨by decide +kernel⟩

private def parabolaCoeffs : Fin 8 → ZMod 347 := ![1, 4, 16, 64, 256, 330, 279, 75]

private def spareCoeffs : Fin 2 → ZMod 347 := ![87, 282]

theorem length346 : HasArray 346 2772 := by
  have hd : ∀ i j, (parabolaCoeffs i * (parabolaCoeffs i + 4 * parabolaCoeffs j)) ^ 173 = -1 :=
    by decide +kernel
  have ad : ∀ i j, (parabolaCoeffs i * (parabolaCoeffs i + 4 * spareCoeffs j)) ^ 173 = -1 :=
    by decide +kernel
  have hk : 3 ≤ card (ZMod 347) := by rw [ZMod.card]; decide
  have hn : 2 * 173 = card (ZMod 347) - 1 := by rw [ZMod.card]
  have ho : (-1 : ZMod 347) ≠ 1 := by decide +kernel
  simpa only [ZMod.card, card_fin] using
    parabola_bound hk hn ho (by decide +kernel)
      parabolaCoeffs (by decide +kernel) (by unfold Injective; decide +kernel) (by decide +kernel)
      (fun i j => nonsquare_of_pow hn ho (hd i j))
      spareCoeffs (by decide +kernel) (by unfold Injective; decide +kernel) (by decide +kernel)
      (by decide +kernel) (fun i j => nonsquare_of_pow hn ho (ad i j))

end

section

private local instance : Fact (Nat.Prime 563) := ⟨by decide +kernel⟩

private def hyperbolaCoeffs : Fin 8 → ZMod 563 := ![1, 157, 440, 394, 562, 406, 123, 169]

private def reciprocalCoeffs : Fin 12 → ZMod 563 :=
  ![1, 157, 440, 394, 562, 406, 123, 169, 96, 104, 459, 467]

theorem length562 : HasArray 562 4508 := by
  have hd : ∀ i j, (hyperbolaCoeffs i * (hyperbolaCoeffs i - 4 * hyperbolaCoeffs j)) ^ 281 = -1 :=
    by decide +kernel
  have ad : ∀ i j, (hyperbolaCoeffs i * (hyperbolaCoeffs i - 4 * reciprocalCoeffs j)) ^ 281 = -1 :=
    by decide +kernel
  have hk : 3 ≤ card (ZMod 563) := by rw [ZMod.card]; decide
  have hn : 2 * 281 = card (ZMod 563) - 1 := by rw [ZMod.card]
  have ho : (-1 : ZMod 563) ≠ 1 := by decide +kernel
  simpa only [ZMod.card, card_fin] using
    hyperbola_bound hk hyperbolaCoeffs (by decide +kernel) (by unfold Injective; decide +kernel)
      (fun i j => nonsquare_of_pow hn ho (hd i j))
      reciprocalCoeffs (by decide +kernel) (by unfold Injective; decide +kernel)
      (fun i j => nonsquare_of_pow hn ho (ad i j))

end

section

private local instance : Fact (Nat.Prime 547) := ⟨by decide +kernel⟩

private def roots547 : Fin 14 → ZMod 547 :=
  ![1, 78, 166, 172, 192, 202, 203, 263, 26, 52, 64, 69, 194, 241]

private def extra547 (b : Bool) : Fin 8 → ZMod 547 :=
  if b then ![1, 78, 166, 172, 192, 202, 203, 263]
  else ![26, 52, 64, 69, 194, 241, 129, 258]

theorem length546 : HasArray 546 4103 :=
  split_prime 273 2 (fun i => if i.val < 8 then 1 else -1) roots547 extra547

end

section

private local instance : Fact (Nat.Prime 557) := ⟨by decide +kernel⟩

private def roots557 : Fin 19 → ZMod 557 :=
  ![1, 22, 43, 73, 143, 160, 168, 178, 196, 19, 40, 68, 115, 139, 155, 175, 255, 260, 265]

private def extra557 (b : Bool) : Fin 16 → ZMod 557 :=
  if b then ![1, 22, 43, 73, 143, 160, 168, 178, 196, 10, 17, 65, 144, 174, 183, 203]
  else ![19, 40, 68, 115, 139, 155, 175, 255, 260, 265, 42, 49, 121, 150, 234, 273]

theorem length556 : HasArray 556 5576 :=
  split_prime 278 2 (fun i => if i.val < 9 then 1 else -1) roots557 extra557

end

section

private local instance : Fact (Nat.Prime 587) := ⟨by decide +kernel⟩

private def roots587 : Fin 18 → ZMod 587 :=
  ![1, 6, 30, 76, 154, 180, 183, 235, 236, 26, 62, 99, 105, 156, 193, 215, 276, 277]

private def extra587 (b : Bool) : Fin 9 → ZMod 587 :=
  if b then ![1, 6, 30, 76, 154, 180, 183, 235, 236]
  else ![26, 62, 99, 105, 156, 193, 215, 276, 277]

theorem length586 : HasArray 586 5576 :=
  split_prime 293 2 (fun i => if i.val < 9 then 1 else -1) roots587 extra587

end

section

private local instance : Fact (Nat.Prime 599) := ⟨by decide +kernel⟩

private def roots599 : Fin 16 → ZMod 599 :=
  ![1, 71, 199, 212, 214, 234, 248, 260, 49, 50, 75, 110, 115, 179, 205, 232]

private def extra599 (b : Bool) : Fin 11 → ZMod 599 :=
  if b then ![1, 71, 199, 212, 214, 234, 248, 260, 77, 136, 168]
  else ![49, 50, 75, 110, 115, 179, 205, 232, 31, 45, 66]

theorem length598 : HasArray 598 5094 :=
  split_prime 299 7 (fun i => if i.val < 8 then 1 else -1) roots599 extra599

end

/-- Strict improvements on Table 1 at eight different lengths. -/
theorem contraction_bounds :
    (1624 < 1642 ∧ HasArray 232 1642) ∧
    (2170 < 2179 ∧ HasArray 310 2179) ∧
    (2415 < 2772 ∧ HasArray 346 2772) ∧
    (3822 < 4103 ∧ HasArray 546 4103) ∧
    (3892 < 5576 ∧ HasArray 556 5576) ∧
    (3934 < 4508 ∧ HasArray 562 4508) ∧
    (4680 < 5576 ∧ HasArray 586 5576) ∧
    (4784 < 5094 ∧ HasArray 598 5094) :=
  ⟨⟨by decide, Octic.bound⟩, ⟨by decide, length310⟩, ⟨by decide, length346⟩,
   ⟨by decide, length546⟩, ⟨by decide, length556⟩, ⟨by decide, length562⟩,
   ⟨by decide, length586⟩, ⟨by decide, length598⟩⟩

end TruthMines.Results.PermutationArrays.Contraction
