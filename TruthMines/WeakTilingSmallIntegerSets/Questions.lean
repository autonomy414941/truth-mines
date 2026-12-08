import TruthMines.Frontier
import TruthMines.WeakTilingSmallIntegerSets.SevenPointTiles

/-! # Weak tiles of at most seven elements and anchored divisors in cyclic groups -/

set_option autoImplicit false

namespace TruthMines.WeakTilingSmallIntegerSets

/-- Every nonempty subset of `ZMod N` of size at most `7` that weakly tiles `ZMod N`
also tiles `ZMod N` properly. -/
@[open_question, search_keys "weak tiling" "Kolountzakis-Lev-Matolcsi Problem 4.2" "seven integers" "cyclic group"]
def CyclicWeakTilesAtMostSeven : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    A.Nonempty → A.card ≤ 7 → WeaklyTiles N A → Tiles N A

theorem cyclicWeakTilesAtMostSeven_proved : CyclicWeakTilesAtMostSeven :=
  fun _ _ _ _ hcard hw => tiles_of_weaklyTiles_card_le_seven hcard hw

/-- Every weak tile of `ZMod N` whose nontrivial cyclotomic divisors are all anchored at a
prime-power divisor satisfies the Coven–Meyerowitz condition `(T1)`, and tiles `ZMod N`
properly whenever its cardinality is a prime power. -/
@[open_question, search_keys "weak tiling" "Coven-Meyerowitz T1" "anchored cyclotomic divisors"]
def AnchoredWeakTilesCovenMeyerowitz : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    WeaklyTiles N A →
    (∀ s ∈ cyclotomicDivisors N A,
      ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ^ (s.factorization p) ∈ cyclotomicDivisors N A) →
    SatisfiesT1 N A ∧ (IsPrimePow A.card → Tiles N A)

theorem anchoredWeakTilesCovenMeyerowitz_proved : AnchoredWeakTilesCovenMeyerowitz :=
  fun _ _ _ hw hanc =>
    ⟨satisfiesT1_of_anchored_divisors hw hanc,
     tiles_of_anchored_divisors_and_isPrimePow_card hw hanc⟩

/-- Every weak tile of a prime-power cyclic group `ZMod (p ^ m)` tiles `ZMod (p ^ m)` properly,
without assuming positive definiteness. -/
@[open_question, search_keys "weak tiling" "prime power cyclic group" "Coven-Meyerowitz"]
def PrimePowerModulusWeakTiles : Prop :=
  ∀ (p m : ℕ), p.Prime → ∀ A : Finset (ZMod (p ^ m)),
    WeaklyTiles (p ^ m) A → Tiles (p ^ m) A

theorem primePowerModulusWeakTiles_proved : PrimePowerModulusWeakTiles :=
  fun _ _ hp A hw => tiles_of_weaklyTiles_prime_pow_modulus hp A hw

end TruthMines.WeakTilingSmallIntegerSets
