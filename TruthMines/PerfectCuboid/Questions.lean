import TruthMines.Frontier
import TruthMines.PerfectCuboid.Defs
import TruthMines.PerfectCuboid.ModularDivisibilityAndSizeBounds
import TruthMines.PerfectCuboid.InfiniteFamilyRefutations
import TruthMines.PerfectCuboid.LocalGlobalAndModularBarriers

/-!
# Named Questions and Frontier for the Perfect Cuboid Problem

Registers the open Perfect Cuboid Conjecture alongside five settled pure-kernel theorems:
1. Rational-to-primitive non-weakening equivalence (`RationalToPrimitivePerfectCuboidEquivalence`);
2. Complete prime-power divisibility (`12640320 ∣ a * b * c`) and Roberts' `p ≡ 1 (mod 4)`
   space-diagonal prime theorem (`PrimitivePerfectCuboidModularAndProductBounds`);
3. Saunderson's infinite Euler brick family (`SaundersonInfiniteEulerBrickFamily`);
4. Korec's space-diagonal prime-power obstruction `g ≠ p ^ k` (`KorecSpaceDiagonalPrimePowerObstruction`);
5. Universal `p`-adic / finite-modulus local-solvability barrier (`UniversalPrimePowerLocalSolvabilityBarrier`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCuboid

/-- **Open Conjecture — Perfect Cuboid Problem (Euler 1719)**: Does there exist no rectangular
parallelepiped with positive integer edges `(a, b, c)`, integer face diagonals, and an integer
space diagonal? -/
@[open_question, search_keys "Perfect Cuboid" "Euler Brick" "Diophantine" "space diagonal"]
def PerfectCuboidOpenQuestion : Prop :=
  PerfectCuboidConjecture

/-- **Non-Weakening Rational-to-Primitive Equivalence**: A rational perfect cuboid exists if and
only if a primitive integer perfect cuboid exists. -/
@[open_question, search_keys "Perfect Cuboid" "rational cuboid" "primitive cuboid"]
def RationalToPrimitivePerfectCuboidEquivalence : Prop :=
  (∃ x y z : ℚ, IsRationalPerfectCuboid x y z) ↔
    (∃ a b c : ℕ, IsPrimitivePerfectCuboid a b c)

theorem rationalToPrimitivePerfectCuboidEquivalence_proved :
    RationalToPrimitivePerfectCuboidEquivalence :=
  exists_rationalPerfectCuboid_iff_primitive

/-- **Complete Prime-Power Divisibility and Space-Diagonal Congruence Bounds**: For every primitive
perfect cuboid `(a, b, c)` with space diagonal `g`, `12640320 ∣ a * b * c`, `12640320 ≤ a * b * c`,
and every prime `p ∣ g` satisfies `p % 4 = 1`. -/
@[open_question, search_keys "Perfect Cuboid" "divisibility" "Roberts 2010" "space diagonal"]
def PrimitivePerfectCuboidModularAndProductBounds : Prop :=
  ∀ a b c g : ℕ, IsPrimitivePerfectCuboid a b c → a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2 →
    12640320 ∣ a * b * c ∧ 12640320 ≤ a * b * c ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ g → p % 4 = 1)

theorem primitivePerfectCuboidModularAndProductBounds_proved :
    PrimitivePerfectCuboidModularAndProductBounds := by
  intro a b c g hpc hg
  exact ⟨(edge_product_divisibility_and_bound hpc).1,
    (edge_product_divisibility_and_bound hpc).2,
    fun p hp hpg => prime_dvd_spaceDiagonal_mod_four hpc hg hp hpg⟩

/-- **Saunderson's Infinite Parametric Euler Brick Family**: For every `k ≥ 1`, Saunderson's
construction produces an Euler brick with third edge `> 4 * k ^ 3`. -/
@[open_question, search_keys "Euler Brick" "Saunderson" "infinite family"]
def SaundersonInfiniteEulerBrickFamily : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let u := (2 * k + 1) ^ 2 - k ^ 2
    let v := 2 * (2 * k + 1) * k
    let w := (2 * k + 1) ^ 2 + k ^ 2
    IsEulerBrick (saundersonEdges u v w).1 (saundersonEdges u v w).2.1
      (saundersonEdges u v w).2.2 ∧
    4 * k ^ 3 < (saundersonEdges u v w).2.2

theorem saundersonInfiniteEulerBrickFamily_proved :
    SaundersonInfiniteEulerBrickFamily :=
  infinitely_many_eulerBricks

/-- **Korec's Space-Diagonal Prime-Power Obstruction**: The space diagonal `g` of a primitive
perfect cuboid can never be a prime power `p ^ k` (`k ≥ 1`). -/
@[open_question, search_keys "Perfect Cuboid" "Korec" "prime power" "space diagonal"]
def KorecSpaceDiagonalPrimePowerObstruction : Prop :=
  ∀ a b c g p k : ℕ, IsPrimitivePerfectCuboid a b c → a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2 →
    Nat.Prime p → 1 ≤ k → g ≠ p ^ k

theorem korecSpaceDiagonalPrimePowerObstruction_proved :
    KorecSpaceDiagonalPrimePowerObstruction :=
  fun _ _ _ _ _ _ hpc hg hp hk => spaceDiagonal_not_prime_power hpc hg hp hk

/-- **Universal `p`-adic / Finite-Modulus Local-Solvability Barrier**: For every prime `p` and
every `k ≥ 1`, the perfect cuboid system has a locally primitive solution modulo `p ^ k`. -/
@[open_question, search_keys "Perfect Cuboid" "Hasse principle" "local-global barrier"]
def UniversalPrimePowerLocalSolvabilityBarrier : Prop :=
  ∀ p k : ℕ, Nat.Prime p → 1 ≤ k →
    ∃ a b c dab dac dbc g : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ ¬ (p ∣ a) ∧
      b ^ 2 + c ^ 2 = dbc ^ 2 ∧
      dab ^ 2 ≡ a ^ 2 + b ^ 2 [MOD p ^ k] ∧
      dac ^ 2 ≡ a ^ 2 + c ^ 2 [MOD p ^ k] ∧
      g ^ 2 ≡ a ^ 2 + b ^ 2 + c ^ 2 [MOD p ^ k]

theorem universalPrimePowerLocalSolvabilityBarrier_proved :
    UniversalPrimePowerLocalSolvabilityBarrier :=
  local_solvability_all_prime_powers

end TruthMines.PerfectCuboid
