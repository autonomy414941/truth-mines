import TruthMines.Frontier
import TruthMines.ProuhetTarryEscott11.Defs
import TruthMines.ProuhetTarryEscott11.TriadicLowerBound
import TruthMines.ProuhetTarryEscott11.TriadicSharpnessSolution

/-!
# Ideal Prouhet–Tarry–Escott Problem at Size 11: Frontier Questions and `3`-Adic Resolution

Registers the open integer existence conjectures at the smallest open size `n = 11` and the
pure-kernel `3`-adic (`ℤ_[3]`) resolution of the `p = 3` problem left open by Filaseta–Markovich
(2017, p. 4) and Giraudin (`https://hexagonmath.org/pdf/2611.00057v1#page=15`, Remark 10.3,
November 2026):

* **Settled Question**:
  - `TriadicIdealPte11SharpnessTheorem` (**proved** by `triadicIdealPte11SharpnessTheorem_proved`):
    (1) for **every** size-11 ideal PTE pair `(x, y)` over `ℤ_[3]` (`IsIdealPtePolyPair x y c`,
    no symmetry assumed), `(3 : ℤ_[3]) ^ 6 ∣ c`; and
    (2) there exists an explicit symmetric size-11 ideal PTE solution `(r, -r)` over `ℤ_[3]` with
    11 pairwise-distinct `3`-adic roots disjoint from their opposites (`r_i ≠ r_j` for `i ≠ j` and
    `r_i ≠ -r_j` for all `i, j`), matching moments `1..10` and vanishing odd moments `1, 3, 5, 7, 9`,
    and constant `c = -178 * 3^6` satisfying `(3 : ℤ_[3]) ^ 6 ∣ c ∧ ¬ (3 : ℤ_[3]) ^ 7 ∣ c`,
    establishing exact optimality `(∀ x y c, IsIdealPtePolyPair x y c → 3^e ∣ c) ↔ e ≤ 6`.
* **Open Conjectures**:
  - `IdealIntegerPte11Conjecture`: existence of a general ideal integer PTE pair of size `11`.
  - `SymmetricIdealIntegerPte11Conjecture`: existence of a symmetric ideal integer PTE pair of
    size `11`.
-/

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscott11

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Open existence conjecture for a general ideal integer PTE solution of size `11`. -/
@[open_question, search_keys "Prouhet-Tarry-Escott" "size 11" "Mossinghoff 2026" "Coppersmith Mossinghoff Scheinerman VanderKam"]
def IdealIntegerPte11Conjecture : Prop :=
  ∃ (x y : Fin 11 → ℤ) (c : ℤ), IsIdealIntegerPte11 x y c

/-- Open existence conjecture for a symmetric ideal integer PTE solution `(a, -a)` of size `11`. -/
@[open_question, search_keys "symmetric ideal Prouhet-Tarry-Escott" "size 11" "Mossinghoff 2026"]
def SymmetricIdealIntegerPte11Conjecture : Prop :=
  ∃ (a : Fin 11 → ℤ) (c : ℤ), IsSymmetricIdealIntegerPte11 a c

/-- Symmetric existence implies general existence at size `11`. -/
theorem symmetric_implies_general_pte11 :
    SymmetricIdealIntegerPte11Conjecture → IdealIntegerPte11Conjecture := by
  rintro ⟨a, c, h⟩
  exact ⟨a, fun i => -a i, c, isSymmetricIdealIntegerPte11_to_general h⟩

/-- **Settled Frontier Question (`p = 3` case of Filaseta–Markovich 2017 & Giraudin 2026 Remark 10.3)**:
Existence of a symmetric size-11 ideal PTE solution `(r, -r)` over `ℤ_[3]` with pairwise-distinct,
non-opposite `3`-adic roots and constant `c` of exact `3`-adic valuation `6`, together with the
universal lower bound `(3 : ℤ_[3]) ^ 6 ∣ c` across **all** size-11 ideal PTE pairs over `ℤ_[3]`. -/
@[open_question, search_keys "Filaseta Markovich 2017" "Giraudin 2026 Remark 10.3" "3-adic ideal solution" "Prouhet-Tarry-Escott" "size 11"]
def TriadicIdealPte11SharpnessTheorem : Prop :=
  (∀ (e : ℕ),
    (∀ (x y : Fin 11 → ℤ_[3]) (c : ℤ_[3]),
      IsIdealPtePolyPair x y c → (3 : ℤ_[3]) ^ e ∣ c) ↔ e ≤ 6) ∧
  (∃ (r : Fin 11 → ℤ_[3]) (c : ℤ_[3]),
    IsIdealPtePolyPair r (fun i => -r i) c ∧
    HasVanishingOddMomentsUpTo 4 r ∧
    HasEqualPowerSumsUpTo 10 r (fun i => -r i) ∧
    (∀ i j : Fin 11, i ≠ j → r i ≠ r j) ∧
    (∀ i j : Fin 11, r i ≠ -r j) ∧
    (3 : ℤ_[3]) ^ 6 ∣ c ∧ ¬ (3 : ℤ_[3]) ^ 7 ∣ c)

theorem triadicIdealPte11SharpnessTheorem_proved :
    TriadicIdealPte11SharpnessTheorem :=
  ⟨triadic_size11_ideal_pte_power_dvd_iff,
    ⟨triadicSharpnessRoots, ((-178 * 3 ^ 6 : ℤ) : ℤ_[3]),
      triadicSharpnessRoots_isIdealPtePolyPair,
      triadicSharpnessRoots_hasVanishingOddMomentsUpTo4,
      triadicSharpnessRoots_hasEqualPowerSumsUpTo10,
      fun _ _ hij => triadicSharpnessRoots_pairwise_distinct hij,
      triadicSharpnessRoots_ne_neg,
      triadicSharpness_constant_padic_valuation.1,
      triadicSharpness_constant_padic_valuation.2⟩⟩

#frontier

end TruthMines.ProuhetTarryEscott11
