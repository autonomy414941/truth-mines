module

public import TruthMines.Results.RadoBoundedness.Defs

/-!
# Four Colours for Small Coefficients: Shared Notions

`FourGood a b c` says that the equation `a x + b y = c z` has a 4-colouring of `ℕ` without a
monochromatic positive solution, in the `AvoidsThree` form of `Defs`. This file also has the
bookkeeping lemmas used to collect one such statement per equation into a list.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- Four colours avoid monochromatic positive solutions of `a x + b y = c z`. -/
def FourGood (a b c : ℕ) : Prop := AvoidsThree (a : ℤ) (b : ℤ) (-(c : ℤ)) 4

/-- Every triple `(a, b, c)` in the list satisfies `FourGood a b c`. -/
def AllFourGood (l : List (ℕ × ℕ × ℕ)) : Prop := ∀ t ∈ l, FourGood t.1 t.2.1 t.2.2

theorem allFourGood_nil : AllFourGood [] := fun _ h => absurd h List.not_mem_nil

theorem allFourGood_cons {a b c : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : FourGood a b c)
    (hl : AllFourGood l) : AllFourGood ((a, b, c) :: l) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  exacts [h, hl t ht]

theorem allFourGood_append {l₁ l₂ : List (ℕ × ℕ × ℕ)} (h₁ : AllFourGood l₁)
    (h₂ : AllFourGood l₂) : AllFourGood (l₁ ++ l₂) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  exacts [h₁ t h, h₂ t h]

theorem fourGood_swap {a b c : ℕ} (h : FourGood b a c) : FourGood a b c :=
  avoidsThree_swap₁₂ h

/-- A common factor of the three coefficients can be divided out. -/
theorem fourGood_of_div {a b c g : ℕ} (hg : 0 < g) (ha : g ∣ a) (hb : g ∣ b) (hc : g ∣ c)
    (h : FourGood (a / g) (b / g) (c / g)) : FourGood a b c := by
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have key := avoidsThree_scale hg' h
  have ea : (g : ℤ) * ((a / g : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast Nat.mul_div_cancel' ha
  have eb : (g : ℤ) * ((b / g : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hb
  have ec : (g : ℤ) * -((c / g : ℕ) : ℤ) = -(c : ℤ) := by
    rw [mul_neg]
    exact congrArg Neg.neg (by exact_mod_cast Nat.mul_div_cancel' hc)
  rw [ea, eb, ec] at key
  exact key

end TruthMines.RadoBoundedness
