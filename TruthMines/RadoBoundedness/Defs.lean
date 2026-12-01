import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for Three-Variable Rado Boundedness

Core definitions matching Richard Rado's regularity condition and the minimum-colour invariant
`c(a₁, …, aₖ)` from Fox–Kleitman (2006) and Ben Green's Open Problem 21, together with basic
invariance lemmas under scaling, negation, and coordinate permutations.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

open Finset

/-- The coefficients `a₁, …, aₖ` satisfy Rado's condition if some nonempty subset sums to zero. -/
def RadoCondition {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0

/-- There exists an `r`-colouring of `ℕ` avoiding monochromatic positive solutions to
`∑ i, a i * x i = 0`. -/
def AvoidsColoring {k : ℕ} (a : Fin k → ℤ) (r : ℕ) : Prop :=
  ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0

/-- The least number of colours required to colour `ℕ` without a monochromatic positive solution
to `∑ i, a i * x i = 0`. -/
noncomputable def minColours {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}

/-- Three-variable unpacked form of `AvoidsColoring`. -/
def AvoidsThree (a₁ a₂ a₃ : ℤ) (r : ℕ) : Prop :=
  ∃ col : ℕ → Fin r, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    col x = col y → col y = col z → a₁ * (x : ℤ) + a₂ * (y : ℤ) + a₃ * (z : ℤ) ≠ 0

theorem minColours_le_of_avoids {k : ℕ} {a : Fin k → ℤ} {r : ℕ}
    (h : AvoidsColoring a r) : minColours a ≤ r :=
  Nat.sInf_le h

theorem avoidsThree_mono {a₁ a₂ a₃ : ℤ} {r s : ℕ} (hrs : r ≤ s)
    (h : AvoidsThree a₁ a₂ a₃ r) : AvoidsThree a₁ a₂ a₃ s := by
  rcases h with ⟨col, hcol⟩
  refine ⟨fun n => Fin.castLE hrs (col n), fun x y z hx hy hz hxy hyz => ?_⟩
  apply hcol x y z hx hy hz
  · exact Fin.ext (by simpa using congrArg Fin.val hxy)
  · exact Fin.ext (by simpa using congrArg Fin.val hyz)

theorem avoidsColoring_iff_avoidsThree (a₁ a₂ a₃ : ℤ) (r : ℕ) :
    AvoidsColoring ![a₁, a₂, a₃] r ↔ AvoidsThree a₁ a₂ a₃ r := by
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun x y z hx hy hz hxy hyz => ?_⟩
    have h := hcol ![x, y, z] (by intro i; fin_cases i <;> assumption) (by
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp
      all_goals first | rfl | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm |
        exact hxy.trans hyz | exact (hxy.trans hyz).symm)
    simpa [Fin.sum_univ_three, add_assoc] using h
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun x hx hmono => ?_⟩
    have h := hcol (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2) (hmono 0 1) (hmono 1 2)
    simpa [Fin.sum_univ_three, add_assoc] using h

theorem avoidsColoring_of_avoidsThree {a : Fin 3 → ℤ} {r : ℕ}
    (h : AvoidsThree (a 0) (a 1) (a 2) r) : AvoidsColoring a r := by
  have heq : a = ![a 0, a 1, a 2] := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact (avoidsColoring_iff_avoidsThree (a 0) (a 1) (a 2) r).mpr h

theorem avoidsThree_neg {a₁ a₂ a₃ : ℤ} {r : ℕ}
    (h : AvoidsThree (-a₁) (-a₂) (-a₃) r) : AvoidsThree a₁ a₂ a₃ r := by
  rcases h with ⟨col, hcol⟩
  refine ⟨col, fun x y z hx hy hz hxy hyz heq => hcol x y z hx hy hz hxy hyz ?_⟩
  linarith

theorem avoidsThree_scale {a₁ a₂ a₃ g : ℤ} {r : ℕ} (hg : g ≠ 0)
    (h : AvoidsThree a₁ a₂ a₃ r) : AvoidsThree (g * a₁) (g * a₂) (g * a₃) r := by
  rcases h with ⟨col, hcol⟩
  refine ⟨col, fun x y z hx hy hz hxy hyz heq => hcol x y z hx hy hz hxy hyz ?_⟩
  have hfac : g * (a₁ * (x : ℤ) + a₂ * (y : ℤ) + a₃ * (z : ℤ)) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_left hg

theorem avoidsThree_swap₁₂ {a₁ a₂ a₃ : ℤ} {r : ℕ}
    (h : AvoidsThree a₂ a₁ a₃ r) : AvoidsThree a₁ a₂ a₃ r := by
  rcases h with ⟨col, hcol⟩
  refine ⟨col, fun x y z hx hy hz hxy hyz heq =>
    hcol y x z hy hx hz hxy.symm (hxy.trans hyz) ?_⟩
  linarith

theorem avoidsThree_swap₂₃ {a₁ a₂ a₃ : ℤ} {r : ℕ}
    (h : AvoidsThree a₁ a₃ a₂ r) : AvoidsThree a₁ a₂ a₃ r := by
  rcases h with ⟨col, hcol⟩
  refine ⟨col, fun x y z hx hy hz hxy hyz heq =>
    hcol x z y hx hz hy (hxy.trans hyz) hyz.symm ?_⟩
  linarith

theorem avoidsThree_swap₁₃ {a₁ a₂ a₃ : ℤ} {r : ℕ}
    (h : AvoidsThree a₃ a₂ a₁ r) : AvoidsThree a₁ a₂ a₃ r := by
  rcases h with ⟨col, hcol⟩
  refine ⟨col, fun x y z hx hy hz hxy hyz heq =>
    hcol z y x hz hy hx hyz.symm hxy.symm ?_⟩
  linarith

theorem avoidsThree_of_pos {a₁ a₂ a₃ : ℤ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    AvoidsThree a₁ a₂ a₃ 1 := by
  refine ⟨fun _ => 0, fun x y z hx hy hz _ _ heq => ?_⟩
  have hx' : (0 : ℤ) < x := Int.natCast_pos.mpr hx
  have hy' : (0 : ℤ) < y := Int.natCast_pos.mpr hy
  have hz' : (0 : ℤ) < z := Int.natCast_pos.mpr hz
  have h1 : 0 < a₁ * (x : ℤ) := mul_pos h₁ hx'
  have h2 : 0 < a₂ * (y : ℤ) := mul_pos h₂ hy'
  have h3 : 0 < a₃ * (z : ℤ) := mul_pos h₃ hz'
  linarith

/-- Non-vanishing of all seven nonempty subset sums of a 3-variable tuple failing `RadoCondition`. -/
structure NonRadoThree (a₁ a₂ a₃ : ℤ) : Prop where
  h₁ : a₁ ≠ 0
  h₂ : a₂ ≠ 0
  h₃ : a₃ ≠ 0
  h₁₂ : a₁ + a₂ ≠ 0
  h₁₃ : a₁ + a₃ ≠ 0
  h₂₃ : a₂ + a₃ ≠ 0
  h₁₂₃ : a₁ + a₂ + a₃ ≠ 0

theorem nonRadoThree_of_not_radoCondition {a : Fin 3 → ℤ} (ha : ¬ RadoCondition a) :
    NonRadoThree (a 0) (a 1) (a 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact ha ⟨{0}, Finset.singleton_nonempty _, by simpa using h⟩
  · intro h; exact ha ⟨{1}, Finset.singleton_nonempty _, by simpa using h⟩
  · intro h; exact ha ⟨{2}, Finset.singleton_nonempty _, by simpa using h⟩
  · intro h; exact ha ⟨{0, 1}, by simp, by simp [h]⟩
  · intro h; exact ha ⟨{0, 2}, by simp, by simp [h]⟩
  · intro h; exact ha ⟨{1, 2}, by simp, by simp [h]⟩
  · intro h; exact ha ⟨Finset.univ, Finset.univ_nonempty, by
      simpa [Fin.sum_univ_three, add_assoc] using h⟩

theorem nonRadoThree_neg {a₁ a₂ a₃ : ℤ} (h : NonRadoThree a₁ a₂ a₃) :
    NonRadoThree (-a₁) (-a₂) (-a₃) :=
  ⟨neg_ne_zero.mpr h.h₁, neg_ne_zero.mpr h.h₂, neg_ne_zero.mpr h.h₃,
    by intro he; exact h.h₁₂ (by linarith),
    by intro he; exact h.h₁₃ (by linarith),
    by intro he; exact h.h₂₃ (by linarith),
    by intro he; exact h.h₁₂₃ (by linarith)⟩

theorem nonRadoThree_swap₁₂ {a₁ a₂ a₃ : ℤ} (h : NonRadoThree a₁ a₂ a₃) :
    NonRadoThree a₂ a₁ a₃ :=
  ⟨h.h₂, h.h₁, h.h₃, by rw [add_comm]; exact h.h₁₂, h.h₂₃, h.h₁₃,
    by intro he; exact h.h₁₂₃ (by linarith)⟩

theorem nonRadoThree_swap₂₃ {a₁ a₂ a₃ : ℤ} (h : NonRadoThree a₁ a₂ a₃) :
    NonRadoThree a₁ a₃ a₂ :=
  ⟨h.h₁, h.h₃, h.h₂, h.h₁₃, h.h₁₂, by rw [add_comm]; exact h.h₂₃,
    by intro he; exact h.h₁₂₃ (by linarith)⟩

theorem nonRadoThree_of_scale {a₁ a₂ a₃ g : ℤ} (h : NonRadoThree (g * a₁) (g * a₂) (g * a₃)) :
    NonRadoThree a₁ a₂ a₃ :=
  ⟨right_ne_zero_of_mul h.h₁, right_ne_zero_of_mul h.h₂, right_ne_zero_of_mul h.h₃,
    fun he => h.h₁₂ (by rw [← mul_add, he, mul_zero]),
    fun he => h.h₁₃ (by rw [← mul_add, he, mul_zero]),
    fun he => h.h₂₃ (by rw [← mul_add, he, mul_zero]),
    fun he => h.h₁₂₃ (by
      have : g * a₁ + g * a₂ + g * a₃ = g * (a₁ + a₂ + a₃) := by ring
      rw [this, he, mul_zero])⟩

end TruthMines.RadoBoundedness
