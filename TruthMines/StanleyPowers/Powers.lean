module

public import TruthMines.StanleyIdeal.Spaces
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Ordinary powers of (u², v², uv J)

Here J is squarefree in a disjoint set of old variables. Two mixed
factors are divisible by the product of the square generators. The
middle slices of every power therefore reproduce the same J.
-/

@[expose] public section

namespace TruthMines.StanleyPowers

open StanleyIdeal

variable {W : Type}

abbrev Vars (W : Type) := W ⊕ Bool

def pack (x : W → ℕ) (a b : ℕ) : Vars W → ℕ :=
  Sum.elim x (fun j => if j then b else a)

theorem repack (z : Vars W → ℕ) :
    pack (fun i => z (.inl i)) (z (.inr false)) (z (.inr true)) = z := by
  funext i
  rcases i with i | (_ | _) <;> rfl

theorem pack_add (x y : W → ℕ) (a b c d : ℕ) :
    pack x a b + pack y c d = pack (x + y) (a + c) (b + d) := by
  funext i
  rcases i with i | (_ | _) <;> rfl

/-- Monomial membership for an ordinary power, by exponent addition.
The zeroth power is the entire polynomial ring. -/
def ordinary {U : Type} (I : Set (U → ℕ)) : ℕ → Set (U → ℕ)
  | 0 => Set.univ
  | m + 1 => {z | ∃ x ∈ I, ∃ y ∈ ordinary I m, x + y = z}

def Upper {U : Type} (I : Set (U → ℕ)) : Prop :=
  ∀ x ∈ I, ∀ y, x ≤ y → y ∈ I

variable [Fintype W] {D : Set (Finset W)} {x : W → ℕ} {a b : ℕ}

def stairs (D : Set (Finset W)) : Set (Vars W → ℕ) :=
  {z | 2 ≤ z (.inr false) ∨ 2 ≤ z (.inr true) ∨
    (1 ≤ z (.inr false) ∧ 1 ≤ z (.inr true) ∧ supp (fun i => z (.inl i)) ∈ D)}

def Up (D : Set (Finset W)) : Prop := ∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D

theorem Up.mono (hd : Up D) {y : W → ℕ} (h : supp x ∈ D) (hl : x ≤ y) :
    supp y ∈ D :=
  hd _ h _ (fun i hi => mem_supp.mpr ((mem_supp.mp hi).trans_le (hl i)))

theorem stairs_upper (hd : Up D) : Upper (stairs D) := by
  rintro x (h | h | ⟨hl, hr, h⟩) y hy
  · exact .inl (h.trans (hy _))
  · exact .inr (.inl (h.trans (hy _)))
  exact .inr (.inr ⟨hl.trans (hy _), hr.trans (hy _), hd.mono h (fun i => hy (.inl i))⟩)

theorem stairs_zero (hd : ∅ ∉ D) : pack (0 : W → ℕ) 1 1 ∉ stairs D := by
  simpa [stairs, pack, supp] using hd

private theorem product_bound (hd : Up D) {m : ℕ}
    (hi : ∀ (x : W → ℕ) (a b : ℕ), pack x a b ∈ ordinary (stairs D) m ↔
      m ≤ a / 2 + b / 2 ∨ (2 * m ≤ a + b ∧ supp x ∈ D))
    (h : pack x a b ∈ ordinary (stairs D) (m + 1)) :
    m + 1 ≤ a / 2 + b / 2 ∨ (2 * (m + 1) ≤ a + b ∧ supp x ∈ D) := by
  obtain ⟨u, hu, v, hv, he⟩ := h
  have ha : u (.inr false) + v (.inr false) = a := congrFun he _
  have hb : u (.inr true) + v (.inr true) = b := congrFun he _
  have hx (i) : u (.inl i) + v (.inl i) = x i := congrFun he _
  rw [← repack v, hi] at hv
  have hl : (fun i => u (.inl i)) ≤ x := fun i => (Nat.le_add_right _ _).trans (hx i).le
  have hr : (fun i => v (.inl i)) ≤ x := fun i => (Nat.le_add_left _ _).trans (hx i).le
  rcases hu with hu | hu | ⟨h₁,h₂,hu⟩
  · rcases hv with hv | ⟨hv, h⟩
    · left; omega
    exact .inr ⟨by omega, hd.mono h hr⟩
  · rcases hv with hv | ⟨hv, h⟩
    · left; omega
    exact .inr ⟨by omega, hd.mono h hr⟩
  exact .inr ⟨by rcases hv with hv | ⟨hv, _⟩ <;> omega, hd.mono hu hl⟩

theorem power_iff (hd : Up D) (m : ℕ) (x : W → ℕ) (a b : ℕ) :
    pack x a b ∈ ordinary (stairs D) m ↔
      m ≤ a / 2 + b / 2 ∨ (2 * m ≤ a + b ∧ supp x ∈ D) := by
  induction m generalizing x a b with
  | zero => exact ⟨fun _ => .inl (Nat.zero_le _), fun _ => Set.mem_univ _⟩
  | succ m ih =>
    refine ⟨product_bound hd ih, fun h => ?_⟩
    by_cases ha : 2 ≤ a
    · refine ⟨pack 0 2 0, .inl le_rfl, pack x (a - 2) b, (ih _ _ _).mpr ?_, ?_⟩
      · rcases h with h | ⟨h,hx⟩
        · left; omega
        exact .inr ⟨by omega, hx⟩
      rw [pack_add, zero_add, zero_add, Nat.add_sub_of_le ha]
    by_cases hb : 2 ≤ b
    · refine ⟨pack 0 0 2, .inr (.inl le_rfl), pack x a (b - 2), (ih _ _ _).mpr ?_, ?_⟩
      · rcases h with h | ⟨h,hx⟩
        · left; omega
        exact .inr ⟨by omega, hx⟩
      rw [pack_add, zero_add, zero_add, Nat.add_sub_of_le hb]
    obtain h | ⟨h,hx⟩ := h
    · omega
    obtain rfl : m = 0 := by omega
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    exact ⟨pack x 1 1, .inr (.inr ⟨le_rfl, le_rfl, hx⟩), 0, Set.mem_univ _, add_zero _⟩

theorem middle (hd : Up D) (m : ℕ) (x : W → ℕ) :
    pack x 1 (2 * m + 1) ∈ ordinary (stairs D) (m + 1) ↔ supp x ∈ D := by
  rw [power_iff hd]
  exact (or_iff_right (by omega)).trans (and_iff_right (by omega))

end TruthMines.StanleyPowers
