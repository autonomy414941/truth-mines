module

public import TruthMines.Results.MetricVoting.Four.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The finite test rows and deletion

A binary row has a nonempty set of zeros. The only other rows needed on four
names have a single zero a, a single two b and two ones. Restricting one of
these to three names allows its two layers to be charged independently.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

open Finset

abbrev Rank := C → ℕ
def Ordered (r : Rank) : Prop := Function.Injective r ∧ ∀ i, r i < 4

theorem Ordered.has (r : Rank) (hr : Ordered r) (n : Fin 4) : ∃ i, r i = n := by
  let f (i : C) : Fin 4 := ⟨r i,hr.2 i⟩
  have hf : Function.Injective f := fun _ _ he => hr.1 (congrArg Fin.val he)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf n
  exact ⟨i,congrArg Fin.val hi⟩

/-- Two-level suffix value and drop on the subelection T. -/
def win {α : Type} (r : α → ℕ) (S : Finset α) (j : α) : ℕ :=
  if ∀ a ∈ S, r a < r j then 1 else 0

def bad {α : Type} [DecidableEq α] (r : α → ℕ) (T S : Finset α) : ℕ :=
  if ∃ k ∈ T, k ∉ S ∧ ∃ a ∈ S, r k < r a then 1 else 0

noncomputable def binary {α : Type} [DecidableEq α] (L : ℝ) (r : α → ℕ) (T S : Finset α) (j : α) : ℝ :=
  (win r S j : ℝ) - L * bad r T S

/-- A code (a,b) with a=b represents a singleton row. Otherwise b has bias two. -/
def gain (r : Rank) (a b j : C) : ℕ :=
  (if r a < r j then 1 else 0) + (if a ≠ b ∧ r b = 3 ∧ j = b then 1 else 0)

def drop (r : Rank) (a b : C) : ℕ :=
  if a = b then (if r a = 0 then 0 else 1)
  else if r b < r a then 2 else if r a = 0 ∧ r b = 3 then 0 else 1

noncomputable def entry (L : ℝ) (r : Rank) (a b j : C) : ℝ :=
  (gain r a b j : ℝ) - L * drop r a b

theorem first_bad {r : Rank} (hr : Ordered r) (a : C) :
    bad r univ {a} = if r a = 0 then 0 else 1 := by
  have he : (∃ i : C, i ≠ a ∧ r i < r a) ↔ r a ≠ 0 := by
    constructor
    · rintro ⟨i,_,hi⟩
      omega
    · intro ha
      obtain ⟨i,hi⟩ := Ordered.has r hr 0
      have hh : r i = 0 := hi
      exact ⟨i,fun he => ha (he ▸ hh),by omega⟩
  simp [bad,he]

theorem entry_diag (L : ℝ) {r : Rank} (hr : Ordered r) (a j : C) :
    entry L r a a j = binary L r univ {a} j := by
  simp [entry, binary, win, gain, drop, first_bad hr]

theorem binary_mono {α : Type} [DecidableEq α] (L : ℝ) (hL : 0 ≤ L)
    (r : α → ℕ) (T S : Finset α) (i j : α) :
    binary L r T S j ≤ binary L r (T.erase i) (S.erase i) j := by
  have hw : win r S j ≤ win r (S.erase i) j := by
    unfold win
    split_ifs with h h'
    · exact le_rfl
    · exact (h' fun a ha => h a (mem_of_mem_erase ha)).elim
    all_goals omega
  have hd : bad r (T.erase i) (S.erase i) ≤ bad r T S := by
    unfold bad
    split_ifs with h h'
    · exact le_rfl
    · obtain ⟨k,hk,hkn,a,ha,hka⟩ := h
      exact (h' ⟨k,mem_of_mem_erase hk,fun g => hkn
        (mem_erase.mpr ⟨(mem_erase.mp hk).1,g⟩),a,mem_of_mem_erase ha,hka⟩).elim
    all_goals omega
  exact sub_le_sub (Nat.cast_le.mpr hw) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hL)

private theorem two_bad {r : Rank} (hr : Ordered r) {i a b : C} (hab : a ≠ b) (hai : a ≠ i)
    (hu : ∃ k ∈ univ.erase i, k ∉ ({a} : Finset C) ∧ ∃ j ∈ ({a} : Finset C), r k < r j)
    (hv : ∃ k ∈ univ.erase i, k ∉ (univ.erase i).erase b ∧
      ∃ j ∈ (univ.erase i).erase b, r k < r j) : r b < r a := by
  simp only [mem_erase, mem_univ, mem_singleton, and_true, exists_eq_left] at hu hv
  obtain ⟨k,hki,_,hk⟩ := hu
  obtain ⟨l,hli,hl,j,⟨_,hji⟩,hj⟩ := hv
  have he : l = b := by by_contra hn; exact hl ⟨hn,hli⟩
  subst l
  have hne := mt (@hr.1 a b) hab
  by_contra! h
  have hh : r a < r b := lt_of_le_of_ne h hne
  have hi := hr.2 i
  have ha := hr.2 j
  have h1 := mt (@hr.1 k i) hki
  have h2 := mt (@hr.1 b i) hli
  have h3 := mt (@hr.1 j i) hji
  have h4 := mt (@hr.1 a i) hai
  omega

theorem entry_erase (L : ℝ) (hL : 0 ≤ L) {r : Rank} (hr : Ordered r) {a b i : C}
    (hab : a ≠ b) (hai : a ≠ i) (j : C) :
    entry L r a b j ≤ binary L r (univ.erase i) {a} j +
      binary L r (univ.erase i) ((univ.erase i).erase b) j := by
  have hk : (if a ≠ b ∧ r b = 3 ∧ j = b then 1 else 0) ≤
      win r ((univ.erase i).erase b) j := by
    unfold win
    split_ifs with h h'
    · exact le_rfl
    · obtain ⟨_,hb,rfl⟩ := h
      refine (h' fun k hk => ?_).elim
      have hne := mt (@hr.1 k j) (mem_erase.mp hk).1
      have hu := hr.2 k
      omega
    all_goals omega
  have hw : gain r a b j ≤ win r {a} j + win r ((univ.erase i).erase b) j := by
    simpa only [gain, win, mem_singleton, forall_eq] using
      Nat.add_le_add_left hk (if r a < r j then 1 else 0)
  have hd : bad r (univ.erase i) {a} + bad r (univ.erase i) ((univ.erase i).erase b)
      ≤ drop r a b := by
    have h₁ : (∃ k ∈ univ.erase i, k ∉ ({a} : Finset C) ∧
        ∃ j ∈ ({a} : Finset C), r k < r j) → r a ≠ 0 := by
      rintro ⟨k,_,_,l,hl,hk⟩
      simp only [mem_singleton] at hl
      subst l
      omega
    have h₂ : (∃ k ∈ univ.erase i, k ∉ (univ.erase i).erase b ∧
        ∃ j ∈ (univ.erase i).erase b, r k < r j) → r b ≠ 3 := by
      rintro ⟨k,hk,hkn,l,_,hl⟩
      have hkb : k = b := by by_contra hn; exact hkn (mem_erase.mpr ⟨hn,hk⟩)
      subst k
      have hu := hr.2 l
      omega
    have h₃ := two_bad hr hab hai
    simp only [bad, drop, ite_eq_right hab]
    split_ifs <;> first | omega | grind
  unfold entry binary
  rw [← add_sub_add_comm, ← mul_add, ← Nat.cast_add, ← Nat.cast_add]
  exact sub_le_sub (Nat.cast_le.mpr hw) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hL)

/-- Binary rows and the surviving three-level rows, respectively. -/
abbrev Row := Finset C ⊕ (C × C)

def Allowed (T : Finset C) : Row → Prop
  | .inl S => S.Nonempty ∧ S ⊆ T
  | .inr (a,b) => T = univ ∧ a ≠ b

def zeros : Row → Finset C
  | .inl S => S
  | .inr (a,_) => {a}

noncomputable def test (L : ℝ) (r : Rank) (T : Finset C) : Row → C → ℝ
  | .inl S => binary L r T S
  | .inr (a,b) => entry L r a b

variable {V : Type} [Fintype V]

noncomputable def score (L : ℝ) (P : V → Rank) (T : Finset C) (k : Row) (j : C) : ℝ :=
  ∑ v, test L (P v) T k j

def Supported (T : Finset C) (p : Lottery C) : Prop := ∀ j, j ∉ T → p.prob j = 0

def Feasible (L : ℝ) (P : V → Rank) (T : Finset C) : Prop :=
  ∃ p : Lottery C, Supported T p ∧
    ∀ k, Allowed T k → ∑ j, p.prob j * score L P T k j ≤ 0

/-- An order-wise defense against all singleton rows, also on subelections. -/
def StarBound (L : ℝ) : Prop :=
  ∀ (T : Finset C) (w : C → ℝ), T.Nonempty → (∀ i ∈ T, 0 < w i) →
    ∃ p : Lottery C, Supported T p ∧ ∀ r : Rank, Ordered r →
      ∑ i ∈ T, w i * ∑ j, p.prob j * binary L r T {i} j ≤ 0

/-- An order-wise defense against each of the assignments with an off-diagonal row. -/
def MixedBound (L : ℝ) : Prop :=
  ∀ (f : C → C), (∃ i, f i ≠ i) → ∀ w : C → ℝ, (∀ i, 0 < w i) →
    ∃ p : Lottery C, ∀ r : Rank, Ordered r →
      ∑ i, w i * ∑ j, p.prob j * entry L r i (f i) j ≤ 0

end TruthMines.MetricVoting.Four
