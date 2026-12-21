/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.SupportedOperators
public import Mathlib.Order.Fin.Basic

/-!
# The legal and guarded transitions of the unary qubit clock

The time-k word has k leading ones, followed by zeros. The legal subspace
contains these words only, whereas the matrices act on all binary words.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T : ℕ}

/-- The computational basis of the T clock qubits. -/
abbrev Clock (T : ℕ) := Qubits (Fin T)

/-- The legal time-t clock word, as a function on the actual T sites. -/
def unary (t : Fin (T + 1)) : Clock T :=
  fun j => if j.val < t.val then 1 else 0

/-- The left and right endpoints of a pair of adjacent clock sites. -/
def leftSite (j : Fin (T - 1)) : Fin T := ⟨j.val, by have := j.isLt; omega⟩

/-- The right endpoint of a pair of adjacent clock sites. -/
def rightSite (j : Fin (T - 1)) : Fin T := ⟨j.val + 1, by have := j.isLt; omega⟩

/-- A forbidden 01 pair, in time order from the first qubit to the last. -/
def Violation (j : Fin (T - 1)) (x : Clock T) : Prop :=
  x (leftSite j) = 0 ∧ x (rightSite j) = 1

/-- The predecessor, with a harmless boundary value at the first clock site. -/
def prevSite (k : Fin T) : Fin T :=
  ⟨k.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩

/-- The successor, with a harmless boundary value at the last clock site. -/
def nextSite (k : Fin T) : Fin T :=
  if h : k.val + 1 < T then ⟨k.val + 1, h⟩ else k

/-- All clock qubits that the transition at k can inspect; boundary duplicates
are removed by the finite set. -/
def guardSites (k : Fin T) : Finset (Fin T) :=
  {prevSite k, k, nextSite k}

theorem guardSites_card (k : Fin T) : (guardSites k).card ≤ 3 := by
  unfold guardSites
  calc
    (insert (prevSite k) {k, nextSite k} : Finset (Fin T)).card ≤ ({k, nextSite k} : Finset (Fin T)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ 3 := by
      have h := Finset.card_insert_le k ({nextSite k} : Finset (Fin T))
      rw [Finset.card_singleton] at h
      omega

/-- The lower half of the standard guarded transition. In the interior its
three-bit pattern is 100, and at a boundary only the present neighbor is used. -/
def LowerGuard (k : Fin T) (x : Clock T) : Prop :=
  x k = 0 ∧ (0 < k.val → x (prevSite k) = 1) ∧
    (k.val + 1 < T → x (nextSite k) = 0)

/-- Turn just the central clock bit on. On a lower guard pattern this gives
110, or the corresponding two-bit boundary pattern. -/
def raise (k : Fin T) (x : Clock T) : Clock T := Function.update x k 1

private theorem bit_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hx := x.isLt
  by_cases h : x.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by change x.val = 1; omega))

private theorem bit_one_of_ne_zero (x : Fin 2) (hx : x ≠ 0) : x = 1 :=
  (bit_cases x).resolve_left hx

theorem unary_injective (T : ℕ) : Function.Injective (unary (T := T)) := by
  intro t u h
  apply Fin.ext
  have ht := t.isLt
  have hu := u.isLt
  rcases lt_trichotomy t.val u.val with hlt | heq | hgt
  · let i : Fin T := ⟨t.val, by omega⟩
    have hi := congrFun h i
    exfalso
    simp [unary, i, hlt] at hi
  · exact heq
  · let i : Fin T := ⟨u.val, by omega⟩
    have hi := congrFun h i
    exfalso
    simp [unary, i, hgt] at hi

theorem unary_no_violation (j : Fin (T - 1)) (t : Fin (T + 1)) :
    ¬ Violation j (unary t) := by
  rintro ⟨h₀, h₁⟩
  by_cases hl : j.val < t.val
  · simp [unary, leftSite, hl] at h₀
  · have hr : ¬ j.val + 1 < t.val := by omega
    simp [unary, rightSite, hr] at h₁

private theorem antitone_of_no_violation (x : Clock T)
    (hx : ∀ j : Fin (T - 1), ¬ Violation j x) : Antitone x := by
  cases T with
  | zero => exact fun i => Fin.elim0 i
  | succ T =>
    apply Fin.antitone_iff_succ_le.mpr
    intro j
    let k : Fin (T + 1 - 1) := ⟨j.val, by have := j.isLt; omega⟩
    have hl : leftSite k = j.castSucc := Fin.ext rfl
    have hr : rightSite k = j.succ := Fin.ext rfl
    have hn := hx k
    rw [Violation, hl, hr] at hn
    rcases bit_cases (x j.castSucc) with h₀ | h₀ <;>
      rcases bit_cases (x j.succ) with h₁ | h₁ <;>
      simp_all

theorem unary_or_violation (x : Clock T) :
    (∃ t : Fin (T + 1), x = unary t) ∨ ∃ j : Fin (T - 1), Violation j x := by
  classical
  by_cases hv : ∃ j : Fin (T - 1), Violation j x
  · exact Or.inr hv
  left
  have hanti := antitone_of_no_violation x (fun j hj => hv ⟨j, hj⟩)
  by_cases hz : ∃ t : ℕ, ∃ ht : t < T, x ⟨t, ht⟩ = 0
  · obtain ⟨hb, hxb⟩ := Nat.find_spec hz
    refine ⟨⟨Nat.find hz, Nat.lt_succ_of_lt hb⟩, funext fun i => ?_⟩
    by_cases hi : i.val < Nat.find hz
    · have hxi : x i ≠ 0 := fun h =>
        (not_lt_of_ge (Nat.find_min' hz ⟨i.isLt, h⟩)) hi
      rw [unary, ite_eq_left hi]
      exact bit_one_of_ne_zero _ hxi
    · have hle : (⟨Nat.find hz, hb⟩ : Fin T) ≤ i := Nat.le_of_not_gt hi
      have hxi := hanti hle
      rw [hxb] at hxi
      rw [unary, ite_eq_right hi]
      exact le_antisymm hxi (Fin.zero_le _)
  · refine ⟨Fin.last T, funext fun i => ?_⟩
    change x i = if i.val < T then 1 else 0
    rw [ite_eq_left i.isLt]
    exact bit_one_of_ne_zero _ (fun h => hz ⟨i.val, i.isLt, h⟩)

theorem lowerGuard_unary (k : Fin T) (t : Fin (T + 1)) :
    LowerGuard k (unary t) ↔ t = k.castSucc := by
  constructor
  · rintro ⟨h₀, hp, _⟩
    have hnot : ¬ k.val < t.val := by
      intro h
      simp [unary, h] at h₀
    apply Fin.ext
    change t.val = k.val
    by_cases hk : 0 < k.val
    · have hh := hp hk
      have hpred : (prevSite k).val < t.val := by
        by_contra h
        simp [unary, h] at hh
      change k.val - 1 < t.val at hpred
      omega
    · omega
  · rintro rfl
    refine ⟨by simp [unary], fun h => ?_, fun h => ?_⟩
    · have hp : (prevSite k).val < k.val := by
        change k.val - 1 < k.val
        omega
      simp [unary, hp]
    · have hn : (nextSite k).val = k.val + 1 := by simp [nextSite, h]
      simp [unary, hn]

theorem raise_unary (k : Fin T) : raise k (unary k.castSucc) = unary k.succ := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [raise, unary]
  · have hv : i.val ≠ k.val := fun h => hi (Fin.ext h)
    rw [raise, Function.update_of_ne hi]
    simp only [unary, Fin.val_castSucc, Fin.val_succ]
    congr 1
    exact propext (by omega)

theorem guarded_raise_unary (k : Fin T) (x : Clock T) (hg : LowerGuard k x)
    (t : Fin (T + 1)) (hr : raise k x = unary t) :
    t = k.succ ∧ x = unary k.castSucc := by
  have hbit := congrFun hr k
  simp only [raise, Function.update_self] at hbit
  have hkt : k.val < t.val := by
    by_contra hh
    simp [unary, hh] at hbit
  have ht : t = k.succ := by
    apply Fin.ext
    change t.val = k.val + 1
    by_cases hk : k.val + 1 < T
    · have hn : (nextSite k).val = k.val + 1 := by simp [nextSite, hk]
      have hne : nextSite k ≠ k := by
        intro h
        have hv := congrArg Fin.val h
        omega
      have hval := congrFun hr (nextSite k)
      rw [raise, Function.update_of_ne hne, hg.2.2 hk] at hval
      have hle : ¬ k.val + 1 < t.val := by
        intro h
        simp [unary, hn, h] at hval
      omega
    · have := t.isLt
      omega
  refine ⟨ht, funext fun i => ?_⟩
  by_cases hi : i = k
  · subst i
    simpa [unary] using hg.1
  · have hy := congrFun hr i
    rw [raise, Function.update_of_ne hi, ht, ← raise_unary, raise,
      Function.update_of_ne hi] at hy
    exact hy

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
