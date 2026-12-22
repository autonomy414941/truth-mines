module

public import TruthMines.MetricVoting.Model
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Lottery mass as a coordinate on a ballot

We place the least preferred name first on the unit interval. The integral of
a density over any selection of candidate intervals is a sum of increments of
its primitive. This file proves the telescoping and packing facts for such sums.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {ι C : Type}

/-- Total length of a finite collection of intervals. -/
def mass (p : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, p i

/-- Earlier intervals in the packing order. Larger ordinal numbers come first. -/
def prior (P : ι → ℕ) (S : Finset ι) (i : ι) : Finset ι :=
  S.filter fun j => P i < P j

def offset (p : ι → ℝ) (P : ι → ℕ) (S : Finset ι) (i : ι) : ℝ :=
  mass p (prior P S i)

def inc (F : ℝ → ℝ) (x t : ℝ) : ℝ := F (x + t) - F x

/-- Moving a fixed length to the right increases its integral. -/
def IncreasingInc (F : ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, 0 ≤ x → x ≤ y → 0 ≤ t → y + t ≤ 1 → inc F x t ≤ inc F y t

@[simp] theorem mem_prior {i j : ι} {P : ι → ℕ} {S : Finset ι} :
    j ∈ prior P S i ↔ j ∈ S ∧ P i < P j := mem_filter

theorem mass_mono {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {S T : Finset ι} (h : S ⊆ T) :
    mass p S ≤ mass p T :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hp i)

theorem mass_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (S : Finset ι) :
    0 ≤ mass p S := sum_nonneg fun i _ => hp i

theorem mass_union {S T : Finset ι} (h : Disjoint S T) (p : ι → ℝ) :
    mass p (S ∪ T) = mass p S + mass p T := sum_union h

theorem inc_sum (F : ℝ → ℝ) (x : ℝ) (p : ι → ℝ) (P : ι → ℕ)
    (S : Finset ι) (hP : Set.InjOn P S) :
    ∑ i ∈ S, inc F (x + offset p P S i) (p i) = inc F x (mass p S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [mass, inc]
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image P hs
    have hlast : prior P S i = S.erase i := by
      ext j
      rw [mem_prior, mem_erase]
      exact ⟨fun h => ⟨fun hj => h.2.ne (congrArg P hj.symm), h.1⟩,
        fun h => ⟨h.2, lt_of_le_of_ne (hmin j h.2)
          (fun he => h.1 (hP h.2 hi he.symm))⟩⟩
    have hsame (j : ι) (hj : j ∈ S.erase i) :
        prior P S j = prior P (S.erase i) j := by
      ext k
      simp only [mem_prior, mem_erase]
      exact ⟨fun h => ⟨⟨fun he => (hmin j (mem_erase.mp hj).2).not_gt (he ▸ h.2), h.1⟩, h.2⟩,
        fun h => ⟨h.1.2, h.2⟩⟩
    rw [← sum_erase_add _ _ hi]
    have hrest := ih (S.erase i) (erase_ssubset hi) (hP.mono (erase_subset _ _))
    have hh : ∑ j ∈ S.erase i, inc F (x + offset p P S j) (p j) =
        inc F x (mass p (S.erase i)) := by
      refine Eq.trans (sum_congr rfl ?_) hrest
      intro j hj
      rw [offset, hsame j hj, offset]
    have hm : mass p (S.erase i) + p i = mass p S := sum_erase_add S p hi
    rw [hh, offset, hlast, ← hm]
    unfold inc
    rw [add_assoc x (mass p (S.erase i)) (p i)]
    abel

variable [Fintype C]

def rank (p : C → ℝ) (P : C → ℕ) (i : C) : ℝ := offset p P univ i

def value (F : ℝ → ℝ) (p : C → ℝ) (P : C → ℕ) (S : Finset C) : ℝ :=
  ∑ i ∈ S, inc F (rank p P i) (p i)

theorem mass_le_one (p : Lottery C) (S : Finset C) : mass p.prob S ≤ 1 :=
  (mass_mono p.nonneg (subset_univ S)).trans_eq p.total

theorem mass_compl (p : Lottery C) (S : Finset C) :
    mass p.prob Sᶜ = 1 - mass p.prob S :=
  eq_sub_iff_add_eq.mpr ((sum_compl_add_sum S p.prob).trans p.total)

theorem mass_add_le_one (p : Lottery C) {S T : Finset C} (h : Disjoint S T) :
    mass p.prob S + mass p.prob T ≤ 1 := by
  rw [← mass_union h]
  exact mass_le_one p _

theorem rank_nonneg (p : Lottery C) (P : C → ℕ) (i : C) :
    0 ≤ rank p.prob P i := mass_nonneg p.nonneg _

theorem rank_add_le (p : Lottery C) (P : C → ℕ) (i : C) :
    rank p.prob P i + p.prob i ≤ 1 := by
  have h : Disjoint (prior P univ i) {i} := by simp
  simpa [rank, offset, mass] using mass_add_le_one p h

theorem rank_le (p : Lottery C) (P : C → ℕ) (i : C) :
    rank p.prob P i ≤ 1 := mass_le_one p _

/-- An initial segment in the order from worst to best. -/
def Initial (P : C → ℕ) (S : Finset C) : Prop :=
  ∀ i ∈ S, ∀ j, P i < P j → j ∈ S

theorem initial_value {P : C → ℕ} (hP : Function.Injective P)
    (F : ℝ → ℝ) (p : C → ℝ) {S : Finset C} (hS : Initial P S) :
    value F p P S = F (mass p S) - F 0 := by
  have h := inc_sum F 0 p P S hP.injOn
  simp only [zero_add] at h
  refine Eq.trans (sum_congr rfl ?_) (h.trans ?_)
  · intro i hi
    have he : prior P univ i = prior P S i := by
      ext j
      simp only [mem_prior, mem_univ, true_and, iff_and_self]
      exact hS i hi j
    rw [rank, offset, he, offset]
  · simp [inc]

theorem total_value {P : C → ℕ} (hP : Function.Injective P)
    (F : ℝ → ℝ) (p : Lottery C) :
    value F p.prob P univ = F 1 - F 0 := by
  rw [initial_value hP F p.prob (fun _ _ _ _ => mem_univ _)]
  rw [mass, p.total]

theorem value_compl {P : C → ℕ} (hP : Function.Injective P) (F : ℝ → ℝ)
    (p : Lottery C) (S : Finset C) :
    value F p.prob P Sᶜ + value F p.prob P S = F 1 - F 0 :=
  (sum_compl_add_sum S _).trans (total_value hP F p)

end TruthMines.MetricVoting.GroupScores
