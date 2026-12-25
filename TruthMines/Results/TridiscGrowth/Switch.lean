module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
public import TruthMines.Results.TridiscGrowth.Orders
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Switching on a second large coordinate

An edge of the lattice is charged if a second coordinate reaches its threshold.
At most one leaf can charge a given edge. A single potential works in both
the coefficient and the displacement lattices, by reflection about the endpoint.
-/

@[expose] public section

namespace TruthMines.Results.TridiscGrowth

noncomputable section

open scoped Classical

variable {m : ℕ}

def step (a : Axis) : Point := fun b => if b = a then 1 else 0

@[simp] lemma step_same (a : Axis) : step a a = 1 := by simp [step]

lemma le_step (v : Point) (a : Axis) : v ≤ v + step a :=
  fun _ => Nat.le_add_right _ _

def Active (j : Leaf m) (v : Point) : Prop :=
  ∃ a c : Axis, a ≠ c ∧ mid j a ≤ v a ∧ mid j c ≤ v c

lemma Active.mono {j : Leaf m} {v w : Point} (hv : Active j v) (hle : v ≤ w) :
    Active j w := by
  obtain ⟨a, c, h, ha, hc⟩ := hv
  exact ⟨a, c, h, ha.trans (hle _), hc.trans (hle _)⟩

lemma active_tip (j : Leaf m) : Active j (tip j) :=
  ⟨0, 1, by decide, mid_le_tip j _, mid_le_tip j _⟩

lemma not_active_zero (j : Leaf m) : ¬Active j 0 := by
  rintro ⟨a, _, _, ha, _⟩
  exact (not_le_of_gt (mid_pos j a)) ha

lemma active_iff (j : Leaf m) (v : Point) : Active j v ↔
    (mid j 0 ≤ v 0 ∧ mid j 1 ≤ v 1) ∨ (mid j 0 ≤ v 0 ∧ mid j 2 ≤ v 2) ∨
    (mid j 1 ≤ v 1 ∧ mid j 2 ≤ v 2) := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩)
    · exact ⟨0, 1, by decide, h, k⟩
    · exact ⟨0, 2, by decide, h, k⟩
    · exact ⟨1, 2, by decide, h, k⟩

lemma reflected {j : Leaf m} {v r : Point} (h : v + r = tip j) :
    Active j v ↔ ¬Active j r := by
  have he (a : Axis) : mid j a ≤ v a ↔ ¬mid j a ≤ r a := by
    have := congrFun h a
    change v a + r a = 2 * mid j a - 1 at this
    have := mid_pos j a
    omega
  rw [active_iff, active_iff]
  simp only [he]
  tauto

def Cross (a : Axis) (j : Leaf m) (v : Point) : Prop :=
  v + step a ≤ tip j ∧ ¬Active j v ∧ Active j (v + step a)

lemma Cross.reflect {j : Leaf m} {a : Axis} {v r : Point}
    (hv : Cross a j v) (h : v + step a + r = tip j) : Cross a j r := by
  have h' : v + (r + step a) = tip j := by rw [add_comm r, ← add_assoc, h]
  refine ⟨?_, (reflected h).mp hv.2.2, Classical.byContradiction fun hn => hv.2.1 ((reflected h').mpr hn)⟩
  rw [← h']
  exact fun _ => Nat.le_add_left _ _

lemma Cross.coords {j : Leaf m} {a : Axis} {v : Point} (h : Cross a j v) :
    v a + 1 = mid j a ∧ ∃ c : Axis, a ≠ c ∧ mid j c ≤ v c := by
  obtain ⟨_, hn, b, c, hbc, hb, hc⟩ := h
  have aux {x : Axis} (hx : x ≠ a) (hh : mid j x ≤ (v + step a) x) :
      mid j x ≤ v x := by simpa [step, hx] using hh
  by_cases e : b = a
  · subst b
    have hf := aux hbc.symm hc
    have hg : ¬ mid j a ≤ v a := fun g => hn ⟨a, c, hbc, g, hf⟩
    simp only [Pi.add_apply, step_same] at hb
    exact ⟨by omega, c, hbc, hf⟩
  · have hf := aux e hb
    by_cases f : c = a
    · subst c
      have hg : ¬mid j a ≤ v a := fun g => hn ⟨b, a, hbc, hf, g⟩
      simp only [Pi.add_apply, step_same] at hc
      exact ⟨by omega, b, hbc.symm, hf⟩
    · exact (hn ⟨b, c, hbc, hf, aux f hc⟩).elim

lemma Cross.unique {i j : Leaf m} {a : Axis} {v : Point}
    (hi : Cross a i v) (hj : Cross a j v) : i = j :=
  mid_inj (hi.coords.1.symm.trans hj.coords.1)

/-- A token for one of three pairs of axes and one value of the omitted digit
remains available as long as an inactive leaf with that digit is still reachable. -/
def tokens (m : ℕ) (v : Point) : Finset (Axis × Fin m) :=
  Finset.univ.filter fun p => ∃ j : Leaf m, j p.1 = p.2 ∧ v ≤ tip j ∧ ¬Active j v

lemma tokens_anti (m : ℕ) {v w : Point} (h : v ≤ w) : tokens m w ⊆ tokens m v := by
  intro p hp
  obtain ⟨hp, j, hj, hj', hn⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp, j, hj, h.trans hj', fun g => hn (g.mono h)⟩

lemma Cross.tokens_lt {j : Leaf m} {a : Axis} {v : Point} (h : Cross a j v) :
    tokens m (v + step a) ⊂ tokens m v := by
  obtain ⟨he, c, hac, hc⟩ := h.coords
  obtain ⟨b, hab, hbc⟩ :=
    (show ∀ x y : Fin 3, x ≠ y → ∃ z, x ≠ z ∧ z ≠ y by decide) a c hac
  refine ⟨tokens_anti m (le_step v a), fun hs => ?_⟩
  have hp : (b, j b) ∈ tokens m v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl, (le_step v a).trans h.1, h.2.1⟩
  obtain ⟨_, k, hk, hle, hn⟩ := Finset.mem_filter.mp (hs hp)
  have ha : mid j a ≤ (v + step a) a := by simp [he]
  have e : j = k := opposite hab hac hbc hk.symm
    (rank_le_of_mid_le_tip (ha.trans (hle a)))
    (rank_le_of_mid_le_tip (hc.trans ((le_step v a c).trans (hle c))))
  exact hn (e ▸ h.2.2)

def weight (m : ℕ) (v : Point) : ℝ := (tokens m v).card + 1

lemma weight_pos (m : ℕ) (v : Point) : 0 < weight m v := by
  unfold weight
  positivity

lemma weight_le (m : ℕ) (v : Point) : weight m v ≤ 3 * m + 1 := by
  have h := Finset.card_le_univ (tokens m v)
  simp only [Fintype.card_prod, Axis, Fintype.card_fin] at h
  unfold weight
  exact add_le_add_left (by exact_mod_cast h) _

lemma weight_anti (m : ℕ) {v w : Point} (h : v ≤ w) : weight m w ≤ weight m v := by
  unfold weight
  exact add_le_add_left (Nat.cast_le.mpr (Finset.card_le_card (tokens_anti m h))) _

lemma Cross.weight_drop {j : Leaf m} {a : Axis} {v : Point} (h : Cross a j v) :
    weight m (v + step a) + 1 ≤ weight m v := by
  have ht := Nat.succ_le_of_lt (Finset.card_lt_card h.tokens_lt)
  unfold weight
  exact add_le_add_left (by exact_mod_cast ht) _

end

end TruthMines.Results.TridiscGrowth
