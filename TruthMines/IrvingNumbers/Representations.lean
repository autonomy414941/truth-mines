import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Two ranks for the distinct-summand Schur problem

Write `a = r - 1`. The upper rank uses an arbitrary representation by distinct
summands. The lower rank requires one that can avoid prescribed summands.
Level one is always admitted and has a separate midpoint rule.
-/

namespace TruthMines.IrvingNumbers

open Finset
open scoped Classical

variable {ι : Type} {χ : ℕ → ι} {N a p : ℕ} {c : ι}

/-- A representation of `x` by `m` distinct positive summands of colour `c`. -/
def Rep (χ : ℕ → ι) (c : ι) (x m : ℕ) (D : Finset ℕ) : Prop :=
  D.card = m ∧ ∑ z ∈ D, z = x ∧ ∀ z ∈ D, 0 < z ∧ χ z = c

/-- No monochromatic sum of `r` pairwise distinct positive integers in `[1,N]`. -/
def Avoids (χ : ℕ → ι) (N r : ℕ) : Prop :=
  ∀ D : Finset ℕ, D.card = r → (∑ z ∈ D, z) ≤ N →
    (∀ z ∈ D, 0 < z) → ¬ ∀ z ∈ D, χ z = χ (∑ w ∈ D, w)

theorem Avoids.noRep (h : Avoids χ N (a+1)) {x : ℕ} (hx : x ≤ N)
    (hc : χ x = c) {D} (hd : Rep χ c x (a+1) D) : False := by
  obtain ⟨hcard, hsum, hcol⟩ := hd
  exact h D hcard (hsum ▸ hx : (∑ z ∈ D, z) ≤ N) (fun z hz => (hcol z hz).1)
    (fun z hz => by rw [hsum, hc]; exact (hcol z hz).2)

theorem Rep.extend {x y m : ℕ} {D : Finset ℕ} (h : Rep χ c (x-p) m D)
    (hpx : p < x) (hxy : x < y) (hc : χ (y-x) = c) (hd : y-x ∉ D) :
    Rep χ c (y-p) (m+1) (insert (y-x) D) := by
  refine ⟨by rw [card_insert_of_notMem hd, h.1], ?_, ?_⟩
  · rw [sum_insert hd, h.2.1]
    omega
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨by omega, hc⟩
    · exact h.2.2 z hz

def Robust (χ : ℕ → ι) (a : ℕ) (c : ι) (x m : ℕ) : Prop :=
  ∀ F : Finset ℕ, F.card + m ≤ a + 1 → ∃ D, Rep χ c x m D ∧ Disjoint D F

noncomputable def high (χ : ℕ → ι) (a : ℕ) (c : ι) (x : ℕ) :=
  Nat.findGreatest (fun m => ∃ D, Rep χ c x m D) a

noncomputable def low (χ : ℕ → ι) (a : ℕ) (c : ι) (x : ℕ) :=
  Nat.findGreatest (fun m => m = 1 ∨ Robust χ a c x m) a

/-- All distances from `p` to points of the fan have the same colour. -/
structure Fan (χ : ℕ → ι) (N p : ℕ) (c : ι) (B : Finset ℕ) : Prop where
  valid : ∀ x ∈ B, p < x ∧ x ≤ N ∧ χ (x-p) = c

variable {B : Finset ℕ} {x y m : ℕ}

theorem ranks (ha : 1 ≤ a) (hx : 0 < x) (hc : χ x = c) :
    1 ≤ low χ a c x ∧ low χ a c x ≤ high χ a c x ∧ high χ a c x ≤ a := by
  have one : ∃ D, Rep χ c x 1 D := ⟨{x}, by simp [Rep, hx, hc]⟩
  refine ⟨Nat.le_findGreatest (P := fun m => m = 1 ∨ Robust χ a c x m) ha (.inl rfl),
    Nat.le_findGreatest (P := fun m => ∃ D, Rep χ c x m D) (Nat.findGreatest_le a) ?_,
    Nat.findGreatest_le a⟩
  rcases Nat.findGreatest_spec (P := fun m => m = 1 ∨ Robust χ a c x m)
      ha (.inl rfl) with h | h
  · rw [low, h]; exact one
  · obtain ⟨D, hD, -⟩ := h ∅ (by simp; exact (Nat.findGreatest_le a).trans (Nat.le_succ _))
    exact ⟨D, hD⟩

theorem Fan.bounds (b : Fan χ N p c B) (ha : 1 ≤ a) (hx : x ∈ B) :
    1 ≤ low χ a c (x-p) ∧ low χ a c (x-p) ≤ high χ a c (x-p) ∧ high χ a c (x-p) ≤ a :=
  ranks ha (Nat.sub_pos_of_lt (b.valid x hx).1) (b.valid x hx).2.2

theorem Fan.top (b : Fan χ N p c B) (ha : 1 ≤ a) (hx : x ∈ B) :
    ∃ D, Rep χ c (x-p) (high χ a c (x-p)) D := by
  apply Nat.findGreatest_spec (P := fun m => ∃ D, Rep χ c (x-p) m D) ha
  exact ⟨{x-p}, by simp [Rep, Nat.sub_pos_of_lt (b.valid x hx).1, (b.valid x hx).2.2]⟩

theorem low_spec (ha : 1 ≤ a) (h : low χ a c x = m) (hm : m ≠ 1) :
    Robust χ a c x m := by
  subst m
  exact (Nat.findGreatest_spec (P := fun j => j = 1 ∨ Robust χ a c x j)
    ha (.inl rfl)).resolve_left hm

theorem Fan.noHigher (b : Fan χ N p c B) (av : Avoids χ N (a+1))
    (hy : y ∈ B) (hm : m ≤ a) (h : high χ a c (y-p) ≤ m)
    {D} (hD : Rep χ c (y-p) (m+1) D) : False := by
  by_cases e : m = a
  · subst m
    exact av.noRep ((Nat.sub_le y p).trans (b.valid y hy).2.1) (b.valid y hy).2.2 hD
  exact Nat.findGreatest_is_greatest (P := fun j => ∃ D, Rep χ c (y-p) j D)
    (Nat.lt_succ_of_le h) (by omega) ⟨D, hD⟩

theorem Fan.noRobust (b : Fan χ N p c B) (av : Avoids χ N (a+1))
    (hy : y ∈ B) (hm : m ≤ a) (h : low χ a c (y-p) = m)
    (hr : Robust χ a c (y-p) (m+1)) : False := by
  by_cases e : m = a
  · rw [e] at hr
    obtain ⟨D, hd, -⟩ := hr ∅ (by simp)
    exact av.noRep ((Nat.sub_le y p).trans (b.valid y hy).2.1) (b.valid y hy).2.2 hd
  exact Nat.findGreatest_is_greatest (P := fun j => j = 1 ∨ Robust χ a c (y-p) j)
    (Nat.lt_succ_of_le h.le) (by omega) (.inr hr)

/-- A tight target at level `m` forbids an edge from a robust source at that
level, except for the doubling edge at level one. -/
theorem Fan.forcedDouble (b : Fan χ N p c B) (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x < y) (hc : χ (y-x) = c)
    (hl : low χ a c (x-p) = m) (hh : high χ a c (y-p) = m) :
    m = 1 ∧ y - x = x - p := by
  have hm : m ≤ a := hh ▸ (b.bounds ha hy).2.2
  have forbid : ∀ D, Rep χ c (x-p) m D → y-x ∈ D := by
    intro D hd
    by_contra hn
    exact b.noHigher av hy hm hh.le (hd.extend (b.valid x hx).1 hxy hc hn)
  by_cases e : m = 1
  · rw [e] at forbid ⊢
    refine ⟨rfl, mem_singleton.mp (forbid {x-p} ?_)⟩
    simp [Rep, Nat.sub_pos_of_lt (b.valid x hx).1, (b.valid x hx).2.2]
  obtain ⟨D, hd, hdis⟩ := low_spec ha hl e {y-x} (by simp; omega)
  exact (disjoint_left.mp hdis (forbid D hd) (mem_singleton_self _)).elim

/-- In a common upper rank, all forward differences of the fan colour
lie in any one maximal representation. -/
theorem Fan.outgoing (b : Fan χ N p c B) (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (hx : x ∈ B) (T : Finset ℕ) (ht : T ⊆ B)
    (he : ∀ y ∈ T, x < y ∧ χ (y-x) = c ∧ high χ a c (y-p) = high χ a c (x-p)) :
    T.card ≤ 2*a := by
  obtain ⟨D, hd⟩ := b.top ha hx
  have hm := (b.bounds ha hx).2.2
  refine le_trans (card_le_card_of_injOn (t := D) (fun y => y-x) ?_ ?_) ?_
  · intro y hy
    obtain ⟨hlt, hc, hh⟩ := he y hy
    by_contra hn
    exact b.noHigher av (ht hy) hm hh.le (hd.extend (b.valid x hx).1 hlt hc hn)
  · intro y hy z hz h
    have := (he y hy).1
    have := (he z hz).1
    dsimp at h
    omega
  · rw [hd.1]; omega

/-- In a common lower rank, too many incoming edges would give a robust
representation one level higher, by avoiding the two translates of `F`. -/
theorem Fan.incoming (b : Fan χ N p c B) (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (hy : y ∈ B) (T : Finset ℕ) (ht : T ⊆ B)
    (he : ∀ x ∈ T, x < y ∧ χ (y-x) = c ∧ low χ a c (x-p) = low χ a c (y-p)) :
    T.card ≤ 2*a := by
  by_contra! h
  let m := low χ a c (y-p)
  have hm : m ≤ a := (b.bounds ha hy).2.1.trans (b.bounds ha hy).2.2
  apply b.noRobust av hy hm rfl
  intro F hf
  change F.card + (m+1) ≤ a+1 at hf
  let bad := insert ((y+p)/2) (F.image (fun d => y-d) ∪ F.image (fun d => p+d))
  have hbad : bad.card ≤ 2*a := by
    have hpos : 1 ≤ m := (b.bounds ha hy).1
    refine (card_insert_le _ _).trans (Nat.le_trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) 1) ?_)
    omega
  obtain ⟨x, hxt, hx⟩ := not_subset.mp (show ¬ T ⊆ bad from fun hs =>
    (not_lt.mpr ((card_le_card hs).trans hbad)) h)
  obtain ⟨hxy, hc, hl⟩ := he x hxt
  have hpx := (b.valid x (ht hxt)).1
  have hdiff : y-x ∉ F := fun hd => hx (mem_insert_of_mem (mem_union_left _
    (mem_image.mpr ⟨_, hd, by omega⟩)))
  have hdist : x-p ∉ F := fun hd => hx (mem_insert_of_mem (mem_union_right _
    (mem_image.mpr ⟨_, hd, by omega⟩)))
  by_cases e : m = 1
  · have eq : y-x ≠ x-p := fun heq => hx (mem_insert.mpr (.inl (by omega)))
    have hd : Rep χ c (x-p) 1 {x-p} := by
      simp [Rep, Nat.sub_pos_of_lt hpx, (b.valid x (ht hxt)).2.2]
    rw [e]
    exact ⟨_, hd.extend hpx hxy hc (by simpa using eq),
      disjoint_insert_left.mpr ⟨hdiff, by simpa using hdist⟩⟩
  have hb : (insert (y-x) F).card + m ≤ a+1 := by
    rw [card_insert_of_notMem hdiff]; omega
  obtain ⟨D, hD, hdis⟩ := low_spec ha hl e (insert (y-x) F) hb
  obtain ⟨hn, hf'⟩ := disjoint_insert_right.mp hdis
  exact ⟨_, hD.extend hpx hxy hc hn, disjoint_insert_left.mpr ⟨hdiff, hf'⟩⟩

end TruthMines.IrvingNumbers
