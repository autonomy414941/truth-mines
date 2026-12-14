module

public import TruthMines.MahlerPeriods.WordCount
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Marking the words that allow a choice of successor

Mark every branching state, the initial state, and one recurrent state.
The last choice handles deterministic periodic tails. Any gap between
consecutive marks is bounded by the number of states plus one.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Set Filter

variable {d : ℕ → ℤ} {m K i j n : ℕ}

/-- A marking of the positions, with at most K + 2 distinct marked words. -/
structure Marking (d : ℕ → ℤ) (m K : ℕ) where
  mark : ℕ → Prop
  tag : ℕ → Fin (K + 2)
  returns : ∀ i, ∃ j, i < j ∧ mark j
  same : ∀ {i j}, block d m i = block d m j → (mark i ↔ mark j)
  read : ∀ {i j}, mark i → mark j → tag i = tag j → block d m i = block d m j
  forced : ∀ {i j}, ¬ mark i → block d m i = block d m j →
    block d m (i + 1) = block d m (j + 1)

theorem marking (hd : (range d).Finite) (h : (branches d m).ncard ≤ K) (start : ℕ) :
    ∃ M : Marking d m K, M.mark start := by
  classical
  have hf := finite_blocks hd m
  have : Finite (range (block d m)) := hf.to_subtype
  have he : ∃ v : range (block d m), ∃ᶠ i in atTop, block d m i = v.val := by
    apply frequently_exists.mp
    exact (Eventually.of_forall fun i => ⟨⟨_, mem_range_self i⟩, rfl⟩).frequently
  obtain ⟨v, hv⟩ := he
  let S := insert (block d m start) (insert v.val (branches d m))
  have hs : S.Finite := ((hf.subset branches_subset).insert _).insert _
  have hn : S.ncard ≤ K + 2 :=
    (ncard_insert_le ..).trans (Nat.add_le_add_right
      ((ncard_insert_le ..).trans (Nat.add_le_add_right h 1)) 1)
  let _ := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hn
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin (K + 2)) by simpa using hn)
  let P (i : ℕ) := block d m i ∈ S
  let f (i : ℕ) := if hi : P i then g ⟨_, hi⟩ else 0
  refine ⟨⟨P, f, ?_, ?_, ?_, ?_⟩, mem_insert _ _⟩
  · intro i
    obtain ⟨j, hj, hj'⟩ := (hv.and_eventually (eventually_gt_atTop i)).exists
    exact ⟨j, hj', by simp [P, hj, S]⟩
  · intro i j he
    simp only [P, he]
  · intro i j hi hj he
    simp only [f, dite_eq_left hi, dite_eq_left hj] at he
    exact congrArg Subtype.val (g.injective he)
  · intro i j hi he
    by_contra hne
    exact hi (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨i, j, rfl, he.symm, hne⟩))

namespace Marking

variable (M : Marking d m K)

/-- Consecutive marked positions. -/
def Gap (i j : ℕ) : Prop :=
  i < j ∧ M.mark i ∧ M.mark j ∧ ∀ k, i < k → k < j → ¬ M.mark k

theorem split (hi : M.mark i) (hn : 0 < n) :
    ∃ u v, i ≤ u ∧ u < i + n ∧ i + n ≤ v ∧ M.Gap u v := by
  classical
  let u := Nat.findGreatest M.mark (i + n - 1)
  have he : i ≤ i + n - 1 := by omega
  have h₁ : i ≤ u := Nat.le_findGreatest he hi
  have h₂ : u ≤ i + n - 1 := Nat.findGreatest_le _
  have h₃ : M.mark u := Nat.findGreatest_spec he hi
  let v := Nat.find (M.returns u)
  have hv : u < v ∧ M.mark v := Nat.find_spec (M.returns u)
  have h₄ : v ≤ i + n - 1 → v ≤ u := fun h => Nat.le_findGreatest h hv.2
  exact ⟨u, v, h₁, by omega, by omega, hv.1, h₃, hv.2, fun k hu hk hh =>
    Nat.find_min (M.returns u) hk ⟨hu, hh⟩⟩

theorem propagate {a c l : ℕ} (h : block d m a = block d m c)
    (hf : ∀ k, a ≤ k → k < a + l → ¬ M.mark k) :
    block d m (a + l) = block d m (c + l) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [← add_assoc, ← add_assoc]
    exact M.forced (hf _ (by omega) (by omega)) (ih (fun k hk h' => hf k hk (by omega)))

theorem gap_bound (hd : (range d).Finite) (h : M.Gap i j) :
    j - i ≤ words d m + 1 := by
  classical
  let V := range (block d m)
  let _ := (finite_blocks hd m).fintype
  have hv : Fintype.card V = words d m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  by_contra! h'
  let g (t : Fin (words d m + 1)) : V := ⟨_, mem_range_self (i + 1 + t.val)⟩
  obtain ⟨a, c, hac, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by rw [hv, Fintype.card_fin]; omega)
  have ht (u v : Fin (words d m + 1)) (huv : u < v) (heq : g u = g v) : False := by
    let p := i + 1 + u.val
    let q := i + 1 + v.val
    have hu : i < p := by unfold p; omega
    have hq : p < q := by unfold p q; omega
    have hj : q < j := by unfold q; omega
    have he' : block d m p = block d m q := congrArg Subtype.val heq
    have hk := M.propagate (l := j - q) he' (fun k hk hl => h.2.2.2 k (by omega) (by omega))
    rw [Nat.add_sub_of_le hj.le] at hk
    exact h.2.2.2 _ (by omega) (by omega) ((M.same hk).mpr h.2.2.1)
  exact (lt_or_gt_of_ne hac).elim (fun ha => ht _ _ ha he) (fun ha => ht _ _ ha he.symm)

end Marking

end TruthMines.MahlerPeriods.Digits
