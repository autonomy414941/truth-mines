module

public import TruthMines.MixedHammingCodes.FourTrits

/-!
# Ternary sections of mixed Hamming codes

Delete the first trit. The three resulting sections each retain the full
minimum distance and have cross distances at least one less. The three
finite exclusions in the distance-seven application are checked outside
Lean in `experiments/mixed-code-ternary-sections`.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes.BinarySections

open Finset

variable {b t d m n u v : ℕ}

def Across (d : ℕ) (x : Fin n → Word b t) (y : Fin u → Word b t) : Prop :=
  ∀ i j, d ≤ 1 + distance (x i) (y j)

def NoTriple (b t d n u v : ℕ) : Prop :=
  ¬ ∃ (x : Fin n → Word b t) (y : Fin u → Word b t) (z : Fin v → Word b t),
    Separated d x ∧ Separated d y ∧ Separated d z ∧
    Across d x y ∧ Across d x z ∧ Across d y z

/-- Exclude a large first section, allowing either of the other sections to be empty. -/
def NoLargeTriple (b t d m k : ℕ) : Prop :=
  ∀ n u v, n + u + v = m → k ≤ n → v ≤ u → NoTriple b t d n u v

private def countTrit (w : Fin m → Word b (t+1)) (a : Fin 3) : ℕ :=
  (univ.filter fun i => (w i).2 0 = a).card

private def dropTrit (w : Word b (t+1)) : Word b t :=
  (w.1, fun j => w.2 j.succ)

private theorem extractTrit {w : Fin m → Word b (t+1)} (hw : Separated d w) (a : Fin 3) :
    ∃ x : Fin (countTrit w a) → Word b t, Separated d x ∧
      ∀ i, ∃ l, (w l).2 0 = a ∧ x i = dropTrit (w l) := by
  let s := univ.filter fun i => (w i).2 0 = a
  let e : Fin (countTrit w a) ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f (i) := (e i).val
  have trit (i) : (w (f i)).2 0 = a := (mem_filter.mp (e i).property).2
  refine ⟨fun i => dropTrit (w (f i)), ?_, fun i => ⟨f i, trit i, rfl⟩⟩
  intro i j hij
  have ne : f i ≠ f j := (Subtype.val_injective.comp e.injective).ne hij
  have h := hw _ _ ne
  unfold distance hamming at h
  rw [Fin.sum_univ_succ, trit i, trit j, ite_eq_left rfl, zero_add] at h
  exact h

private theorem acrossTrit {w : Fin m → Word b (t+1)} (hw : Separated d w)
    {a a' : Fin 3} (ne : a ≠ a') {x : Fin n → Word b t} {y : Fin u → Word b t}
    (hx : ∀ i, ∃ l, (w l).2 0 = a ∧ x i = dropTrit (w l))
    (hy : ∀ i, ∃ l, (w l).2 0 = a' ∧ y i = dropTrit (w l)) :
    Across d x y := by
  intro i j
  obtain ⟨p, hp, ep⟩ := hx i
  obtain ⟨q, hq, eq⟩ := hy j
  have h := hw p q (fun e => ne (hp.symm.trans (e ▸ hq)))
  unfold distance hamming at h
  rw [Fin.sum_univ_succ, hp, hq, ite_eq_right ne, Nat.add_left_comm] at h
  rw [ep, eq]
  exact h

theorem upper_of_triples
    (ex : ∀ n u v, n + u + v = m → v ≤ u → u ≤ n → NoTriple b t d n u v)
    {k : ℕ} (hc : HasCode b (t+1) d k) : k < m := by
  obtain ⟨w, hw⟩ := hc
  by_contra! h
  let f (i : Fin m) := Fin.castLE h i
  let w' := w ∘ f
  have hw' : Separated d w' := fun i j hij => hw (f i) (f j) (fun e => hij (Fin.ext
    (congrArg (fun a : Fin k => a.val) e)))
  let s := countTrit w'
  have sum : s 0 + s 1 + s 2 = m := by
    simpa [s, countTrit, Fin.sum_univ_succ, Nat.add_assoc] using
      sum_fiberwise univ (fun i => (w' i).2 0) (fun _ => (1 : ℕ))
  have sorted : ∃ a a' a'' : Fin 3, a ≠ a' ∧ a ≠ a'' ∧ a' ≠ a'' ∧
      s a + s a' + s a'' = m ∧ s a'' ≤ s a' ∧ s a' ≤ s a := by
    rcases le_total (s 0) (s 1) with hi | hi
    · by_cases hj : s 1 ≤ s 2
      · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega⟩
      by_cases hl : s 0 ≤ s 2
      · exact ⟨1, 2, 0, by decide, by decide, by decide, by omega⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega⟩
    · by_cases hj : s 0 ≤ s 2
      · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega⟩
      by_cases hl : s 1 ≤ s 2
      · exact ⟨0, 2, 1, by decide, by decide, by decide, by omega⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by omega⟩
  obtain ⟨a, a', a'', h₁, h₂, h₃, hs, hu, hn⟩ := sorted
  obtain ⟨x, hx, px⟩ := extractTrit hw' a
  obtain ⟨y, hy, py⟩ := extractTrit hw' a'
  obtain ⟨z, hz, pz⟩ := extractTrit hw' a''
  exact ex _ _ _ hs hu hn ⟨x, y, z, hx, hy, hz, acrossTrit hw' h₁ px py,
    acrossTrit hw' h₂ px pz, acrossTrit hw' h₃ py pz⟩

theorem nineBitsFourTrits_optimal (large : NoLargeTriple 9 3 7 19 8)
    (even : NoTriple 9 3 7 7 6 6) (uneven : NoTriple 9 3 7 7 7 5) :
    Optimal 9 4 7 18 := by
  refine ⟨⟨nineBitsFourTrits, nineBitsFourTrits_exists.1⟩, fun _ hc =>
    Nat.le_of_lt_succ (upper_of_triples ?_ hc)⟩
  intro n u v hs hu hn
  by_cases h : 8 ≤ n
  · exact large _ _ _ hs h hu
  rcases (show n = 7 ∧ u = 6 ∧ v = 6 ∨ n = 7 ∧ u = 7 ∧ v = 5 by omega) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact even
  · exact uneven

theorem tenBitsFourTrits_shortening (large : NoLargeTriple 9 3 7 19 8)
    (even : NoTriple 9 3 7 7 6 6) (uneven : NoTriple 9 3 7 7 7 5) :
    ∀ k, HasCode 10 4 7 k → k ≤ 36 :=
  shorten (nineBitsFourTrits_optimal large even uneven).2

end TruthMines.MixedHammingCodes.BinarySections
