module

public import TruthMines.Results.LogBipartisation.Reach

/-!
# Shortest paths in an ordered graph
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Ordered

abbrev Edges := Finset (ℕ × ℕ)

def link (E : Edges) (u v : ℕ) : Prop :=
  (min u v, max u v) ∈ E

def crossing (E : Edges) (k : ℕ) : Edges :=
  E.filter fun e => e.1 ≤ k ∧ k < e.2

def Width (E : Edges) (w : ℕ) : Prop :=
  ∀ k, (crossing E k).card ≤ w

def ball (E : Edges) (x r : ℕ) : Finset ℕ :=
  (insert x (E.image Prod.fst ∪ E.image Prod.snd)).filter
    (Near (link E) (x = ·) r)

variable {E : Edges} {x y r n k : ℕ}

@[simp] lemma mem_ball : y ∈ ball E x r ↔ Near (link E) (x = ·) r y := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  induction r generalizing y with
  | zero =>
    change x = y at h
    exact mem_insert.mpr (.inl h.symm)
  | succ i ih =>
    rcases h with h | ⟨z, _, e⟩
    · exact ih h
    apply mem_insert.mpr
    right
    rcases le_total z y with h | h
    · exact mem_union_right _ (mem_image.mpr ⟨_, e, max_eq_right h⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨_, e, min_eq_right h⟩)

lemma center (E : Edges) (x r : ℕ) : x ∈ ball E x r :=
  mem_ball.mpr (.start rfl)

/-- Vertices of a shortest path are indexed by their actual distance. -/
def OnPath (E : Edges) (x : ℕ) (f : ℕ → ℕ) (v : ℕ) : Prop :=
  ∃ i, f i = v ∧ ∀ j, Near (link E) (x = ·) j v → i ≤ j

private lemma shortest_aux (h : Near (link E) (x = ·) n y)
    (hmin : ∀ j, Near (link E) (x = ·) j y → n ≤ j) :
    ∃ f : ℕ → ℕ, f 0 = x ∧ f n = y ∧
      (∀ i < n, link E (f i) (f (i+1))) ∧
      ∀ i ≤ n, ∀ j, Near (link E) (x = ·) j (f i) → i ≤ j := by
  induction n generalizing y with
  | zero =>
    exact ⟨fun _ => x, rfl, h, by simp, fun i hi j _ => by omega⟩
  | succ n ih =>
    rcases h with h | ⟨z, hz, e⟩
    · have := hmin _ h
      omega
    obtain ⟨g, hg, hgn, ge, gm⟩ := ih hz fun j hj => by
      have := hmin _ (hj.step e)
      omega
    let f := fun i : ℕ => if i ≤ n then g i else y
    have old : ∀ i ≤ n, f i = g i := fun i hi => ite_eq_left hi
    have endp : f (n+1) = y := ite_eq_right (by omega)
    refine ⟨f, (old 0 (Nat.zero_le n)).trans hg, endp, ?_, ?_⟩
    · intro i hi
      by_cases h : i = n
      · rw [h, old n le_rfl, hgn, endp]
        exact e
      · rw [old i (by omega), old (i+1) (by omega)]
        exact ge i (by omega)
    · intro i hi j h
      by_cases h' : i ≤ n
      · rw [old i h'] at h
        exact gm i h' j h
      · rw [show i = n+1 by omega, endp] at h
        exact (show i ≤ n+1 by omega).trans (hmin j h)

lemma path_crossings (h : y ∈ ball E x r) :
    ∃ f : ℕ → ℕ, f 0 = x ∧ ∀ k, (x ≤ k ↔ ¬ y ≤ k) → ∃ e ∈ crossing E k,
      OnPath E x f e.1 ∧ OnPath E x f e.2 := by
  have hex : ∃ n, Near (link E) (x = ·) n y := ⟨r, mem_ball.mp h⟩
  let n := Nat.find hex
  obtain ⟨f, hf, he, step, hm⟩ := shortest_aux (Nat.find_spec hex)
    (fun j hj => Nat.find_min' hex hj)
  change f n = y at he
  refine ⟨f, hf, fun k hk => ?_⟩
  have hdiff : ∃ i < n, (f i ≤ k ↔ ¬ f (i+1) ≤ k) := by
    by_contra! hno
    have hall : ∀ i ≤ n, (f i ≤ k ↔ x ≤ k) := by
      intro i
      induction i with
      | zero => simp [hf]
      | succ i ih =>
        intro hi
        specialize ih (by omega)
        specialize hno i hi
        omega
    have := hall n le_rfl
    rw [he] at this
    tauto
  obtain ⟨i, hi, hdiff⟩ := hdiff
  have hon : OnPath E x f (f i) := ⟨i, rfl, hm i hi.le⟩
  have hon' : OnPath E x f (f (i+1)) := ⟨i+1, rfl, hm (i+1) hi⟩
  refine ⟨(min (f i) (f (i+1)), max (f i) (f (i+1))),
    mem_filter.mpr ⟨step i hi, ?_⟩, ?_⟩
  · dsimp
    omega
  · dsimp
    rcases le_total (f i) (f (i+1)) with hh | hh
    · rw [min_eq_left hh, max_eq_right hh]
      exact ⟨hon, hon'⟩
    · rw [min_eq_right hh, max_eq_left hh]
      exact ⟨hon', hon⟩

end Ordered
end TruthMines.Results.LogBipartisation
