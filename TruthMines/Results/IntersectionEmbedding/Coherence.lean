module

public import TruthMines.Results.IntersectionEmbedding.Slots
public import Mathlib.Data.Fintype.Powerset

/-!
# Stabilizing comparisons on nested families

The template uses all subsets of a finite alphabet as row labels. A row labeled
by S has zeros at S. We start with a separate copy of every nested family
of such rows. Gluing along zero entries allows all copies to give the same
answer to each comparison of two zeros in a row.
-/

@[expose] public section

namespace TruthMines.Results.IntersectionEmbedding

open Finset

variable {B V : Type}

def Nested (L : Finset (Finset B)) : Prop :=
  ∀ s ∈ L, ∀ t ∈ L, s ⊆ t ∨ t ⊆ s

abbrev Test (B : Type) := Finset B × B × B

abbrev Paint (B V : Type) := (Finset B × V) → (B × V) → (B × V) → Bool

def Valid (q : Test B) : Prop :=
  q.2.1 ∈ q.1 ∧ q.2.2 ∈ q.1 ∧ q.2.1 ≠ q.2.2

def Coherent (Z : Table B V) (Q : Finset (Test B)) : Prop :=
  ∀ c : Paint B V, ∃ d : Test B → Bool, ∀ L, Nested L →
    ∃ (r : Finset B → V) (x : B → V),
      (∀ s ∈ L, ∀ i, Z (s, r s) (i, x i) ↔ i ∉ s) ∧
      ∀ s ∈ L, ∀ i j, (s, i, j) ∈ Q →
        c (s, r s) (i, x i) (j, x j) = d (s, i, j)

/-- Disjoint copies of chains of rows. -/
def start (B : Type) : Table B (Finset (Finset B)) :=
  fun r x => r.2 = x.2 ∧ Nested r.2 ∧ r.1 ∈ r.2 ∧ x.1 ∉ r.1

theorem start_free (B : Type) : CrownFree (start B) := by
  intro r x h
  have e := (h 0 2).mpr (by decide)
  have f := (h 1 2).mpr (by decide)
  have eq : (r 0).2 = (r 1).2 := e.1.trans f.1.symm
  have d₀ : (x 0).1 ∈ (r 0).1 := by
    by_contra hn
    have e' := (h 1 0).mpr (by decide)
    exact (h 0 0).mp ⟨eq.trans e'.1, e.2.1, e.2.2.1, hn⟩ rfl
  have d₁ : (x 1).1 ∈ (r 1).1 := by
    by_contra hn
    have e' := (h 0 1).mpr (by decide)
    exact (h 1 1).mp ⟨eq.symm.trans e'.1, f.2.1, f.2.2.1, hn⟩ rfl
  rcases e.2.1 _ e.2.2.1 (r 1).1 (by rw [eq]; exact f.2.2.1) with a | b
  · exact ((h 1 0).mpr (by decide)).2.2.2 (a d₀)
  · exact ((h 0 1).mpr (by decide)).2.2.2 (b d₁)

/-- All the specified comparisons on a copy of the input table depend only
on the three labels. Rows and columns with the same label can still have
distinct vertices in that copy. -/
def Stabilizes {U : Type} (A : Table B U) (Z : Table B V) (Q : Finset (Test B)) : Prop :=
  ∀ c : Paint B V, ∃ (d : Test B → Bool) (r : Finset B → U → V) (x : B → U → V),
    (∀ s u i v, Z (s, r s u) (i, x i v) ↔ A (s, u) (i, v)) ∧
    ∀ s i j, (s, i, j) ∈ Q → ∀ u v w,
      c (s, r s u) (i, x i v) (j, x j w) = d (s, i, j)

variable {U : Type} {A : Table B U}

private theorem more [Finite V] {Z : Table B V} (hz : Respects Z) (hf : CrownFree Z)
    {Q : Finset (Test B)} (hc : Stabilizes A Z Q) {s : Finset B} {i j : B}
    (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) [DecidableEq B] :
    ∃ (T : Type) (_ : Finite T) (Y : Table B T), Respects Y ∧ CrownFree Y ∧
      Stabilizes A Y (insert (s, i, j) Q) := by
  obtain ⟨I, W, hI, hW, b, hb, hm⟩ := exists_clean_boxes V
  obtain ⟨h₁, h₂⟩ := glue_table hz hf hb hi hj
  refine ⟨Room I V W, inferInstance, _, h₁, h₂, ?_⟩
  intro c
  obtain ⟨p, a, ha⟩ := hm fun u v w => c (s, .inl u) (i, .inl v) (j, .inl w)
  let f := move b (rowSlot s) p
  let g := move b (colSlot i j) p
  obtain ⟨d, r, x, he, ht⟩ := hc fun r x y => c (f r) (g x) (g y)
  refine ⟨fun q => if q = (s, i, j) then a else d q,
    fun t u => send b (rowSlot s) p t (r t u),
    fun k v => send b (colSlot i j) p k (x k v), ?_, ?_⟩
  · intro t u k v
    exact (glued_iff (off_slot hz b hi hj) p (t, r t u) (k, x k v)).trans (he t u k v)
  · intro t k l hq u v w
    by_cases eq : (t, k, l) = (s, i, j)
    · obtain ⟨rfl, e⟩ := Prod.mk.inj eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simpa [send, rowSlot, colSlot, hn.symm] using ha (r t u) (x k v) (x l w)
    · simp only [ite_eq_right eq]
      exact ht t k l ((mem_insert.mp hq).resolve_left eq) u v w

/-- Stabilize comparisons between pairs of zeros of any finite labeled
table, preserving the absence of four-crowns. -/
theorem stabilize [Finite U] (ha : Respects A) (hf : CrownFree A)
    (Q : Finset (Test B)) (h : ∀ q ∈ Q, Valid q) :
    ∃ (T : Type) (_ : Finite T) (Y : Table B T),
      Respects Y ∧ CrownFree Y ∧ Stabilizes A Y Q := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨U, inferInstance, A, ha, hf, fun _ =>
      ⟨fun _ => false, fun _ => id, fun _ => id, fun _ _ _ _ => Iff.rfl, ?_⟩⟩
    exact fun _ _ _ he => (notMem_empty _ he).elim
  | @insert q Q _ ih =>
    obtain ⟨s, i, j⟩ := q
    obtain ⟨hi, hj, hn⟩ := h (s, i, j) (mem_insert_self ..)
    obtain ⟨V, hV, Z, hz, hfree, hc⟩ := ih fun q hq => h q (mem_insert_of_mem hq)
    exact more hz hfree hc hi hj hn

/-- All two-colorings of row-wise comparisons induce a single template
coloring that can be read on copies of every nested family. -/
theorem exists_coherent (B : Type) [Finite B] :
    ∃ (T : Type) (_ : Finite T) (Z : Table B T), CrownFree Z ∧
      ∀ c : Paint B T, ∃ d : Test B → Bool, ∀ L, Nested L →
        ∃ (r : Finset B → T) (x : B → T),
          (∀ s ∈ L, ∀ i, Z (s, r s) (i, x i) ↔ i ∉ s) ∧
          ∀ s ∈ L, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
            c (s, r s) (i, x i) (j, x j) = d (s, i, j) := by
  classical
  let := Fintype.ofFinite B
  let Q := univ.filter (Valid (B := B))
  obtain ⟨T, hT, Z, _, hf, hs⟩ :=
    stabilize (fun _ _ he => he.2.2.2) (start_free B) Q fun _ h => (mem_filter.mp h).2
  have hc : Coherent Z Q := by
    intro c
    obtain ⟨d, r, x, he, ht⟩ := hs c
    refine ⟨d, fun L hL => ⟨fun s => r s L, fun i => x i L, ?_, ?_⟩⟩
    · intro s h i
      exact (he s L i L).trans ⟨fun e => e.2.2.2, fun e => ⟨rfl, hL, h, e⟩⟩
    exact fun s _ i j h => ht s i j h L L L
  refine ⟨T, hT, Z, hf, fun c => ?_⟩
  obtain ⟨d, hd⟩ := hc c
  refine ⟨d, fun L hL => ?_⟩
  obtain ⟨r, x, h₁, h₂⟩ := hd L hL
  exact ⟨r, x, h₁, fun s hs i hi j hj hn =>
    h₂ s hs i j (mem_filter.mpr ⟨mem_univ _, hi, hj, hn⟩)⟩

end TruthMines.Results.IntersectionEmbedding
