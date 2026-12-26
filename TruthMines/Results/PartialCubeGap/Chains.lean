module

public import TruthMines.Results.PartialCubeGap.Paths

/-!
# Paths from the empty row

Each row lies at the end of a chain in the class, adding one site
at a time. We also use the blocks of a binary vector on a product.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap

open Finset

variable {X I : Type} [DecidableEq X] {C : Finset (Finset X)}

structure ChainTo (C : Finset (Finset X)) (t : Finset X) where
  rows : Finset (Finset X)
  top : t ∈ rows
  sub : rows ⊆ C
  bound : ∀ a ∈ rows, a ⊆ t
  total : ∀ a ∈ rows, ∀ b ∈ rows, a ⊆ b ∨ b ⊆ a
  down : ∀ a ∈ rows, a ≠ ∅ → ∃ j ∈ a, a.erase j ∈ rows

theorem chain_exists (hc : Steps C) (h0 : ∅ ∈ C) (t : Finset X) (ht : t ∈ C) :
    Nonempty (ChainTo C t) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases hz : t = ∅
    · subst t
      exact ⟨⟨{∅}, mem_singleton_self _, singleton_subset_iff.mpr h0, by simp,
        by simp, by simp⟩⟩
    obtain ⟨j,hj,_,he⟩ := (hc t ht ∅ h0 hz).resolve_right (by simp)
    obtain ⟨p⟩ := ih (t.erase j) (erase_ssubset hj) he
    have le (a) (ha : a ∈ insert t p.rows) : a ⊆ t := by
      rcases mem_insert.mp ha with rfl | h
      · exact Subset.rfl
      exact (p.bound _ h).trans (erase_subset _ _)
    refine ⟨⟨insert t p.rows, mem_insert_self .., insert_subset_iff.mpr ⟨ht,p.sub⟩, le, ?_, ?_⟩⟩
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha'
      · exact .inr (le _ hb)
      rcases mem_insert.mp hb with rfl | hb'
      · exact .inl (le _ ha)
      exact p.total _ ha' _ hb'
    intro a ha hn
    rcases mem_insert.mp ha with rfl | ha'
    · exact ⟨j,hj,mem_insert_of_mem p.top⟩
    obtain ⟨i,hi,hu⟩ := p.down _ ha' hn
    exact ⟨i,hi,mem_insert_of_mem hu⟩

theorem ChainTo.reduce {t a b : Finset X} (p : ChainTo C t) (ha : a ∈ p.rows)
    (hb : b ∈ p.rows) (h : ¬ a ⊆ b) : ∃ j ∈ a, j ∉ b ∧ a.erase j ∈ p.rows := by
  obtain ⟨j,hj,he⟩ := p.down _ ha (fun h' => h (h'.symm ▸ empty_subset _))
  refine ⟨j,hj,fun hjb => ?_,he⟩
  rcases p.total _ he _ hb with le | le
  · exact h (by simpa [insert_erase hj] using (insert_subset_iff.mpr ⟨hjb,le⟩))
  exact notMem_erase j a (le hjb)

variable [Fintype X] [DecidableEq I]

def part (s : Finset (I × X)) (i : I) := univ.filter fun x => (i,x) ∈ s

@[simp] theorem mem_part {s : Finset (I × X)} {i : I} {x : X} :
    x ∈ part s i ↔ (i,x) ∈ s := by simp [part]

theorem part_ext {s t : Finset (I × X)} (h : ∀ i, part s i = part t i) : s = t := by
  ext ⟨i,x⟩
  rw [← mem_part, h, mem_part]

theorem part_subset {s t : Finset (I × X)} (h : s ⊆ t) (i : I) :
    part s i ⊆ part t i := fun _ hx => mem_part.mpr (h (mem_part.mp hx))

@[simp] theorem part_erase (s : Finset (I × X)) (i : I) (x : X) :
    part (s.erase (i,x)) i = (part s i).erase x := by ext; simp

theorem part_erase_of_ne (s : Finset (I × X)) {i j : I} (h : j ≠ i) (x : X) :
    part (s.erase (i,x)) j = part s j := by ext; simp [h]

def atLine (i : I) : X ↪ I × X := ⟨fun x => (i,x), fun _ _ h => (Prod.mk.inj h).2⟩

omit [Fintype X] [DecidableEq X] [DecidableEq I] in
@[simp] theorem mem_line {t : Finset X} {i j : I} {x : X} :
    (j,x) ∈ t.map (atLine i) ↔ j = i ∧ x ∈ t := by
  rw [mem_map]
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (i,a) = (j,x) from e)
    exact ⟨e₁.symm, e₂ ▸ ha⟩
  rintro ⟨rfl,hx⟩
  exact ⟨x,hx,rfl⟩

@[simp] theorem part_line (t : Finset X) (i : I) :
    part (t.map (atLine i)) i = t := by ext; rw [mem_part,mem_line,and_iff_right rfl]

theorem part_line_of_ne (t : Finset X) {i j : I} (h : j ≠ i) :
    part (t.map (atLine i)) j = ∅ := by ext; rw [mem_part,mem_line]; simp [h]

theorem on_one {s : Finset (I × X)} {i : I} (h : ∀ j, j ≠ i → part s j = ∅) :
    s = (part s i).map (atLine i) := by
  apply part_ext
  intro j
  by_cases e : j = i
  · rw [e, part_line]
  rw [h _ e, part_line_of_ne _ e]

end TruthMines.Results.PartialCubeGap
