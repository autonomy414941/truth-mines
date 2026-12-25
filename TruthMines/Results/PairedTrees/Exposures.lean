module

public import TruthMines.Results.PairedTrees.Simultaneous

/-! Tracking unused slots during an adaptive tree exposure. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]
variable {d : Population a b X Y} {h : Log T X Y} {x y z : X × Y} {s : Letter T}

def used (h : Log T X Y) : Finset (X × Y) :=
  h.toFinset.image (fun r => r.1.1) ∪ h.toFinset.image Prod.snd

def Fresh (h : Log T X Y) (x y : X × Y) : Prop :=
  ∀ z ∈ insert x (used h), Apart z y

omit [Fintype X] [Fintype Y] [Fintype T] in
theorem used_size (h : Log T X Y) : (used h).card ≤ 2 * h.length := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (List.toFinset_card_le _))
    (card_image_le.trans (List.toFinset_card_le _)))

omit [Fintype X] [Fintype Y] [Fintype T] in
theorem used_more (h : Log T X Y) (x y : X × Y) (s : Letter T) :
    insert x (used h) ⊆ used (((x, s), y) :: h) := by
  simp only [used, List.toFinset_cons, image_insert]
  intro z hz
  simp only [mem_insert, mem_union] at hz ⊢
  tauto

omit [Fintype X] [Fintype Y] [Fintype T] in
theorem Fresh.free (hy : Fresh h x y) (d : Population a b X Y) (u : Letter T) :
    d.Free h y u := by
  intro r hr _
  exact ⟨fun _ => hy _ (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (List.mem_toFinset.mpr hr)))),
    fun _ => hy _ (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem _ (List.mem_toFinset.mpr hr))))⟩

omit [Fintype X] [Fintype Y] [Fintype T] in
theorem Fresh.after (hy : Fresh h x y) (d : Population a b X Y)
    {u : Letter T} (hu : u ≠ rev s) : d.Free (((x, s), y) :: h) y u := by
  intro r hr hl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨fun _ => hy x (mem_insert_self ..), fun e => (hu e.symm).elim⟩
  · exact hy.free d u r hr hl

/-- Only the specified outgoing letters at the source, and previously
untouched vertices, can have been exposed. -/
structure Keeps (d : Population a b X Y) (h l : Log T X Y)
    (x : X × Y) (U : Finset (Letter T)) : Prop where
  pool_le : pool d.query l ⊆ pool d.query h
  used_le : used h ⊆ used l
  safe : ∀ z ∈ insert x (used h), ∀ u, Apart z x ∨ u ∉ U →
    d.Free h z u → d.Free l z u

variable {l m : Log T X Y} {U V : Finset (Letter T)}

theorem Keeps.refl (d : Population a b X Y) (h : Log T X Y) (x : X × Y)
    (U : Finset (Letter T)) : d.Keeps h h x U :=
  ⟨Subset.rfl, Subset.rfl, fun _ _ _ _ he => he⟩

theorem Keeps.trans (h₁ : d.Keeps h l x U) (h₂ : d.Keeps l m x V) :
    d.Keeps h m x (U ∪ V) := by
  refine ⟨h₂.pool_le.trans h₁.pool_le, h₁.used_le.trans h₂.used_le, ?_⟩
  intro z hz u hu hf
  rw [mem_union, not_or] at hu
  exact h₂.safe z (insert_subset_insert x h₁.used_le hz) u (hu.imp_right And.right)
    (h₁.safe z hz u (hu.imp_right And.left) hf)

theorem Fresh.descend (hy : Fresh h x y)
    (hl : d.Keeps (((x, s), y) :: h) l y U) : d.Keeps h l x {s} := by
  refine ⟨?_, ?_, ?_⟩
  · refine hl.pool_le.trans ?_
    intro ω hw
    exact mem_pool.mpr fun r hr => mem_pool.mp hw r (List.mem_cons_of_mem _ hr)
  · exact ((subset_insert ..).trans (used_more h x y s)).trans hl.used_le
  · intro z hz u hu hf
    apply hl.safe z (mem_insert_of_mem (used_more h x y s hz)) u (Or.inl (hy z hz))
    intro r hr hv
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun e => (hu.resolve_right (fun hn => hn (mem_singleton.mpr e.symm))).flip,
        fun _ => (hy z hz).flip⟩
    · exact hf r hr hv

end Population

end TruthMines.Results.PairedTrees
