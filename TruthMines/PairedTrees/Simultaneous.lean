module

public import TruthMines.PairedTrees.Matching
public import TruthMines.PairedTrees.Queries

/-! Queries to two independent tables of matchings. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}

/-- Vertex types on the two finite populations. -/
structure Population (a : Model A P) (b : Model B S) (X Y : Type) where
  left : X → A
  right : Y → B

abbrev Log (T X Y : Type) := History ((X × Y) × Letter T) (X × Y)

/-- Distinct in both populations. -/
def Apart (x y : X × Y) : Prop := x.1 ≠ y.1 ∧ x.2 ≠ y.2

theorem Apart.flip {x y : X × Y} (h : Apart x y) : Apart y x :=
  ⟨h.1.symm, h.2.symm⟩

namespace Population
variable (d : Population a b X Y)

abbrev Config := Matching a d.left × Matching b d.right

def carries (x : X × Y) (s : Letter T) (i : P s.2) (j : S s.2) : Prop :=
  a.sees (d.left x.1) s i ∧ b.sees (d.right x.2) s j

def live (x : X × Y) (s : Letter T) : Prop := ∃ i j, d.carries x s i j

/-- An inactive query is deterministic and reveals nothing. -/
def query (ω : d.Config) (q : (X × Y) × Letter T) : X × Y :=
  if d.live q.1 q.2 then (ω.1.val q.1.1 q.2, ω.2.val q.1.2 q.2) else q.1

variable {d} {x y : X × Y} {s : Letter T}

theorem hit (ω : d.Config) (hx : d.live x s) :
    d.query ω (x, s) = (ω.1.val x.1 s, ω.2.val x.2 s) := by simp [query, hx]

theorem opposite (ω : d.Config) {i : P s.2} {j : S s.2} (hx : d.carries x s i j) :
    d.carries (d.query ω (x, s)) (rev s) i j := by
  rw [hit ω ⟨i, j, hx⟩]
  exact ⟨ω.1.property.meets _ _ i hx.1, ω.2.property.meets _ _ j hx.2⟩

theorem back (ω : d.Config) (hx : d.live x s) :
    d.query ω (d.query ω (x, s), rev s) = x := by
  obtain ⟨i, j, hi⟩ := hx
  rw [hit ω (s := rev s) ⟨i, j, opposite ω hi⟩, hit ω ⟨i, j, hi⟩]
  exact Prod.ext (ω.1.property.back _ _ i hi.1) (ω.2.property.back _ _ j hi.2)

theorem apart_image (ω : d.Config) (hx : d.live x s) (hy : d.live y s)
    (h : Apart x y) : Apart (d.query ω (x, s)) (d.query ω (y, s)) := by
  obtain ⟨i, j, hi⟩ := hx
  obtain ⟨k, l, hk⟩ := hy
  rw [hit ω ⟨i, j, hi⟩, hit ω ⟨k, l, hk⟩]
  constructor
  · intro he
    apply h.1
    rw [← ω.1.property.back x.1 _ _ hi.1, ← ω.1.property.back y.1 _ _ hk.1]
    exact congrArg (fun z => ω.1.val z (rev s)) he
  · intro he
    apply h.2
    rw [← ω.2.property.back x.2 _ _ hi.2, ← ω.2.property.back y.2 _ _ hk.2]
    exact congrArg (fun z => ω.2.val z (rev s)) he

/-- Neither of the two source slots is constrained by a past answer. -/
def Free (d : Population a b X Y) (h : Log T X Y) (x : X × Y) (s : Letter T) : Prop :=
  ∀ r ∈ h, d.live r.1.1 r.1.2 →
    (r.1.2 = s → Apart r.1.1 x) ∧ (rev r.1.2 = s → Apart r.2 x)

end Population

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]

variable {d : Population a b X Y} {h : Log T X Y} {x : X × Y} {s : Letter T}

theorem Free.answer (hf : d.Free h x s) (hx : d.live x s)
    {ω : d.Config} (hw : ω ∈ pool d.query h) :
    d.Free h (d.query ω (x, s)) (rev s) := by
  rintro ⟨⟨z,u⟩,w⟩ hr hl
  have hp := hf _ hr hl
  have he : d.query ω (z, u) = w := mem_pool.mp hw _ hr
  subst w
  change d.live z u at hl
  change (u = rev s → _) ∧ (rev u = rev s → _)
  constructor
  · intro hu
    subst u
    have hh := hp.2 (rev_rev s)
    have hback := back ω hl
    rw [rev_rev] at hback
    have hlive : d.live (d.query ω (z, rev s)) s := by
      obtain ⟨i, j, hij⟩ := hl
      have hh' : d.live (d.query ω (z, rev s)) (rev (rev s)) := ⟨i, j, opposite ω hij⟩
      rwa [rev_rev] at hh'
    have hsep := apart_image ω hlive hx hh
    rwa [hback] at hsep
  · intro hu
    have he := congrArg rev hu
    rw [rev_rev, rev_rev] at he
    subst u
    exact apart_image ω hl hx (hp.1 rfl)

end Population

end TruthMines.PairedTrees
