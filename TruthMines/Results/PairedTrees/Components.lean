module

public import TruthMines.Results.PairedTrees.Links

/-! Complete finite trees of simultaneous moves.

A root has one child for every common letter. After following an edge
the same rule applies except for the incoming inverse. The two endpoint
types can be chosen independently among occurrences of the inverse ports.
These are precisely tree components allowed by the local matching data.
The inductive predicate records the sum of an arbitrary vertex function
over such a tree, with no bound on its height. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

abbrev Blocks {T : Type} (P S : T → Type) (M : Type) :=
  (s : Letter T) → Matrix (P s.2) (S s.2) M

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]
variable {B : Type} {S : T → Type} [Fintype B] [∀ t, Fintype (S t)]
variable {M : Type} [AddCommMonoid M]
variable (a : Model A P) (b : Model B S) (f : A → B → M)

/-- Contribution from all children with one specified outgoing letter. -/
def along (x : A) (y : B) (s : Letter T) (C : Blocks P S M) : M :=
  ∑ i, ∑ j, if a.sees x s i ∧ b.sees y s j then C s i j else 0

/-- Branch reached via an oriented letter with ports `i,j`.
The value is the sum *beyond* the incoming edge. -/
inductive Branch : (s : Letter T) → P s.2 → S s.2 → M → Prop
  | grow (s : Letter T) (i : P s.2) (j : S s.2) (x : A) (y : B)
      (hx : a.sees x (rev s) i) (hy : b.sees y (rev s) j)
      (C : Blocks P S M)
      (children : ∀ u : Letter T, u ≠ rev s → ∀ k l, a.sees x u k → b.sees y u l →
        Branch u k l (C u k l)) :
      Branch s i j (f x y + ∑ u ∈ univ.erase (rev s), along a b x y u C)

/-- A possible component sum. The two types in the root have no
incoming edge, so every common letter has to be continued. -/
def ComponentSum (z : M) : Prop :=
  ∃ (x : A) (y : B) (C : Blocks P S M),
    (∀ u : Letter T, ∀ k l, a.sees x u k → b.sees y u l →
      Branch a b f u k l (C u k l)) ∧ z = f x y + ∑ u, along a b x y u C

omit [Fintype T] in
theorem along_eq (x : A) (y : B) (s : Letter T) {i : P s.2} {j : S s.2}
    (hi : a.sees x s i) (hj : b.sees y s j) (C : Blocks P S M) :
    along a b x y s C = C s i j := by
  unfold along
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hi, hj]
    · intro l _ hl
      have hn : ¬ b.sees y s l := fun h => hl (b.thin y s l j h hj)
      simp [hn]
    · simp
  · intro k _ hk
    have hn : ¬ a.sees x s k := fun h => hk (a.thin x s k i h hi)
    simp [hn]
  · simp

variable {a b f}

/-- A completed branch can be attached to a chosen completion across
the incoming edge, without changing any of its descendants. -/
theorem Branch.glue (C : Blocks P S M)
    (hc : ∀ s i j, Branch a b f s i j (C s i j))
    {s : Letter T} {i : P s.2} {j : S s.2} {z : M}
    (h : Branch a b f s i j z) : ComponentSum a b f (z + C (rev s) i j) := by
  cases h with
  | grow s i j x y hx hy D hd =>
    let E : Blocks P S M := fun u => if u = rev s then C u else D u
    refine ⟨x, y, E, ?_, ?_⟩
    · intro u k l hk hl
      unfold E
      split
      · exact hc _ _ _
      · rename_i hn
        exact hd u hn k l hk hl
    · have he : along a b x y (rev s) E = C (rev s) i j := by
        rw [along_eq a b x y _ hx hy]
        simp [E]
      have hsum : ∑ u ∈ univ.erase (rev s), along a b x y u E =
          ∑ u ∈ univ.erase (rev s), along a b x y u D := by
        refine sum_congr rfl fun u hu => ?_
        simp [along, E, (mem_erase.mp hu).1]
      rw [← Finset.sum_erase_add _ _ (mem_univ (rev s)), he, hsum, add_assoc]

end TruthMines.Results.PairedTrees
