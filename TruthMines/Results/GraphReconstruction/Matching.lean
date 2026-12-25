module

public import TruthMines.Results.GraphReconstruction.Sampling

/-!
# Many disjoint pairs with close neighbourhoods in any counterexample

After the sample separates every distant pair, at most two vertices per
removed vertex can be exceptions if all remaining signatures are distinct.
Hence every small matching of collisions can be extended in a graph that
is not reconstructible.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {V : Type*} {m : ℕ}

/-- The m pairs (x i, y i) use 2m distinct vertices. -/
def DisjointPairs (x y : Fin m → V) : Prop :=
  Function.Injective x ∧ Function.Injective y ∧ ∀ i j, x i ≠ y j

/-- All vertices used by the pairs. -/
def endpoints (x y : Fin m → V) : Finset V := univ.image x ∪ univ.image y

theorem endpoints_card (x y : Fin m → V) : (endpoints x y).card ≤ 2 * m := by
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))

theorem mem_endpoints_left (x y : Fin m → V) (i : Fin m) : x i ∈ endpoints x y :=
  mem_union_left _ (mem_image_of_mem x (mem_univ i))

theorem mem_endpoints_right (x y : Fin m → V) (i : Fin m) : y i ∈ endpoints x y :=
  mem_union_right _ (mem_image_of_mem y (mem_univ i))

private theorem DisjointPairs.extend {x y : Fin m → V} (hp : DisjointPairs x y)
    {u v : V} (hu : u ∉ endpoints x y) (hv : v ∉ endpoints x y) (hne : u ≠ v) :
    DisjointPairs (Fin.cons u x) (Fin.cons v y) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_, hp.1⟩, Fin.cons_injective_iff.mpr ⟨?_, hp.2.1⟩, ?_⟩
  · rintro ⟨i, rfl⟩
    exact hu (mem_endpoints_left x y i)
  · rintro ⟨i, rfl⟩
    exact hv (mem_endpoints_right x y i)
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact hne
    · exact fun h => hu (h.symm ▸ mem_endpoints_right x y _)
    · exact fun h => hv (h ▸ mem_endpoints_left x y _)
    · exact hp.2.2 _ _

variable [Fintype V] {G : SimpleGraph V} {A : Finset V}

/-- There must be a repeated signature even after discarding any small set.
If not, only discarded signatures could occur more than once. -/
private theorem repeated_signature (hg : ¬Reconstructible G)
    (hn : 4096 ≤ Fintype.card V) (ha : 1024 * (A.card * bits (Fintype.card V)) ≤ Fintype.card V)
    (C : Finset V) (hc : 1024 * C.card ≤ Fintype.card V) :
    ∃ x ∉ C, ∃ y ∉ C, x ≠ y ∧ signature G A x = signature G A y := by
  by_contra h
  have hi {x y : V} (hx : x ∉ C) (hy : y ∉ C)
      (he : signature G A x = signature G A y) : x = y := by
    by_contra hne
    exact h ⟨x, hx, y, hy, hne, he⟩
  let R := Cᶜ.filter fun x => signature G A x ∈ C.image (signature G A)
  have hr : R.card ≤ C.card := by
    refine le_trans (card_le_card_of_injOn (signature G A)
      (t := C.image (signature G A)) (fun _ hx => (mem_filter.mp hx).2) ?_) card_image_le
    exact fun _ hx _ hy => hi (mem_compl.mp (mem_filter.mp hx).1)
      (mem_compl.mp (mem_filter.mp hy).1)
  apply hg
  apply reconstructible_of_distinguishes (A := A) (B := C ∪ R)
  · intro x _ hx y _ heq
    have hnx : x ∉ C := fun hxc => hx (mem_union_left _ hxc)
    refine hi hnx (fun hyc => hx (mem_union_right _ ?_)) heq
    exact mem_filter.mpr ⟨mem_compl.mpr hnx, mem_image.mpr ⟨y, hyc, heq.symm⟩⟩
  · have := card_union_le C R
    omega

private theorem matching_of_repeated (hg : ¬Reconstructible G)
    (hn : 4096 ≤ Fintype.card V) (ha : 1024 * (A.card * bits (Fintype.card V)) ≤ Fintype.card V)
    (hm : 2048 * m ≤ Fintype.card V) :
    ∃ x y : Fin m → V, DisjointPairs x y ∧ ∀ i, signature G A (x i) = signature G A (y i) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨x, y, hp, he⟩ := ih (by omega)
    have hc := endpoints_card x y
    obtain ⟨u, hu, v, hv, hne, huve⟩ := repeated_signature hg hn ha (endpoints x y) (by omega)
    refine ⟨Fin.cons u x, Fin.cons v y, hp.extend hu hv hne, ?_⟩
    intro i
    cases i using Fin.cases
    · exact huve
    · simpa only [Fin.cons_succ] using he _

/-- Every n-vertex counterexample with n ≥ 4096 contains at least ⌊n/2048⌋
vertex-disjoint pairs of vertices whose open neighbourhoods have symmetric
difference smaller than 8192 times the square of the number of bits of n. -/
theorem close_pairs_of_not_reconstructible (hg : ¬Reconstructible G) (hn : 4096 ≤ Fintype.card V) :
    ∃ x y : Fin (Fintype.card V / 2048) → V, DisjointPairs x y ∧
      ∀ i, (differences G (x i) (y i)).card < 8192 * bits (Fintype.card V) ^ 2 := by
  obtain ⟨A, ha, he⟩ := small_sample G
  obtain ⟨x, y, hp, hx⟩ := matching_of_repeated hg hn ha
    (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (Fintype.card V) 2048 :
      2048 * (Fintype.card V / 2048) ≤ Fintype.card V)
  exact ⟨x, y, hp, fun i => he _ _ (hx i)⟩

end TruthMines.Results.GraphReconstruction
