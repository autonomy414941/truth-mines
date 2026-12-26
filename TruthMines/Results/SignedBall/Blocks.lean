module

public import TruthMines.Results.SignedBall.Coverage
public import TruthMines.Results.AmpleObstruction.Fibers

/-!
# Splitting observations into components

The same equivalence splits the observed sites, the positive labels
and the top row. A tuple of traces with at most one outside the smaller
class is a trace of the fan.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset AmpleObstruction

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def blocks : Finset (I × X) ≃ (I → Finset X) where
  toFun s i := supp (rowAt (mask s) i)
  invFun v := supp (rows fun i => mask (v i))
  left_inv s := by simp
  right_inv v := by funext i; simp

def splitPair : Pair (I × X) ≃ (I → Pair X) :=
  (Equiv.prodCongr blocks blocks).trans (Equiv.arrowProdEquivProdArrow I
    (fun _ => Finset X) (fun _ => Finset X)).symm

@[simp] theorem split_apply (q : Pair (I × X)) (i : I) :
    splitPair q i = (blocks q.1 i, blocks q.2 i) := rfl

@[simp] theorem mem_blocks (s : Finset (I × X)) (i : I) (j : X) :
    j ∈ blocks s i ↔ (i,j) ∈ s := by
  change j ∈ supp (rowAt (mask s) i) ↔ _
  simp [rowAt]

@[simp] theorem block_mask (x : Finset (I × X)) (i : I) :
    mask (blocks x i) = rowAt (mask x) i := mask_supp _

@[simp] theorem block_inter (s x : Finset (I × X)) (i : I) :
    blocks (s ∩ x) i = blocks s i ∩ blocks x i := by ext; simp

theorem block_subset {s t : Finset (I × X)} : s ⊆ t ↔ ∀ i, blocks s i ⊆ blocks t i := by
  refine ⟨fun h i j hj => (mem_blocks _ _ _).mpr (h ((mem_blocks _ _ _).mp hj)), ?_⟩
  rintro h ⟨i,j⟩ hj
  exact (mem_blocks _ _ _).mp (h i ((mem_blocks _ _ _).mpr hj))

theorem above_sum (s : Finset (I × X)) (f : (I → Finset X) → ℝ) :
    (∑ t with s ⊆ t, f (blocks t)) =
      ∑ v ∈ Fintype.piFinset (fun i => univ.filter (fun t => blocks s i ⊆ t)), f v := by
  refine sum_bij' (fun t _ => blocks t) (fun v _ => blocks.symm v) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simpa [Fintype.mem_piFinset, ← block_subset] using (mem_filter.mp ht).2
  · intro v hv
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hv
    simpa only [mem_filter, mem_univ, true_and, block_subset, Equiv.apply_symm_apply] using hv
  · exact fun _ _ => blocks.symm_apply_apply _
  · exact fun _ _ => blocks.apply_symm_apply _
  exact fun _ _ => rfl

variable {A D : Family X}

theorem mem_traces {q : Pair X} {C : Family X} :
    q.2 ∈ traces (family C) q.1 ↔ ∃ x ∈ C, q.1 ∩ supp x = q.2 := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := mem_image.mp h
    exact ⟨mask z, mem_family.mp hz, by simpa using he⟩
  rintro ⟨x, hx, he⟩
  exact mem_image.mpr ⟨_, mem_family.mpr (by simpa using hx), he⟩

theorem assemble (hsub : D ⊆ A) (q : Pair (I × X)) (i : I)
    (hi : (splitPair q i).2 ∈ traces (family A) (splitPair q i).1)
    (ho : ∀ j, j ≠ i → (splitPair q j).2 ∈ traces (family D) (splitPair q j).1) :
    q.2 ∈ traces (family (fan I A D)) q.1 := by
  have pick (j : I) : ∃ x, x ∈ A ∧ (j ≠ i → x ∈ D) ∧
      blocks q.1 j ∩ supp x = blocks q.2 j := by
    by_cases hj : j = i
    · subst j
      obtain ⟨x,hx,he⟩ := (mem_traces (q := splitPair q i)).mp hi
      exact ⟨x,hx,fun hn => (hn rfl).elim,he⟩
    obtain ⟨x,hx,he⟩ := (mem_traces (q := splitPair q j)).mp (ho j hj)
    exact ⟨x,hsub hx,fun _ => hx,he⟩
  choose x hx using pick
  apply (mem_traces (q := q)).mpr
  refine ⟨rows x, ⟨fun j => (hx j).1, ?_⟩, ?_⟩
  · intro j k hj hk
    have hji : j = i := by_contra fun h => hj ((hx j).2.1 h)
    have hki : k = i := by_contra fun h => hk ((hx k).2.1 h)
    exact hji.trans hki.symm
  apply blocks.injective
  funext j
  rw [block_inter]
  have hj : blocks (supp (rows x)) j = supp (x j) := by
    ext k
    simp [rows]
  rw [hj, (hx j).2.2]

end TruthMines.Results.SignedBall
