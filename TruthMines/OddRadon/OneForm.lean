module

public import TruthMines.OddRadon.Products

/-!
# Primitives for invariant logarithmic one-forms

The coroot ij stands for the tangent vector eᵢ−eⱼ in the torus with
product one. A coefficient on coroots is additive along consecutive
edges. Coordinate permutations act on both the coroot and the tensor.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Node

open Finset

variable {I P : Type*} [DecidableEq I] [AddCommGroup P]

def Symmetric (v : Finset I → P) : Prop :=
  ∀ (σ : Equiv.Perm I) s, v (s.map σ.toEmbedding) = v s

def diff (v : Finset I → P) (s : Finset I) (i j : I) :=
  lower v i s - lower v j s

structure OneForm (I P : Type*) [AddCommGroup P] where
  val : Finset I → I → I → P
  chain : ∀ s i j k, val s i j + val s j k = val s i k
  perm : ∀ (σ : Equiv.Perm I) s i j, val (s.map σ.toEmbedding) (σ i) (σ j) = val s i j

theorem stabilized {s : Finset I} {a b : I} (h : a ∈ s ↔ b ∈ s) :
    s.map (Equiv.swap a b).toEmbedding = s := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simp only [Equiv.toEmbedding_apply, Equiv.swap_apply_def]
    split_ifs <;> grind
  · intro hi
    refine mem_map.mpr ⟨Equiv.swap a b i,?_,Equiv.swap_apply_self a b i⟩
    simp only [Equiv.swap_apply_def]
    split_ifs <;> grind

namespace OneForm

variable (f : OneForm I P)

omit [DecidableEq I] in
theorem self (s : Finset I) (i : I) : f.val s i i = 0 :=
  add_left_cancel (show f.val s i i + f.val s i i = f.val s i i + 0 by
    rw [f.chain, add_zero])

omit [DecidableEq I] in
theorem skew (s : Finset I) (i j : I) : f.val s i j = -f.val s j i :=
  eq_neg_of_add_eq_zero_left ((f.chain s i j i).trans (f.self s i))

theorem equiv_swap {s : Finset I} {a b : I} (h : a ∈ s ↔ b ∈ s) (i j : I) :
    f.val s (Equiv.swap a b i) (Equiv.swap a b j) = f.val s i j := by
  simpa only [stabilized h] using f.perm (Equiv.swap a b) s i j

theorem same [IsAddTorsionFree P] {s : Finset I} {i j : I}
    (h : i ∈ s ↔ j ∈ s) : f.val s i j = 0 := by
  have e : f.val s j i = f.val s i j := by simpa using f.equiv_swap h i j
  exact neg_eq_self.mp ((f.skew s j i).symm.trans e)

end OneForm

end Node

end

end TruthMines.OddRadon
