module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Changing a block with one bit flip

A block with H = 2^k positions has an H-valued label that can be set
arbitrarily with one flip. Use p+1 such blocks for the p+1 directions
in a plane. Each label selects both a scalar and a residue. The scalar
controls the displacement along the given direction. The residue
contributes to a separate sum that can be prescribed at the same time.
-/

@[expose] public section

namespace TruthMines.Results.HypercubePartitions

open Finset

abbrev Bits (I : Type) := I → ZMod 2

variable {I J W G A : Type}

def toggle [DecidableEq I] (x : Bits I) (i : I) : Bits I :=
  fun k => if k = i then x k + 1 else x k

/-- Even a request for the current label must be realized by a flip. -/
def Flexible (I A : Type) [DecidableEq I] : Prop :=
  ∃ f : Bits I → A, ∀ x a, ∃ i, f (toggle x i) = a

theorem Flexible.reduce [DecidableEq I] [Fintype G] [Fintype A] [Nonempty A]
    (h : Flexible I G) (size : Fintype.card A ≤ Fintype.card G) : Flexible I A := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨f, hf⟩ := h
  refine ⟨Function.invFun e ∘ f, fun x a => ?_⟩
  obtain ⟨i, hi⟩ := hf x (e a)
  exact ⟨i, by rw [Function.comp_apply, hi, Function.leftInverse_invFun e.injective a]⟩

private theorem sum_change [Fintype I] [AddCommMonoid G] (i : I)
    (f g : I → G) (a : G) (hi : f i = g i + a) (rest : ∀ k, k ≠ i → f k = g k) :
    ∑ k, f k = ∑ k, g k + a := by
  classical
  rw [← sum_erase_add univ f (mem_univ i), ← sum_erase_add univ g (mem_univ i), hi,
    add_assoc]
  exact congrArg (· + (g i + a)) (sum_congr rfl fun k hk => rest k (mem_erase.mp hk).1)

def binarySum [Fintype I] (v : I → Bits J) (x : Bits I) : Bits J :=
  ∑ i, x i • v i

theorem binarySum_toggle [Fintype I] [DecidableEq I] (v : I → Bits J)
    (x : Bits I) (i : I) : binarySum v (toggle x i) = binarySum v x + v i := by
  refine sum_change i _ _ _ ?_ (fun k hk => by simp [toggle, hk])
  simp [toggle, add_smul]

private theorem microblock (k : ℕ) : Flexible (Bits (Fin k)) (Bits (Fin k)) := by
  refine ⟨binarySum id, fun x a => ⟨a - binarySum id x, ?_⟩⟩
  rw [binarySum_toggle, id, add_sub_cancel]

variable [Fintype J] [AddCommMonoid G]

/-- Only coordinates in the specified disjoint blocks are used. -/
def blockSum (e : J × I ↪ W) (f : J → Bits I → G) (x : Bits W) : G :=
  ∑ j, f j (fun i => x (e (j,i)))

theorem blockSum_change [DecidableEq I] [DecidableEq W]
    (e : J × I ↪ W) (f : J → Bits I → G) (x : Bits W) (j : J) (i : I) (a : G)
    (hi : let y := fun k => x (e (j,k))
          f j (toggle y i) = f j y + a) :
    blockSum e f (toggle x (e (j,i))) = blockSum e f x + a := by
  refine sum_change j _ _ _ ?_ ?_
  · dsimp only at hi
    simp only [toggle, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
    exact hi
  · intro l hl
    simp [toggle, hl]

private def ray {F : Type} [Field F] : Option F → F → F × F
  | none, t => (0, t)
  | some s, t => (t, t*s)

private theorem plane {F : Type} [Field F] (u : F × F) :
    ∃ j : Option F, ∃ t, ray j t = u := by
  obtain ⟨a,b⟩ := u
  by_cases ha : a = 0
  · exact ⟨none, b, by simp [ray, ha]⟩
  · exact ⟨some (b/a), a, by simp [ray, mul_div_cancel₀ _ ha]⟩

/-- A projective-line construction with a free auxiliary coordinate. -/
private theorem plane_blocks {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup A] [DecidableEq I] (h : Flexible I (F × A)) :
    Flexible (Option F × I) ((F × F) × A) := by
  obtain ⟨g, hg⟩ := h
  let f (j : Option F) (x : Bits I) := (ray j (g x).1, (g x).2)
  let c := blockSum (Function.Embedding.refl _) f
  refine ⟨c, fun x z => ?_⟩
  obtain ⟨j, t, ht⟩ := plane (z - c x).1
  let y : Bits I := fun i => x (j,i)
  obtain ⟨i, hi⟩ := hg y (g y + (t, (z - c x).2))
  refine ⟨(j,i), ?_⟩
  suffices c (toggle x (j,i)) = c x + (z - c x) by simpa using this
  apply blockSum_change (Function.Embedding.refl _) f x j i
  change f j (toggle y i) = f j y + (z - c x)
  apply Prod.ext
  · change ray j (g (toggle y i)).1 = ray j (g y).1 + (z - c x).1
    rw [hi, ← ht]
    cases j <;> simp [ray, add_mul]
  · change (g (toggle y i)).2 = (g y).2 + (z - c x).2
    rw [hi]
    rfl

theorem flexible_block {p k l : ℕ} (hp : p.Prime) (hl : 0 < l) (h : p*l ≤ 2^k)
    [Fintype A] [Nonempty A] (size : Fintype.card A ≤ p^2*l) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
      Fintype.card I = (p+1)*2^k ∧ Flexible I A := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero l := ⟨hl.ne'⟩
  have pair : Flexible (Bits (Fin k)) (ZMod p × ZMod l) :=
    (microblock k).reduce (by simpa [Bits, ZMod.card])
  refine ⟨Option (ZMod p) × Bits (Fin k), inferInstance, inferInstance, ?_, ?_⟩
  · simp [Bits, ZMod.card]
  · exact (plane_blocks pair).reduce (by simpa [ZMod.card, sq] using size)

end TruthMines.Results.HypercubePartitions
