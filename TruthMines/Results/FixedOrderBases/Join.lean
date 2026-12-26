module

public import TruthMines.Results.FixedOrderBases.Carry

/-! # Stacking cyclic layers without a coprimality assumption -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases.Layer

variable {T I : Type} {h : ℕ} (B D : Layer T h)

abbrev join : Layer T h where
  q := B.q * D.q
  U := B.U × D.U
  fin := inferInstance
  pos := Nat.mul_pos B.pos D.pos
  nonempty := inferInstance
  size := by rw [Fintype.card_prod, mul_pow]; exact Nat.mul_le_mul B.size D.size
  A := fun i x => stack (B.A i x.1) (D.A i x.2)

lemma join_sums (f : Fin h ↪ T) :
    (outputs (total B.A f)).card * (outputs (total D.A f)).card ≤
      (outputs (total (B.join D).A f)).card := by
  let S := outputs (total B.A f)
  let V := outputs (total D.A f)
  let W := outputs (total (B.join D).A f)
  choose u hu using fun x : S => mem_outputs.mp x.2
  choose v hv using fun y : V => mem_outputs.mp y.2
  let g (z : S × V) : W := output (total (B.join D).A f) (fun i => (u z.1 i, v z.2 i))
  have hl (x : S) (y : V) : down B.q D.q (g (x, y)).val = x.val := by
    change down B.q D.q (∑ i, stack (B.A (f i) (u x i)) (D.A (f i) (v y i))) = _
    rw [map_sum]
    simp_rw [down_stack]
    exact hu x
  have hh (x : S) (y : V) : (g (x, y)).val =
      (∑ i, ((B.A (f i) (u x i)).val : ZMod (B.q * D.q))) + up B.q D.q y.val := by
    change ∑ i, stack (B.A (f i) (u x i)) (D.A (f i) (v y i)) = _
    conv_rhs => rw [← hv y, total, map_sum]
    simp only [stack, sum_add_distrib]
  have hi : Function.Injective g := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ he
    have H := congrArg Subtype.val he
    have hx : x = x' := Subtype.ext ((hl x y).symm.trans
      ((congrArg (down B.q D.q) H).trans (hl x' y')))
    subst x'
    rw [hh, hh] at H
    exact Prod.ext rfl (Subtype.ext (up_inj (add_left_cancel H)))
  simpa only [S, V, W, Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective g hi

variable {B D} {ε δ : ℝ} {P : I → Finset T} {b : Finset I}

lemma join_rich (hB : B.Rich δ) (hD : D.Rich δ) (hd : δ ≤ 1) (he : 2 * δ ≤ ε) :
    (B.join D).Rich ε := by
  intro f
  have h : 0 ≤ 1 - δ := sub_nonneg.mpr hd
  change (1 - ε) * ((B.q * D.q : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  calc
    _ ≤ (1 - δ) ^ 2 * (B.q * D.q : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) (by positivity)
    _ = (1 - δ) * B.q * ((1 - δ) * D.q) := by ring
    _ ≤ ((outputs (total B.A f)).card : ℝ) * (outputs (total D.A f)).card :=
      mul_le_mul (hB f) (hD f) (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast B.join_sums D f

lemma join_low (D : Layer T h) (hs : Sparse B.A P b δ) (he : δ ≤ ε) :
    Sparse (B.join D).A P b ε := by
  intro v
  let f := down B.q D.q
  have hf : Function.Surjective f := fun y => ⟨stack y 0, down_stack _ _⟩
  have hh := hs (f ∘ v)
  rw [Rare, hits_filter] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_right he (by positivity))
  apply (rare_translate f.toAddMonoidHom hf 0 _ ht).of_imp
  rintro x ⟨y, hy⟩
  refine mem_filter.mpr ⟨mem_univ _, f y, fun i => ?_⟩
  obtain ⟨u, hu⟩ := hy i
  refine ⟨fun l => (u l).1, ?_⟩
  rw [hu]
  simp [f, join, map_sum, down_stack, apply_ite (down B.q D.q)]

abbrev Carries (P : I → Finset T) := (i : I) → Fin ((P i).card + 1)

lemma join_high [Fintype I] (B : Layer T h) (hs : Sparse D.A P b δ)
    (he : Fintype.card (Carries P) * δ ≤ ε) : Sparse (B.join D).A P b ε := by
  intro v
  apply rare_slice (up B.q D.q)
  intro z
  choose l w hw using fun i => stack_exists (a := B.q) (b := D.q)
    (v i + if i ∈ b then z else 0)
  let Q (c : Carries P) := Concurrent D.A P b (fun i => w i + ((c i).val : ℕ))
  have hu := Rare.union (P := Q) (ε := δ) (fun c => hs _)
  have ht : Rare ε (fun x => ∃ c, Q c x) :=
    le_trans hu (mul_le_mul_of_nonneg_right he (by positivity))
  apply ht.of_imp
  rintro x ⟨y, hy⟩
  obtain ⟨l', y', rfl⟩ := stack_exists (a := B.q) (b := D.q) y
  choose u hu using hy
  have hc (i) := carry_stack (P i) (l i) (w i) (if i ∈ b then x else 0)
    (fun j => B.A j (u i j).1) (fun j => D.A j (u i j).2) (l' := l') (y := y') (by
      rw [hw, hu i]
      by_cases hi : i ∈ b <;> simp [hi, join, add_assoc])
  choose c hc' using hc
  exact ⟨c, y', fun i => ⟨fun j => (u i j).2, hc' i⟩⟩

end TruthMines.Results.FixedOrderBases.Layer
