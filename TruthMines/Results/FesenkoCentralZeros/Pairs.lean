module

public import TruthMines.Results.FesenkoCentralZeros.DoubleRoots

/-!
# Removing the repeated-prime pairs at a linear cost
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

variable {A B C : ℤ} {X : ℕ} {r : ℕ → ℤ} {P Q : Finset ℕ}

theorem directions.flip (h : directions A B C X P Q r) : directions A B C X Q P r := by
  refine ⟨h.1.symm, by rw [union_comm]; exact h.2.1, ?_⟩
  intro q hq p hp a b hqb hpb hqr hpr
  exact h.2.2 p hp q hq a b hpb hqb hpr hqr

private theorem lost_left (hx : 2*scale A B C < X) (hd : directions A B C X P Q r)
    (a b : ℕ × ℕ → ℤ)
    (hl : ∀ e ∈ P ×ˢ Q, Lift A B C X r e.1 e.2 (a e) (b e))
    {T : Finset (ℕ × ℕ)} (hs : T ⊆ P ×ˢ Q)
    (hb : ∀ e ∈ T, (e.1 : ℤ)^2 ∣ binary A B C (a e) (b e)) :
    T.card ≤ 81 * P.card := by
  let f (e : ℕ × ℕ) := (e.1, (a e : ZMod 9), (b e : ZMod 9))
  let U := P ×ˢ (univ : Finset (ZMod 9 × ZMod 9))
  have hu : U.card = 81 * P.card := by simp [U, card_product, ZMod.card, mul_comm]
  rw [← hu]
  refine card_le_card_of_injOn f (fun e he ↦ mem_product.mpr
    ⟨(mem_product.mp (hs he)).1, mem_univ _⟩) ?_
  rintro ⟨p,q⟩ he ⟨s,t⟩ hk heq
  obtain ⟨rfl, h9⟩ := Prod.mk.inj heq
  obtain ⟨hp,hq⟩ := mem_product.mp (hs he)
  have ht := (mem_product.mp (hs hk)).2
  have hp' := hd.2.1 _ (mem_union_left Q hp)
  have hq' := hd.2.1 _ (mem_union_right P hq)
  have ht' := hd.2.1 _ (mem_union_right P ht)
  refine Prod.ext rfl (other_prime hx hp' hq' ht' ?_ ?_ (hl _ (hs he)) (hl _ (hs hk))
    (hb _ he) (hb _ hk) h9)
  · exact fun e ↦ disjoint_left.mp hd.1 hp (e.symm ▸ hq)
  · exact fun e ↦ disjoint_left.mp hd.1 hp (e.symm ▸ ht)

theorem keep_pairs (hx : 2*scale A B C < X) (hd : directions A B C X P Q r)
    (a b : ℕ × ℕ → ℤ)
    (hl : ∀ e ∈ P ×ˢ Q, Lift A B C X r e.1 e.2 (a e) (b e)) :
    ∃ T ⊆ P ×ˢ Q, P.card*Q.card ≤ T.card + 81*(P.card+Q.card) ∧
      ∀ e ∈ T, ¬(e.1 : ℤ)^2 ∣ binary A B C (a e) (b e) ∧
        ¬(e.2 : ℤ)^2 ∣ binary A B C (a e) (b e) := by
  let S := P ×ˢ Q
  let U := S.filter fun e ↦ (e.1 : ℤ)^2 ∣ binary A B C (a e) (b e)
  let V := S.filter fun e ↦ (e.2 : ℤ)^2 ∣ binary A B C (a e) (b e)
  have hu : U.card ≤ 81 * P.card :=
    lost_left hx hd a b hl (filter_subset _ _) (fun _ he ↦ (mem_filter.mp he).2)
  have hv : V.card ≤ 81 * Q.card := by
    have hinj : Set.InjOn Prod.swap (↑V : Set (ℕ × ℕ)) := Prod.swap_injective.injOn
    rw [← card_image_of_injOn hinj]
    refine lost_left hx hd.flip (a ∘ Prod.swap) (b ∘ Prod.swap) ?_ ?_ ?_
    · intro e he
      obtain ⟨hq,hp⟩ := mem_product.mp he
      exact (hl e.swap (mem_product.mpr ⟨hp,hq⟩)).swap
    · intro e he
      obtain ⟨x,hx',rfl⟩ := mem_image.mp he
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx').1
      exact mem_product.mpr ⟨hq,hp⟩
    · intro e he
      obtain ⟨x,hx',rfl⟩ := mem_image.mp he
      simpa only [Function.comp_apply, Prod.swap_swap, Prod.fst_swap] using (mem_filter.mp hx').2
  have hsub : U ∪ V ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  refine ⟨S \ (U ∪ V), sdiff_subset, ?_, ?_⟩
  · have h := card_sdiff_add_card_eq_card hsub
    have hle := card_union_le U V
    have he : S.card = P.card * Q.card := card_product P Q
    omega
  · intro e he
    obtain ⟨hs,hn⟩ := mem_sdiff.mp he
    exact ⟨fun h ↦ hn (mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)),
      fun h ↦ hn (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩))⟩

end TruthMines.Results.FesenkoCentralZeros
