module

public import TruthMines.Results.CoveringCodeBounds.UniformPartitions
public import Mathlib.Data.Fintype.EquivFin

/-!
# An orthogonal array inside a family of stalled partitions

Fix an available cell and a second column. Take all rows whose second
symbol occurs in the fixed cell. The triangle property confines these
rows to at most `a` symbols in every column, including the first one
(by way of a third column). Every pair of columns separates the rows.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.CoveringCodeBounds

/-- An index-one orthogonal array of strength two, with `n` columns and
alphabet size `a`. Every ordered pair occurs once in each pair of columns. -/
def HasOA (n a : ℕ) : Prop :=
  ∃ F : Fin n → Fin (a*a) → Fin a, ∀ i j, i ≠ j →
    Function.Bijective (fun w => (F i w, F j w))

variable {n a b : ℕ}

/-- Fix a row and change its symbol in one column. Each other column
demands a different row in the new fibre to match the fixed row. -/
theorem HasOA.columns_le (H : HasOA n a) (ha : 2 ≤ a) : n ≤ a+1 := by
  classical
  by_contra! h
  obtain ⟨F,hF⟩ := H
  let i : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hik : i ≠ k := by simp [i,k]
  let x : Fin a := ⟨0, by omega⟩
  let y : Fin a := ⟨1, by omega⟩
  have hxy : x ≠ y := by simp [x,y]
  obtain ⟨w, hw⟩ := (hF i k hik).surjective (x,x)
  have ex (j : Fin n) : ∃ v, j ≠ i → F i v = y ∧ F j v = F j w := by
    by_cases hj : j = i
    · exact ⟨w, fun ne => (ne hj).elim⟩
    obtain ⟨v,hv⟩ := (hF i j (Ne.symm hj)).surjective (y,F j w)
    exact ⟨v, fun _ => Prod.mk.inj hv⟩
  choose v hv using ex
  have bound : #(univ.erase i) ≤ #(univ : Finset (Fin a)) := by
    apply card_le_card_of_injOn (fun j => F k (v j)) (fun _ _ => mem_univ _)
    intro j hj l hl he
    have hu := hv j (mem_erase.mp hj).1
    have ht := hv l (mem_erase.mp hl).1
    have eq : v j = v l := (hF i k hik).injective (Prod.ext (hu.1.trans ht.1.symm) he)
    by_contra ne
    have ev : v j = w := (hF j l ne).injective (Prod.ext hu.2 (eq.symm ▸ ht.2))
    exact hxy ((Prod.mk.inj hw).1.symm.trans (ev ▸ hu.1))
  rw [card_erase_of_mem (mem_univ i), card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin] at bound
  omega

namespace Partitions.Stalled

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]
  {f : Fin n → Ω → α} {S : Fin n → Finset α}

private theorem available (H : Stalled f univ S a b) {i : Fin n} {v : Ω}
    (hv : f i v ∈ S i) (j : Fin n) : f j v ∈ S j := by
  by_cases he : i = j
  · exact he ▸ hv
  exact (H.no_loss (mem_univ i) (mem_univ j) he hv).1 (mem_hits.mpr ⟨v,rfl,rfl⟩)

private theorem hits_card (H : Stalled f univ S a b) {i j : Fin n} (ne : i ≠ j)
    {x : α} (hx : x ∈ S i) : #(hits f i x j) = a :=
  (card_image_iff.mpr (H.no_loss (mem_univ _) (mem_univ _) ne hx).2).trans
    (H.size _ (mem_univ _) _ hx)

theorem hasOA (H : Stalled f univ S a b) (hb : 0 < b) (hn : 3 ≤ n) : HasOA n a := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let l : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hil : i ≠ l := by simp [i,l]
  have hjl : j ≠ l := by simp [j,l]
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.mul_pos H.pos hb).trans_le (H.count i (mem_univ _)))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #(cell f i x) by
    rw [H.size _ (mem_univ _) _ hx]; exact H.pos)
  have hw' : f i w = x := mem_cell.mp hw
  have hwj := H.available (show f i w ∈ S i by rwa [hw']) j
  let A := hits f i x j
  have sub : A ⊆ S j := (H.no_loss (mem_univ _) (mem_univ _) hij hx).1
  let R := univ.filter fun v => f j v ∈ A
  have card : #R = a*a := by
    unfold R
    rw [← sum_card_fiberwise_eq_card_filter univ A (f j)]
    calc
      _ = ∑ _ ∈ A, a := sum_congr rfl fun y hy => H.size j (mem_univ _) y (sub hy)
      _ = a*a := by rw [sum_const, smul_eq_mul, show #A = a from H.hits_card hij hx]
  have avail {v} (hv : v ∈ R) (k) := H.available (sub (mem_filter.mp hv).2) k
  have other {v} (hv : v ∈ R) {k} (hik : i ≠ k) (hjk : j ≠ k) :
      f k v ∈ hits f i x k :=
    H.triangle (mem_univ _) (mem_univ _) (mem_univ _) hik hij hjk.symm hx (avail hv _)
      (mem_filter.mp hv).2 (mem_hits.mpr ⟨v,rfl,rfl⟩)
  have bound (k) : #(R.image (f k)) ≤ a := by
    by_cases he : k = j
    · subst k
      exact (card_le_card (show R.image (f j) ⊆ A by
        intro y hy
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hv).2)).trans (H.hits_card hij hx).le
    by_cases hi : k = i
    · subst k
      refine (card_le_card ?_).trans (H.hits_card hij.symm hwj).le
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      obtain ⟨u,hu,hu'⟩ := mem_hits.mp (other hv hil hjl)
      have hl := H.triangle (mem_univ _) (mem_univ _) (mem_univ _) hjl hij.symm hil.symm
        hwj (avail hv l) (mem_hits.mpr ⟨w,rfl,hw'⟩) (mem_hits.mpr ⟨u,hu',hu⟩)
      exact H.triangle (mem_univ _) (mem_univ _) (mem_univ _) hij.symm hjl hil
        hwj (avail hv i) hl (mem_hits.mpr ⟨v,rfl,rfl⟩)
    · refine (card_le_card ?_).trans (H.hits_card (Ne.symm hi) hx).le
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact other hv (Ne.symm hi) (Ne.symm he)
  let rows : Fin (a*a) ≃ R := Fintype.equivOfCardEq (by simp [card])
  let enc (k : Fin n) : ↥(R.image (f k)) ↪ Fin a :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using bound k))
  let F (k) (t : Fin (a*a)) := enc k ⟨f k (rows t), mem_image_of_mem _ (rows t).property⟩
  have decode (k u v) (e : F k u = F k v) : f k (rows u) = f k (rows v) :=
    congrArg Subtype.val ((enc k).injective e)
  refine ⟨F, fun k m ne => (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩⟩
  intro u v e
  apply rows.injective
  apply Subtype.ext
  exact (H.no_loss (mem_univ k) (mem_univ m) ne (avail (rows v).property k)).2
    (mem_cell.mpr (decode k u v (Prod.mk.inj e).1)) (mem_cell.mpr rfl)
    (decode m u v (Prod.mk.inj e).2)

end Partitions.Stalled
end TruthMines.Results.CoveringCodeBounds
