module

public import TruthMines.Results.CoveringCodeBounds.RoundedBound
public import Mathlib.Data.Fintype.Sum

/-!
# Attainment of the rounded partition bound for covering codes

Split the alphabet into `b` groups of size `a` and `p` groups of size
`a+1`. Two of the `n = b+p+1` symbols of any word share a group.
An orthogonal array in that group covers those two coordinates.
Together with the rigidity argument, this gives an equivalence.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.CoveringCodeBounds

variable {q n a b p : ℕ}

private abbrev Alphabet (a b p : ℕ) :=
  (Fin b × Fin a) ⊕ (Fin p × Fin (a+1))

private abbrev Rows (b p m l : ℕ) :=
  (Fin b × Fin m) ⊕ (Fin p × Fin l)

/-- A covering array in which every ordered pair occurs at least once
in every pair of distinct columns. -/
def HasPairArray (n a m : ℕ) : Prop :=
  ∃ F : Fin n → Fin m → Fin a, ∀ i j, i ≠ j →
    ∀ x y, ∃ w, F i w = x ∧ F j w = y

theorem HasOA.toPairArray (H : HasOA n a) : HasPairArray n a (a*a) := by
  obtain ⟨F,hF⟩ := H
  refine ⟨F, fun i j ne x y => ?_⟩
  obtain ⟨w,hw⟩ := (hF i j ne).surjective (x,y)
  exact ⟨w,Prod.mk.inj hw⟩

theorem covering_bound_of_pair_arrays {m l : ℕ} (hn : n = b+p+1) (hq : q = a*b+(a+1)*p)
    (hs : HasPairArray n a m) (hl : 0 < p → HasPairArray n (a+1) l) :
    HasCoveringBound q n (n-2) (m*b+l*p) := by
  classical
  obtain ⟨F,hF⟩ := hs
  choose G hG using (fun t : Fin p => hl (Nat.zero_lt_of_lt t.isLt))
  let e : Alphabet a b p ≃ Fin q := Fintype.equivOfCardEq (by
    simp only [Alphabet, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hq]
    ring)
  let row : Rows b p m l → Word q n :=
    Sum.elim (fun tw i => e (.inl (tw.1,F i tw.2)))
      (fun tw i => e (.inr (tw.1,G tw.1 i tw.2)))
  refine ⟨univ.image row, card_image_le.trans ?_, ?_⟩
  · rw [card_univ]
    simp only [Rows, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_of_eq (by ring)
  · intro x
    let tag : Alphabet a b p → Fin b ⊕ Fin p := Sum.elim (Sum.inl ∘ Prod.fst) (Sum.inr ∘ Prod.fst)
    have hc : #(univ : Finset (Fin b ⊕ Fin p)) < #(univ : Finset (Fin n)) := by simp [hn]
    obtain ⟨i,_,j,_,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
      (f := fun i => tag (e.symm (x i))) (fun _ _ => mem_univ _)
    have hn' : 2 ≤ n := by omega
    suffices ∃ t, e.symm (x i) = e.symm (row t i) ∧ e.symm (x j) = e.symm (row t j) by
      obtain ⟨t,hi,hj⟩ := this
      exact ⟨row t,mem_image_of_mem _ (mem_univ _), (dist_le_sub_two_iff hn' _ _).mpr
        ⟨i,j,ne,e.symm.injective hi,e.symm.injective hj⟩⟩
    change tag (e.symm (x i)) = tag (e.symm (x j)) at he
    cases hi : e.symm (x i) with
    | inl u =>
      cases hj : e.symm (x j) with
      | inl v =>
        have ht : u.1 = v.1 := by simpa [hi,hj,tag] using he
        obtain ⟨w,hu,hv⟩ := hF i j ne u.2 v.2
        exact ⟨.inl (u.1,w),by simp [row,hu],by simp [row,hv,ht]⟩
      | inr v => simp [hi,hj,tag] at he
    | inr u =>
      cases hj : e.symm (x j) with
      | inl v => simp [hi,hj,tag] at he
      | inr v =>
        have ht : u.1 = v.1 := by simpa [hi,hj,tag] using he
        obtain ⟨w,hu,hv⟩ := hG u.1 i j ne u.2 v.2
        refine ⟨.inr (u.1,w),by simp [row,hu],?_⟩
        simp only [row,Sum.elim_inr,Equiv.symm_apply_apply,hv]
        rw [ht]

theorem rounded_bound_of_arrays (hn : n = b+p+1) (hq : q = a*b+(a+1)*p)
    (hs : HasOA n a) (hl : 0 < p → HasOA n (a+1)) :
    HasCoveringBound q n (n-2) (a*a*b+(a+1)*(a+1)*p) :=
  covering_bound_of_pair_arrays hn hq hs.toPairArray (fun hp => (hl hp).toPairArray)

/-- Equality in the rounded covering bound is equivalent to existence of
index-one strength-two arrays at both orders occurring in the split. -/
theorem rounded_bound_iff_arrays (ha : 0 < a) (hb : 0 < b) (hn : n = b+p+1)
    (hn' : 3 ≤ n) (hq : q = a*b+(a+1)*p) :
    HasCoveringBound q n (n-2) (a*a*b+(a+1)*(a+1)*p) ↔
      HasOA n a ∧ (0 < p → HasOA n (a+1)) :=
  ⟨arrays_of_rounded_bound ha hb hn hn' hq,
    fun h => rounded_bound_of_arrays hn hq h.1 h.2⟩

/-- The order-`a` array cannot exist when there are too many columns. -/
theorem strict_rounded_lower (ha : 2 ≤ a) (hb : 0 < b) (hn : n = b+p+1)
    (hcols : a+1 < n) (hq : q = a*b+(a+1)*p) :
    ¬ HasCoveringBound q n (n-2) (a*a*b+(a+1)*(a+1)*p) :=
  fun H => hcols.not_ge ((arrays_of_rounded_bound (by omega) hb hn (by omega) hq H).1.columns_le ha)

end TruthMines.Results.CoveringCodeBounds
