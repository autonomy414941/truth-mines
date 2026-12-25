module

public import TruthMines.Results.ShortLaw.Packing

/-!
# Uncovered vertices with positive density in every surrounding interval
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {n a i j : ℕ} {E : Finset ℕ} {I J : Span}

def Thick (n a : ℕ) (E : Finset ℕ) (x : ℕ) :=
  ∀ I : Span, I.hi ≤ n → x ∈ I.pts → I.pts.card ≤ a*(I.pts ∩ E).card

theorem small_cover (B : Finset Span) :
    ∃ S ⊆ B, bulk S = bulk B ∧ ∀ x, (S.filter fun I => x ∈ I.pts).card ≤ 2 := by
  classical
  let V := B.powerset.filter fun S => bulk S = bulk B
  have he : B ∈ V := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩
  obtain ⟨S,hs,hm⟩ := exists_min_image V Finset.card ⟨_,he⟩
  obtain ⟨hs,heq⟩ := mem_filter.mp hs
  rw [mem_powerset] at hs
  refine ⟨S,hs,heq,fun x => ?_⟩
  let T := S.filter fun I => x ∈ I.pts
  by_cases ht : T.Nonempty
  · obtain ⟨I,hi,hl⟩ := exists_min_image T Span.lo ht
    obtain ⟨J,hj,hr⟩ := exists_max_image T Span.hi ht
    suffices T ⊆ {I,J} from (card_le_card this).trans ((card_insert_le _ _).trans (by simp))
    intro L hL
    by_contra hn
    obtain ⟨h1,h2⟩ := not_or.mp (show ¬(L=I ∨ L=J) by simpa using hn)
    obtain ⟨hi',hx⟩ := mem_filter.mp hi
    obtain ⟨hj',hy⟩ := mem_filter.mp hj
    have hh := hl L hL
    have hg := hr L hL
    have hsub : bulk (S.erase L) = bulk S := by
      ext t
      simp only [bulk,mem_biUnion,mem_erase]
      constructor
      · rintro ⟨X,hX,ht⟩; exact ⟨X,hX.2,ht⟩
      rintro ⟨X,hX,ht⟩
      by_cases h : X = L
      · subst X
        simp only [Span.mem] at hx hy ht
        by_cases hc : t ≤ x
        · exact ⟨I,⟨Ne.symm h1,hi'⟩,Span.mem.mpr (by omega)⟩
        exact ⟨J,⟨Ne.symm h2,hj'⟩,Span.mem.mpr (by omega)⟩
      exact ⟨X,⟨h,hX⟩,ht⟩
    exact (not_lt_of_ge (hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),
      hsub.trans heq⟩))) (card_erase_lt_of_mem (mem_filter.mp hL).1)
  change T.card ≤ 2; rw [not_nonempty_iff_eq_empty.mp ht]; simp

theorem cover_sparse (n a : ℕ) (E : Finset ℕ) :
    ∃ V : Finset ℕ, a*V.card ≤ 2*(n+1) ∧ ∀ x ∈ E, x ∉ V → Thick n a E x := by
  let B := (Span.box n).filter fun I => a*(I.pts ∩ E).card < I.pts.card
  obtain ⟨S,hs,he,hc⟩ := small_cover B
  refine ⟨bulk S ∩ E,?_,?_⟩
  · have hh (I : Span) (hi : I ∈ S) : I.pts ⊆ range (n+1) := by
      have := (Span.mem_box.mp (mem_filter.mp (hs hi)).1).2
      intro i h
      exact mem_range.mpr (Nat.lt_succ_of_le ((Span.mem.mp h).2.trans this))
    rw [bulk,biUnion_inter]
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    refine le_trans (sum_le_sum (show ∀ I ∈ S, a*(I.pts ∩ E).card ≤ I.pts.card from
      fun I hI => (mem_filter.mp (hs hI)).2.le)) ?_
    have heq : ∑ I ∈ S, I.pts.card = ∑ x ∈ range (n+1), (S.filter fun I => x ∈ I.pts).card := by
      conv_rhs => simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro I hi
      rw [← card_filter]
      exact congrArg Finset.card (by ext x; rw [mem_filter]; exact ⟨fun h => ⟨hh I hi h,h⟩,And.right⟩)
    rw [heq]
    exact (sum_le_sum (fun x (_ : x ∈ range (n+1)) => hc x)).trans_eq (by simp [mul_comm])
  intro x hx hx' I hi hy
  by_contra! h
  have hm := Span.mem.mp hy
  apply hx'
  rw [he]
  exact mem_inter.mpr ⟨mem_biUnion.mpr
    ⟨I, mem_filter.mpr ⟨Span.mem_box.mpr (by omega),h⟩,hy⟩,hx⟩

def Close (r x y : ℕ) := x ≤ y+r ∧ y ≤ x+r
def ball (r x : ℕ) := Icc (x-r) (x+r)

@[simp] theorem mem_ball {r x y : ℕ} : y ∈ ball r x ↔ Close r x y := by
  rw [ball,mem_Icc,Close]; omega

theorem ball_card (r x : ℕ) : (ball r x).card ≤ 2*r+1 := by
  rw [ball,Nat.card_Icc]; omega

theorem Span.close (hi : i ∈ I.pts) (hj : j ∈ I.pts) : Close I.pts.card i j :=
  ⟨(Span.spread hi hj).trans (Nat.add_le_add_left I.len_le _),
   (Span.spread hj hi).trans (Nat.add_le_add_left I.len_le _)⟩

theorem Span.off_end (h : i ∈ I.pts) (h' : i ∉ J.pts) (hi : j ∈ I.pts) (hj : j ∈ J.pts) :
    ∃ x ∈ J.endset, x ∈ I.pts := by
  simp only [Span.mem] at *
  by_cases hh : i < J.lo
  · exact ⟨J.lo,by simp [Span.endset],by omega⟩
  exact ⟨J.hi,by simp [Span.endset],by omega⟩

end TruthMines.Results.ShortLaw
