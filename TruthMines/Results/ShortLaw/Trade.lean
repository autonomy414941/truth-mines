module

public import TruthMines.Results.ShortLaw.Supply

/-!
# Charging a reusable path against the previously uncovered vertices
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {n K c b a : ℕ} {w : Tape} {A B : Finset Span} {I J : Span} {R : Finset ℕ}

structure Best (w : Tape) (n K : ℕ) (R : Finset ℕ) (A : Finset Span) (c : ℕ)
    : Prop extends Packing w n R A c where
  bound : (rest n R A).card + K*c ≤ n+1
  optimal : ∀ B b, Packing w n R B b → (rest n R A).card + K*c ≤ (rest n R B).card + K*b

theorem best_exists (w : Tape) (n K : ℕ) (R : Finset ℕ) :
    ∃ A c, Best w n K R A c := by
  classical
  let p (x : ℕ) := ∃ A c, Packing w n R A c ∧ (rest n R A).card+K*c = x
  have he : Packing w n R ∅ 0 :=
    ⟨by simp,by simp [Apart],by simp,⟨fun _ _ => 0,by simp,by simp⟩⟩
  have hr : ∃ t, p t := ⟨_,∅,0,he,rfl⟩
  obtain ⟨A,c,h,hx⟩ := Nat.find_spec hr
  have hp (B b) (hB : Packing w n R B b) :
      (rest n R A).card+K*c ≤ (rest n R B).card+K*b :=
    hx.trans_le (Nat.find_min' hr ⟨B,b,hB,rfl⟩)
  refine ⟨A,c,h,(hp ∅ 0 he).trans ?_,hp⟩
  rw [mul_zero,add_zero]
  exact card_le_card sdiff_subset |>.trans_eq (card_range _)

def Gain (A : Finset Span) (E : Finset ℕ) (a : ℕ) (J : Span) :=
  J.pts.card ≤ a * (J.pts ∩ E).card ∧
  ∀ I ∈ A, ∀ i ∈ I.pts, i ∈ J.pts → 4*a*I.pts.card ≤ J.pts.card

def loss (a : ℕ) (J : Span) := J.grow (J.pts.card / (4*a)) \ J.pts

theorem lose_le (hj : J.lo ≤ J.hi) :
    4*a*(loss a J).card ≤ 2*J.pts.card := by
  let r := J.pts.card / (4*a)
  have he : J.pts ⊆ J.grow r := fun _ h => Span.mem_grow.mpr ⟨(Span.mem.mp h).1.trans (Nat.le_add_right ..),(Span.mem.mp h).2.trans (Nat.le_add_right ..)⟩
  have hh : (loss a J).card ≤ 2*r := by
    rw [loss,card_sdiff_of_subset he]
    have := J.grow_card hj r
    change (J.grow r).card - J.pts.card ≤ 2*r
    omega
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

def keep (A B : Finset Span) := A.filter fun I => Disjoint I.pts (bulk B)

theorem Packing.replace (h : Packing w n R A c) (g : Packing w n R B b) :
    Packing w n R (keep A B ∪ B) (c+b) := by
  refine ⟨?_,?_,?_,(h.supply.mono (filter_subset _ A)).join g.supply⟩
  · intro I hi
    rcases mem_union.mp hi with hi|hi
    · exact h.out I (mem_filter.mp hi).1
    exact g.out I hi
  · intro I hi J hj i hx hy
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact h.apart (mem_filter.mp hi).1 (mem_filter.mp hj).1 hx hy
    · exact (disjoint_left.mp (mem_filter.mp hi).2 hx (mem_biUnion.mpr ⟨_,hj,hy⟩)).elim
    · exact (disjoint_left.mp (mem_filter.mp hj).2 hy (mem_biUnion.mpr ⟨_,hi,hx⟩)).elim
    · exact g.apart hi hj hx hy
  intro I hi
  rcases mem_union.mp hi with hi|hi
  · exact h.clear I (mem_filter.mp hi).1
  exact g.clear I hi

theorem replace_subset (ha : 0 < a)
    (hg : ∀ J ∈ B, Gain A (rest n R A) a J) :
    rest n R (keep A B ∪ B) ⊆ (rest n R A \ bulk B) ∪ B.biUnion (loss a) := by
  intro i hi
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
  simp only [mem_union,not_or,bulk,union_biUnion] at hout
  by_cases hm : i ∈ bulk A
  · obtain ⟨I,hI,hx⟩ := mem_biUnion.mp hm
    have hh : ¬ Disjoint I.pts (bulk B) := fun h =>
      hout.2.1 (mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨hI,h⟩,hx⟩)
    obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp hh
    obtain ⟨J,hJ,hj'⟩ := mem_biUnion.mp hj'
    have hq := (hg _ hJ).2 I hI j hj hj'
    have hd := (Nat.le_div_iff_mul_le (show 0 < 4*a by omega)).mpr
      (show I.pts.card*(4*a) ≤ J.pts.card by rw [mul_comm]; exact hq)
    have h1 := Span.spread hx hj
    have h2 := Span.spread hj hx
    have h3 := Span.len_le (I := I)
    rw [Span.mem] at hj'
    exact mem_union_right _ (mem_biUnion.mpr ⟨J,hJ,mem_sdiff.mpr
      ⟨Span.mem_grow.mpr (by omega),fun h => hout.2.2 (mem_biUnion.mpr ⟨_,hJ,h⟩)⟩⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hin,
    fun h => (mem_union.mp h).elim hout.1 hm⟩,hout.2.2⟩)

theorem Apart.sum_inter (h : Apart B) (E : Finset ℕ) :
    ∑ I ∈ B, (I.pts ∩ E).card = (bulk B ∩ E).card := by
  rw [bulk,biUnion_inter]
  symm
  apply card_biUnion
  exact fun _ hi _ hj hn => disjoint_left.mpr fun _ hx hy =>
    hn (h hi hj (mem_inter.mp hx).1 (mem_inter.mp hy).1)

theorem Best.budget (h : Best w n K R A c) (hb : Packing w n R B b)
    (ha : 0 < a) (hg : ∀ J ∈ B, Gain A (rest n R A) a J) :
    ∑ J ∈ B, J.pts.card ≤ 2*a*K*b := by
  let E := rest n R A
  have hh : ∑ J ∈ B, J.pts.card ≤ a*(bulk B ∩ E).card := by
    rw [← hb.apart.sum_inter,mul_sum]
    exact sum_le_sum fun I hi => (hg I hi).1
  have hl : 4*a*(B.biUnion (loss a)).card ≤ 2*∑ J ∈ B, J.pts.card := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun J hj => lose_le (a := a) (hb.out J hj).2.1
  have hx := union_est (replace_subset ha hg)
  have he := h.optimal _ _ (h.toPacking.replace hb)
  have ho := card_sdiff_add_card_inter E (bulk B)
  rw [inter_comm] at ho
  rw [mul_add K] at he
  have hs : (bulk B ∩ E).card ≤ (B.biUnion (loss a)).card + K*b := by
    unfold E at *; omega
  have ho' := Nat.mul_le_mul_left a hs
  rw [mul_add] at ho'
  rw [mul_assoc 4] at hl
  rw [mul_assoc, mul_assoc]
  omega

end TruthMines.Results.ShortLaw
