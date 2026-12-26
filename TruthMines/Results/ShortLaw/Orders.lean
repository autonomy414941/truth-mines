module

public import TruthMines.Results.ShortLaw.Copy

/-!
# Packing the requests made of a single reference interval
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {w : Tape} {n a r c K d : ℕ} {R : Finset ℕ} {A B : Finset Span} {J : Span}

def Useful (w : Tape) (n a : ℕ) (R : Finset ℕ) (A : Finset Span) (J I : Span) :=
  Copy w n I J ∧ (∀ i ∈ I.pts, i ∉ R) ∧ Gain A (rest n R A) a I

def Available (w : Tape) (n a r : ℕ) (R : Finset ℕ) (A : Finset Span) (J : Span) :=
  ∀ U : Finset ℕ, U.card ≤ r*r → ∃ I, Useful w n a R A J I ∧ Disjoint I.pts U

theorem UniqueEnds.sub (h : UniqueEnds B) {F : Finset Span} (hf : F ⊆ B) : UniqueEnds F :=
  fun _ hi _ hj => h (hf hi) (hf hj)

def Within (d r : ℕ) (J : Span) := d ≤ J.lo ∧ J.lo ≤ J.hi ∧ J.hi < d+r

theorem Within.size (h : Within d r J) : J.pts.card ≤ r := by
  rw [Span.pts,Nat.card_Icc]; unfold Within at h; omega

theorem UniqueEnds.count (h : UniqueEnds B) (hf : ∀ J ∈ B, Within d r J) :
    B.card ≤ r := by
  have he : Set.InjOn Span.lo ↑B := by
    intro I hi J hj hq
    exact h hi hj (i := I.lo) (by simp [Span.endset]) (by simp [Span.endset,hq])
  rw [← card_image_of_injOn he]
  have hs : B.image Span.lo ⊆ Ico d (d+r) := by
    intro x hx
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
    have := hf I hi
    unfold Within at this
    apply mem_Ico.mpr; omega
  exact (card_le_card hs).trans_eq (by simp)

theorem Copy.size {I : Span} (h : Copy w n I J) : I.pts.card = J.pts.card := by
  rw [Span.size h.src.2.1.le,Span.size h.dst.2.1.le,h.same]

theorem assign (h : UniqueEnds B) (hd : ∀ J ∈ B, Within d r J)
    (hu : ∀ J ∈ B, Available w n a r R A J) :
    ∃ f : Span → Span, (∀ J ∈ B, Useful w n a R A J (f J)) ∧
      ∀ J ∈ B, ∀ I ∈ B, ∀ i ∈ (f J).pts, i ∈ (f I).pts → J = I := by
  induction B using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert J B hj ih =>
    have h' := h.sub (subset_insert J B)
    have hd' := fun I (hi : I ∈ B) => hd I (mem_insert_of_mem hi)
    obtain ⟨f,hf,hg⟩ := ih h' hd' (fun I hi => hu I (mem_insert_of_mem hi))
    let U := B.biUnion fun I => (f I).pts
    have hn : U.card ≤ r*r :=
      (count_union B _ (show ∀ I ∈ B, (f I).pts.card ≤ r from
        fun I hi => (hf I hi).1.size.trans_le (hd' I hi).size)).trans
        (Nat.mul_le_mul_right _ (h'.count hd'))
    obtain ⟨S,hs,hh⟩ := hu J (mem_insert_self ..) U hn
    refine ⟨Function.update f J S,?_,?_⟩
    · intro I hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa using hs
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
      exact hf I hi
    intro I hi L hl i hx hy
    by_cases hI : I = J
    · subst I
      rw [Function.update_self] at hx
      rcases mem_insert.mp hl with rfl|hl
      · rfl
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hj)] at hy
      exact (disjoint_left.mp hh hx (mem_biUnion.mpr ⟨L,hl,hy⟩)).elim
    have hi' := (mem_insert.mp hi).resolve_left hI
    rw [Function.update_of_ne hI] at hx
    rcases mem_insert.mp hl with rfl|hl
    · rw [Function.update_self] at hy
      exact (disjoint_left.mp hh hy (mem_biUnion.mpr ⟨I,hi',hx⟩)).elim
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hj)] at hy
    exact hg I hi' L hl i hx hy

theorem Best.local_bound (h : Best w n K R A c) (hw : Reduced w n) (ha : 0 < a)
    (hb : UniqueEnds B) (hd : ∀ J ∈ B, Within d r J)
    (hu : ∀ J ∈ B, Available w n a r R A J) :
    ∑ J ∈ B, J.pts.card ≤ 2*a*K*r := by
  classical
  obtain ⟨f,hf,hg⟩ := assign hb hd hu
  have hi : Set.InjOn f ↑B := by
    intro I hI J hJ he
    have := (hf I hI).1.src
    exact hg I hI J hJ (f I).lo (by simp; omega) (by rw [← he]; simp; omega)
  let u (I : Span) := if h : I ∈ B.image f then (mem_image.mp h).choose else I
  have huf (I : Span) (hI : I ∈ B) : u (f I) = I := by
    have he := mem_image_of_mem f hI
    unfold u; rw [dite_eq_left he]
    exact hi (mem_image.mp he).choose_spec.1 hI (mem_image.mp he).choose_spec.2
  have hx (I : Span) (hI : I ∈ B.image f) : u I ∈ B ∧ Useful w n a R A (u I) I := by
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hI
    rw [huf J hJ]
    exact ⟨hJ,hf J hJ⟩
  have hp : Packing w n R (B.image f) r := by
    refine ⟨fun I hI => ?_,?_,fun I hI => (hx I hI).2.2.1,?_⟩
    · have := (hx I hI).2.1.src; omega
    · intro I hI J hJ i h1 h2
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hI
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hJ
      exact congrArg f (hg S hS T hT i h1 h2)
    apply supply_of_copies (d := d) hw (fun I hI => (hx I hI).2.1)
    · intro I hI
      have hh := hd _ (hx I hI).1
      exact ⟨hh.1,hh.2.2⟩
    intro I hI J hJ i h1 h2
    have he := hb (hx I hI).1 (hx J hJ).1 h1 h2
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hI
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hJ
    exact congrArg f (by rwa [huf S hS,huf T hT] at he)
  apply le_trans _ (h.budget hp ha (fun I hI => (hx I hI).2.2.2))
  rw [sum_image hi]
  exact sum_le_sum fun I hI => (hf I hI).1.size.symm.le

end TruthMines.Results.ShortLaw
