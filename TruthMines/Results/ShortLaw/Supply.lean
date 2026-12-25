module

public import TruthMines.Results.ShortLaw.Reserve

/-!
# Reusing a labeled path for many different walks

The price of an interval on a line is its length. Following the wire
reuse strategy of OpenAI, Euclidean Tensor Geometry, §§13–15, we charge
for a reference path once, whatever the number of walks using its
interior. Each entry and exit, in contrast, must be available for its
own walk. Here the sharing is exact.
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {P n K Q c b : ℕ} {w : Tape} {A B : Finset Span} {I J : Span}

/-- A local placement which may still be connected to arbitrary walks on
the complement. We count the vertices, leaving all singletons available. -/
def Supply (w : Tape) (n : ℕ) (A : Finset Span) (c : ℕ) :=
  ∃ u : Span → ℕ → ℕ, (∀ I ∈ A, ∀ i ∈ I.pts, u I i < c) ∧
  ∀ ⦃I⦄, I ∈ A → ∀ ⦃J⦄, J ∈ A → ∀ ⦃i⦄, i ∈ I.pts → ∀ ⦃k⦄, k ∈ J.pts →
    u I i = u J k → ∀ ⦃a j l⦄, Step w n i a j → Step w n k a l →
    j = l ∨ (j ∈ I.pts ∧ l ∈ J.pts ∧ u I j = u J l)

theorem Supply.mono (h : Supply w n A c) (hs : B ⊆ A) : Supply w n B c := by
  obtain ⟨u,h1,h2⟩ := h
  exact ⟨u,fun I hi => h1 I (hs hi), fun _ hi _ hj => h2 (hs hi) (hs hj)⟩

theorem Supply.join (h : Supply w n A c) (g : Supply w n B b) :
    Supply w n (A ∪ B) (c+b) := by
  obtain ⟨u,hu,gu⟩ := h
  obtain ⟨v,hv,gv⟩ := g
  refine ⟨fun I i => if I ∈ A then u I i else c + v I i,?_,?_⟩
  · intro I hi i hx
    dsimp only
    split
    next h => exact (hu I h _ hx).trans_le (by omega)
    next h => exact Nat.add_lt_add_left (hv I ((mem_union.mp hi).resolve_left h) _ hx) _
  intro I hi J hj i hx k hy he a j l hs ht
  dsimp only at he ⊢
  by_cases hI : I ∈ A <;> by_cases hJ : J ∈ A <;> simp only [hI,hJ,ite_true,ite_false,
    Nat.add_left_cancel_iff] at he ⊢
  · exact gu hI hJ hx hy he hs ht
  · have := hu I hI i hx; omega
  · have := hu J hJ k hy; omega
  · exact gv ((mem_union.mp hi).resolve_left hI) ((mem_union.mp hj).resolve_left hJ) hx hy he hs ht

structure Packing (w : Tape) (n : ℕ) (R : Finset ℕ) (A : Finset Span) (c : ℕ) : Prop where
  out : ∀ I ∈ A, 0 < I.lo ∧ I.lo ≤ I.hi ∧ I.hi < n
  apart : Apart A
  clear : ∀ I ∈ A, ∀ i ∈ I.pts, i ∉ R
  supply : Supply w n A c

def rest (n : ℕ) (R : Finset ℕ) (A : Finset Span) := range (n+1) \ (R ∪ bulk A)

theorem combine {R : Finset ℕ} (h : Packing w n R A c) (v : ℕ → Pin)
    (C : Finset Pin) (hv : Valid w n v) (hd : v 0 ≠ v n) (hr : ∀ i ∈ R, v i ∈ C)
    (hu : ∀ i ∉ R, ∀ j, v j = v i → j = i)
    {N : ℕ} (hN : C.card + (rest n R A).card + c ≤ N) : ¬IsLaw w n N := by
  classical
  obtain ⟨u,hb,hc⟩ := h.supply
  let y (i : ℕ) : Pin ⊕ ℕ := if hi : i ∈ bulk A then
    .inr (u (mem_biUnion.mp hi).choose i) else .inl (v i)
  have miss (i : ℕ) (hi : i ∉ bulk A) : y i = .inl (v i) := by simp [y,hi]
  have hit {I : Span} {i : ℕ} (hi : I ∈ A) (hx : i ∈ I.pts) : y i = .inr (u I i) := by
    have hh : i ∈ bulk A := mem_biUnion.mpr ⟨I,hi,hx⟩
    rw [show y i = .inr (u (mem_biUnion.mp hh).choose i)
      by simp [y,hh]]
    obtain ⟨h1,h2⟩ := (mem_biUnion.mp hh).choose_spec
    rw [h.apart h1 hi h2 hx]
  have equal {j l : ℕ} (he : v j = v l) : y j = y l := by
    by_cases hj : j ∈ bulk A
    · obtain ⟨I,hI,hj⟩ := mem_biUnion.mp hj
      rw [hu j (h.clear I hI j hj) l he.symm]
    by_cases hl : l ∈ bulk A
    · obtain ⟨I,hI,hl⟩ := mem_biUnion.mp hl
      rw [hu l (h.clear I hI l hl) j he]
    rw [miss _ hj,miss _ hl,he]
  have hy : Valid w n y := by
    intro i a j k l hs ht he
    by_cases hi : i ∈ bulk A
    · obtain ⟨I,hI,hi⟩ := mem_biUnion.mp hi
      rw [hit hI hi] at he
      by_cases hk : k ∈ bulk A
      · obtain ⟨J,hJ,hk⟩ := mem_biUnion.mp hk
        rw [hit hJ hk] at he
        rcases hc hI hJ hi hk (Sum.inr.inj he) hs ht with rfl|⟨hj,hl,hf⟩
        · rfl
        rw [hit hI hj, hit hJ hl, hf]
      rw [miss _ hk] at he; contradiction
    rw [miss _ hi] at he
    by_cases hk : k ∈ bulk A
    · obtain ⟨I,hI,hk⟩ := mem_biUnion.mp hk
      rw [hit hI hk] at he; contradiction
    rw [miss _ hk] at he
    exact equal (hv hs ht (Sum.inl.inj he))
  have ho : y 0 ≠ y n := by
    have hx (i : ℕ) (hi : i ∈ bulk A) : 0 < i ∧ i < n := by
      obtain ⟨I,hI,hi⟩ := mem_biUnion.mp hi
      have := h.out I hI
      rw [Span.mem] at hi; omega
    rw [miss _ (fun h => by have := hx 0 h; omega),miss _ (fun h => by have := hx n h; omega)]
    exact fun h => hd (Sum.inl.inj h)
  let s := C ∪ (rest n R A).image v
  apply refute hy ho ((s.image Sum.inl) ∪ ((range c).image Sum.inr))
  · intro i hi
    by_cases h' : i ∈ bulk A
    · obtain ⟨I,hI,hx⟩ := mem_biUnion.mp h'
      rw [hit hI hx]
      exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (hb _ hI _ hx)))
    rw [miss _ h']
    apply mem_union_left
    apply mem_image_of_mem
    by_cases hi' : i ∈ R
    · exact mem_union_left _ (hr i hi')
    exact mem_union_right _ (mem_image_of_mem _ (by simp [rest,hi',h',Nat.lt_succ_of_le hi]))
  · refine (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans ?_)
      (card_image_le.trans_eq (card_range _))).trans hN)
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

end TruthMines.Results.ShortLaw
