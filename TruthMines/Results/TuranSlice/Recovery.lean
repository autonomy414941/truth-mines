module

public import TruthMines.Results.TuranSlice.Labels

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} [LinearOrder V] {G : SimpleGraph V} {L : Finset V}
  {r a b t z c : ℕ} {w : V → V → ℕ}

structure Core (G : SimpleGraph V) (L : Finset V) (g : V → V) (r b t : ℕ) : Prop where
  count : (L.image g).card = r
  clean : ∀ u ∈ L, ∀ v ∈ L, g u = g v → ¬G.Adj u v
  loss : across G L g ≤ 4 * t
  row : ∀ u ∈ L, (holes G L g u).card ≤ 3 * b

lemma from_minima {f : V → Fin r} {g : V → V}
    (clean : ∀ u ∈ L, ∀ v ∈ L, f u = f v → ¬G.Adj u v)
    (cost : across G L f ≤ 4*t) (few : ∀ x ∈ L, (holes G L f x).card ≤ 3*b)
    (pop : ∀ i, (cell L f i).Nonempty)
    (key : ∀ i ∈ L, g i ∈ cell L f (f i) ∧ ∀ y ∈ cell L f (f i), g i ≤ y) :
    Core G L g r b t := by
  have hmem : ∀ x ∈ L, g x ∈ L ∧ f (g x) = f x :=
    fun x hx => in_cell.mp (key _ hx).1
  have rel : ∀ x ∈ L, ∀ y ∈ L, g x = g y ↔ f x = f y := by
    intro x hx y hy
    constructor
    · intro e
      rw [← (hmem x hx).2, ← (hmem y hy).2, e]
    · intro e
      exact le_antisymm
        ((key x hx).2 _ (e.symm ▸ (key y hy).1))
        ((key y hy).2 _ (e ▸ (key x hx).1))
  have inj : Set.InjOn f (L.image g : Finset V) := by
    intro v hv u hu eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    rw [(hmem _ hx).2, (hmem _ hy).2] at eq
    exact (rel _ hx _ hy).mpr eq
  have surj : (L.image g).image f = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x, hx⟩ := pop i
    obtain ⟨xl, eq⟩ := in_cell.mp hx
    exact mem_image.mpr ⟨_, mem_image_of_mem _ xl, (hmem _ xl).2.trans eq⟩
  have row_eq (u : V) (hu : u ∈ L) : holes G L g u = holes G L f u := by
    ext y
    by_cases hy : y ∈ L
    · simp only [in_holes, ne_eq, rel _ hu _ hy]
    · simp [hy]
  refine ⟨?_, fun x hx y hy e => clean x hx y hy ((rel _ hx _ hy).mp e), ?_, ?_⟩
  · rw [← card_image_iff.mpr inj, surj, card_univ, Fintype.card_fin]
  · rw [across_sum] at cost ⊢
    apply le_trans _ cost
    exact sum_le_sum (fun x hx => (congrArg Finset.card (row_eq _ hx)).le)
  · intro u hu
    rw [row_eq u hu]
    exact few u hu

variable [Fintype V] {f : V → Fin r}

lemma recover (wit : Witness G f a t z) (h : Usable G a t z c b)
    (ha : 0 < a) (gap : 4*t < z*z) (free : G.CliqueFree (r+1))
    (acc : Accurate G (low G a b) (64 * (c+1)) a w) :
    Core G (low G a b) (decode (low G a b) a w) r b t := by
  have clean := ordinary_independent wit h gap free
  have few : ∀ x ∈ low G a b, (holes G (low G a b) f x).card ≤ 3*b :=
    fun x hx => (card_le_card (holes_mono G f x (subset_univ _))).trans (low_defects wit h x hx)
  have cost := (across_mono G f (subset_univ (low G a b))).trans wit.cost
  have ct : t ≤ c*a := by have := h.2.2; omega
  have less := h.2.1
  have card := low_card wit h
  have pop : ∀ i, (cell (low G a b) f i).Nonempty := by
    intro i
    have := card i
    exact card_pos.mp (by omega)
  exact from_minima clean cost few pop (decoded clean cost ct few card less ha acc)

end TruthMines.Results.TuranSlice
