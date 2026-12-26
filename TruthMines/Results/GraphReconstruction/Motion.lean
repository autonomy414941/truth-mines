module

public import TruthMines.Results.GraphReconstruction.Marker

/-!
# Competing placements of an induced pattern

An injection moving m points of A has a set R of at least m/3 moved
points whose images avoid R. Many further points B of A avoid R both
before and after the injection. Comparing all pairs in R × B with their
images thus tests distinct internal bits against data outside those bits.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction.Marker

variable {V : Type*} {A : Finset V} {m : ℕ}

/-- The points of the pattern moved by a placement. -/
def moved (A : Finset V) (f : V → V) : Finset V := A.filter fun a => f a ≠ a

/-- Thin a moved set even when each point is assigned its own comparison
and the resulting map fails to be injective. -/
theorem thin (A : Finset V) (e : V → V) :
    ∃ R ⊆ moved A e, R.card = ((moved A e).card + 2) / 3 ∧ ∀ a ∈ R, e a ∉ R := by
  let good (R : Finset V) := ∀ a ∈ R, e a ∉ R
  let S := (moved A e).powerset.filter good
  have hn : S.Nonempty := ⟨∅, by simp [S, good]⟩
  obtain ⟨R, hr, hmax⟩ := exists_max_image S card hn
  obtain ⟨hs, he⟩ := mem_filter.mp hr
  have hsub := mem_powerset.mp hs
  let P := (moved A e).filter fun a => e a ∈ R
  have hp : P.card ≤ R.card := by
    apply hmax
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
    exact fun a ha hh => he _ (mem_filter.mp ha).2 (mem_filter.mp hh).2
  have hcov : moved A e ⊆ R ∪ R.image e ∪ P := by
    intro a ha
    by_contra h
    simp only [mem_union, not_or] at h
    have hi : insert a R ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hsub), ?_⟩
      intro b hb hh
      rcases mem_insert.mp hb with rfl | hb
      · rcases mem_insert.mp hh with heq | hm
        · exact (mem_filter.mp ha).2 heq
        · exact h.2 (mem_filter.mpr ⟨ha, hm⟩)
      · rcases mem_insert.mp hh with heq | hm
        · exact h.1.2 (mem_image.mpr ⟨b, hb, heq⟩)
        · exact he b hb hm
    have hh := hmax _ hi
    rw [card_insert_of_notMem h.1.1] at hh
    omega
  have hc : (moved A e).card ≤ 3 * R.card := by
    have := card_le_card hcov
    have := card_union_le (R ∪ R.image e) P
    have := card_union_le R (R.image e)
    have : (R.image e).card ≤ R.card := card_image_le
    omega
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq
    (show ((moved A e).card + 2) / 3 ≤ R.card by omega)
  exact ⟨U, hu.trans hsub, hc, fun a ha hh => he _ (hu ha) (hu hh)⟩

/-- A rectangular array of affected comparisons with all images outside
the array. -/
theorem rectangle (e : Equiv.Perm V) {L : ℕ} (hL : 0 < L) (hs : A.card = 32 * L) :
    ∃ R ⊆ A, ∃ B ⊆ A, Disjoint R B ∧ (∀ a ∈ R, e a ∉ R) ∧ (∀ b ∈ B, e b ∉ R) ∧
      3 * L * (moved A e).card ≤ R.card * B.card := by
  obtain ⟨R, hr, hc, he⟩ := thin A e
  have hra : R ⊆ A := hr.trans (filter_subset _ _)
  let B := A \ (R ∪ R.image e.symm)
  refine ⟨R, hra, B, sdiff_subset, ?_, he, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_union_left _ h)
  · intro b hb h
    exact (mem_sdiff.mp hb).2 (mem_union_right _ (mem_image.mpr ⟨e b, h, e.symm_apply_apply _⟩))
  · have hm : (moved A e).card ≤ A.card := card_filter_le _ _
    have hb : 9 * L ≤ B.card := by
      have := card_sdiff_add_card_inter A (R ∪ R.image e.symm)
      have := card_le_card (inter_subset_right (s₁ := A) (s₂ := R ∪ R.image e.symm))
      have := card_union_le R (R.image e.symm)
      have : (R.image e.symm).card ≤ R.card := card_image_le
      unfold B
      omega
    calc
      _ ≤ 3 * L * (3 * R.card) := Nat.mul_le_mul_left _ (by omega)
      _ = R.card * (9 * L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb

variable [Fintype V]

/-- A placement is recorded on A alone, with the identity elsewhere. -/
def competitors (A : Finset V) (m : ℕ) : Finset (V → V) :=
  univ.filter fun f => (moved A f).card = m ∧ (∀ a ∉ A, f a = a) ∧
    ∃ e : Equiv.Perm V, ∀ a ∈ A, e a = f a

theorem mem_competitors {f : V → V} :
    f ∈ competitors A m ↔ (moved A f).card = m ∧ (∀ a ∉ A, f a = a) ∧
      ∃ e : Equiv.Perm V, ∀ a ∈ A, e a = f a := by
  simp only [competitors, mem_filter, mem_univ, true_and]

theorem card_competitors (A : Finset V) (m : ℕ) :
    (competitors A m).card ≤ (Fintype.card V ^ 2) ^ m := by
  let P := competitors A m
  let enum (f : P) := (equivFinOfCardEq (mem_competitors.mp f.property).1).symm
  let code (f : P) (i : Fin m) : V × V := ((enum f i).val, f.val (enum f i))
  have hi : Function.Injective code := by
    have agree (f g : P) (he : code f = code g) (a : V) (ha : f.val a ≠ a) :
        f.val a = g.val a := by
      have hma : a ∈ moved A f.val := by
        by_cases h : a ∈ A
        · exact mem_filter.mpr ⟨h, ha⟩
        · exact (ha ((mem_competitors.mp f.property).2.1 a h)).elim
      obtain ⟨i, hi⟩ := (enum f).surjective ⟨a, hma⟩
      have hh := congrFun he i
      unfold code at hh
      rw [hi] at hh
      have hg : a = (enum g i).val := congrArg Prod.fst hh
      exact (congrArg Prod.snd hh).trans (congrArg g.val hg.symm)
    intro f g he
    apply Subtype.ext
    funext a
    by_cases h : f.val a = a
    · by_cases h' : g.val a = a
      · exact h.trans h'.symm
      · exact (agree g f he.symm a h').symm
    · exact agree f g he a h
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    pow_two] using Fintype.card_le_of_injective code hi

end TruthMines.Results.GraphReconstruction.Marker
