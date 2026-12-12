module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

/-!
# Permutation arrays of distance length minus one

Each insertion replaces the entry in an old position by a new symbol and
moves the displaced value to the corresponding new position. In different
blocks the positions and the displaced values must be separated. Within a
block the original rows disagree everywhere, so the insertions may create
one agreement in total.
-/

@[expose] public section

open Function Finset

namespace TruthMines.PermutationArrays

/-- An array of `m` permutations of length `n` at minimum Hamming distance at least `n - 1`. -/
def HasArray (n m : ℕ) : Prop :=
  ∃ C : Finset (Equiv.Perm (Fin n)), C.card = m ∧
    ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → n - 1 ≤ #{i | σ i ≠ τ i}

variable {X Y I J : Type*}

/-- Two words agree in at most one position. -/
def AtMostOne (f g : X → Y) : Prop :=
  ∀ ⦃x y⦄, f x = g x → f y = g y → x = y

theorem AtMostOne.symm {f g : X → Y} (h : AtMostOne f g) : AtMostOne g f :=
  fun _ _ hx hy => h hx.symm hy.symm

private theorem distance_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    n - 1 ≤ #{i | σ i ≠ τ i} ↔ AtMostOne σ τ := by
  have count := card_filter_add_card_filter_not (s := univ) (fun i => σ i = τ i)
  rw [card_univ, Fintype.card_fin] at count
  have aux : n - 1 ≤ #{i | σ i ≠ τ i} ↔ #{i | σ i = τ i} ≤ 1 := by
    change _ + #{i | σ i ≠ τ i} = n at count
    omega
  rw [aux, card_le_one]
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h x y hx hy => h x hx y hy, fun h _ hx _ hy => h hx hy⟩

/-- Transport an indexed family on any finite alphabet to a set of permutations of `Fin n`. -/
theorem hasArray_of_rows [Fintype X] [Fintype I] {n m : ℕ}
    (hn : Fintype.card X = n) (hm : Fintype.card I = m) (hn' : 2 ≤ n)
    (row : I → X → X) (inj : ∀ i, Injective (row i))
    (sep : ∀ ⦃i j⦄, i ≠ j → AtMostOne (row i) (row j)) : HasArray n m := by
  classical
  let e := Fintype.equivFinOfCardEq hn
  let code (i : I) : Equiv.Perm (Fin n) :=
    e.permCongr (Equiv.ofBijective _ (inj i).bijective_of_finite)
  have apart {i j : I} (h : i ≠ j) : AtMostOne (code i) (code j) := by
    intro x y hx hy
    exact e.symm.injective (sep h (e.injective hx) (e.injective hy))
  have unique : Injective code := by
    intro i j eq
    by_contra h
    have : Subsingleton (Fin n) :=
      ⟨fun _ _ => apart h (by rw [eq]) (by rw [eq])⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this
    rw [Fintype.card_fin] at this
    omega
  refine ⟨univ.image code, by rw [card_image_of_injective _ unique, card_univ, hm], ?_⟩
  intro σ hσ τ hτ h
  obtain ⟨i, _, rfl⟩ := mem_image.mp hσ
  obtain ⟨j, _, rfl⟩ := mem_image.mp hτ
  exact (distance_iff _ _).mpr (apart (fun hij => h (congrArg code hij)))

/-- Two columns distinguish all rows. The square bound suffices to assign distinct offsets. -/
theorem HasArray.rows {r m : ℕ} (h : HasArray r m) (hr : 2 ≤ r) :
    m ≤ r ^ 2 ∧ ∃ C : Finset (Equiv.Perm (Fin r)), C.card = m ∧
      ∀ ⦃σ τ : C⦄, σ ≠ τ → AtMostOne σ.val τ.val := by
  obtain ⟨C, hc, hdist⟩ := h
  have sep {σ τ : C} (hne : σ ≠ τ) : AtMostOne σ.val τ.val :=
    (distance_iff _ _).mp (hdist _ σ.property _ τ.property (mt Subtype.ext hne))
  refine ⟨?_, C, hc, fun _ _ => sep⟩
  let x : Fin r := ⟨0, by omega⟩
  let y : Fin r := ⟨1, by omega⟩
  have inj : Injective (fun σ : C => (σ.val x, σ.val y)) := by
    intro σ τ h
    by_contra ne
    have := congrArg Fin.val (sep ne (congrArg Prod.fst h) (congrArg Prod.snd h))
    exact Nat.zero_ne_one this
  simpa [Fintype.card_coe, hc, sq] using Fintype.card_le_of_injective _ inj

section Insertion

open Sum
open scoped Classical

/-- Insert every symbol of `J` simultaneously, one per designated old position. -/
noncomputable def insertAll (f : X → X) (p : J → X) : X ⊕ J → X ⊕ J
  | inl x => if h : ∃ j, p j = x then inr h.choose else inl (f x)
  | inr i => inl (f (p i))

theorem insertAll_injective {f : X → X} {p : J → X} (hf : Injective f)
    (hp : Injective p) : Injective (insertAll f p) := by
  rintro (x | i) (y | j) h
  · simp only [insertAll] at h
    split at h <;> split at h
    · rename_i a b
      exact congrArg inl (a.choose_spec.symm.trans
        ((congrArg p (inr.inj h)).trans b.choose_spec))
    · contradiction
    · contradiction
    · exact congrArg inl (hf (inl.inj h))
  · simp only [insertAll] at h
    split at h
    · contradiction
    · rename_i hx
      exact (hx ⟨j, (hf (inl.inj h)).symm⟩).elim
  · simp only [insertAll] at h
    split at h
    · contradiction
    · rename_i hy
      exact (hy ⟨i, hf (inl.inj h)⟩).elim
  · exact congrArg inr (hp (hf (inl.inj h)))

private theorem old_agreement {f g : X → X} {p s : J → X} {x : X}
    (h : insertAll f p (inl x) = insertAll g s (inl x)) :
    f x = g x ∨ ∃ j, p j = x ∧ s j = x := by
  simp only [insertAll] at h
  split at h <;> split at h
  · rename_i a b
    exact .inr ⟨_, a.choose_spec, (congrArg s (inr.inj h)).trans b.choose_spec⟩
  · contradiction
  · contradiction
  · exact .inl (inl.inj h)

theorem insertAll_between {f g : X → X} {p s : J → X} (base : AtMostOne f g)
    (pos : ∀ i, p i ≠ s i) (val : ∀ i, f (p i) ≠ g (s i)) :
    AtMostOne (insertAll f p) (insertAll g s) := by
  have old {x : X} (h : insertAll f p (inl x) = insertAll g s (inl x)) : f x = g x := by
    rcases old_agreement h with eq | ⟨i, h₁, h₂⟩
    · exact eq
    · exact (pos i (h₁.trans h₂.symm)).elim
  rintro (x | i) (y | j) hx hy
  · exact congrArg inl (base (old hx) (old hy))
  · exact (val j (inl.inj hy)).elim
  · exact (val i (inl.inj hx)).elim
  · exact (val i (inl.inj hx)).elim

theorem insertAll_within {f g : X → X} {p s : J → X} (base : ∀ x, f x ≠ g x)
    (pos : AtMostOne p s) (val : AtMostOne (f ∘ p) (g ∘ s))
    (cross : ∀ i j, p i = s i → f (p j) ≠ g (s j)) :
    AtMostOne (insertAll f p) (insertAll g s) := by
  have old {x : X} (h : insertAll f p (inl x) = insertAll g s (inl x)) :
      ∃ i, p i = x ∧ p i = s i := by
    obtain ⟨i, hi, hi'⟩ := (old_agreement h).resolve_left (base x)
    exact ⟨i, hi, hi.trans hi'.symm⟩
  rintro (x | i) (y | j) hx hy
  · obtain ⟨i, hi, ei⟩ := old hx
    obtain ⟨j, hj, ej⟩ := old hy
    exact congrArg inl (hi.symm.trans ((congrArg p (pos ei ej)).trans hj))
  · obtain ⟨i, _, ei⟩ := old hx
    exact (cross i j ei (inl.inj hy)).elim
  · obtain ⟨j, _, ej⟩ := old hy
    exact (cross j i ej (inl.inj hx)).elim
  · exact congrArg inr (val (inl.inj hx) (inl.inj hy))

/-- The residual block keeps the two alphabets separate. -/
theorem insertAll_vs_append {f g : X → X} {p : J → X} (base : AtMostOne f g) (t : J → J) :
    AtMostOne (insertAll f p) (Sum.map g t) := by
  have old {x : X} (h : insertAll f p (inl x) = Sum.map g t (inl x)) : f x = g x := by
    simp only [insertAll, Sum.map_inl] at h
    split at h
    · contradiction
    · exact inl.inj h
  rintro (x | i) (y | j) hx hy
  · exact congrArg inl (base (old hx) (old hy))
  all_goals simp [insertAll] at *

end Insertion

end TruthMines.PermutationArrays
