module

public import TruthMines.Results.SevenQuadratics.Waves

/-! Spacing in one residue class, with an optional dilation of the interval. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X q : ℕ}

lemma residue_step {x y : ℤ} (h : x < y) (e : (x : ZMod q) = y) : (q:ℤ) ≤ y - x :=
  Int.le_of_dvd (sub_pos.mpr h) ((ZMod.intCast_eq_intCast_iff x y q).mp e).dvd

lemma residue_diameter {s : Finset ℤ}
    (hc : ∀ x ∈ s, ∀ y ∈ s, (x : ZMod q) = y) (hs : s.Nonempty) :
    (q:ℤ) * #s ≤ q + (s.max' hs - s.min' hs) := by
  induction s using Finset.induction_on_max with
  | empty => simp at hs
  | insert a s hlt ih =>
    have ha : a ∉ s := fun ha ↦ (hlt a ha).ne rfl
    by_cases h : s.Nonempty
    · have hmax : (insert a s).max' hs = a := by
        apply le_antisymm _ (le_max' _ _ (mem_insert_self _ _))
        apply max'_le
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact le_rfl
        exact (hlt _ hx).le
      have hmin := min'_le (insert a s) (s.min' h) (mem_insert_of_mem (min'_mem _ _))
      have ht := residue_step (hlt _ (max'_mem s h))
        (hc _ (mem_insert_of_mem (max'_mem _ _)) a (mem_insert_self _ _))
      have hu := ih (fun x hx y hy ↦ hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)) h
      rw [hmax,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      linarith
    · have := not_nonempty_iff_eq_empty.mp h
      subst s
      simp

lemma residue_count {s : Finset ℤ} {j D : ℕ}
    (hc : ∀ x ∈ s, ∀ y ∈ s, (x : ZMod q) = y)
    (hd : ∀ x ∈ s, ∀ y ∈ s, (j:ℤ) * (x-y) ≤ D) :
    (q*j) * #s ≤ q*j + D := by
  by_cases hs : s.Nonempty
  · have h := mul_le_mul_of_nonneg_left (residue_diameter hc hs) (Int.natCast_nonneg j)
    have h' := hd _ (max'_mem _ hs) _ (min'_mem _ hs)
    have : ((q:ℤ)*j) * #s ≤ (q:ℤ)*j + D := by linarith
    exact_mod_cast this
  · simp [not_nonempty_iff_eq_empty.mp hs]

lemma residue_inj {x y : ℤ} (hx : x ∈ interval X) (hy : y ∈ interval X)
    (he : (x : ZMod X) = y) : x = y := by
  have := mem_Icc.mp hx
  have := mem_Icc.mp hy
  rcases lt_trichotomy x y with h|h|h
  · have := residue_step h he
    omega
  · exact h
  · have := residue_step h he.symm
    omega

lemma sum_interval [NeZero X] {R : Type} [AddCommMonoid R] (f : ZMod X → R) :
    ∑ x ∈ interval X, f (x : ZMod X) = ∑ r : ZMod X, f r := by
  have hi : Set.InjOn (fun x : ℤ ↦ (x:ZMod X)) (interval X) :=
    fun _ hx _ hy ↦ residue_inj hx hy
  rw [← sum_image hi]
  have he : (interval X).image (fun x : ℤ ↦ (x:ZMod X)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injOn hi,card_univ,ZMod.card,card_interval])
  rw [he]

lemma interval_count (hq : q ≤ X) {s : Finset ℤ} (hs : s ⊆ interval X)
    (hc : ∀ x ∈ s, ∀ y ∈ s, (x : ZMod q) = y) :
    q * #s ≤ 2*X := by
  have h := residue_count (j := 1) (D := X) hc (by
    intro x hx y hy
    have := mem_Icc.mp (hs hx)
    have := mem_Icc.mp (hs hy)
    simpa using (show x-y ≤ (X:ℤ) by omega))
  rw [mul_one] at h
  omega

end TruthMines.Results.SevenQuadratics
