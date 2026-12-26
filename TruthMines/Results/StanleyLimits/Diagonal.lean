module

public import TruthMines.Results.StanleyLimits.Coding
import Mathlib.Data.Finset.Max

/-!
# Saving a coordinate on the quotient side

If a minimal generator were strictly below a second one on every
fixed coordinate of its assigned quotient space, the space would
contain a multiple of the first generator. Thus when counting the
fixed exponents we can subtract their minimum without losing information.
-/

@[expose] public section

namespace TruthMines.Results.StanleyLimits

open Finset Core.Combinatorics

variable {W : Type} {D : Set (W → ℕ)} {P : Finset (Space W)}
  {x y : W → ℕ} {p : Space W}

/-- Coordinatewise upward closure of an exponent family. -/
def Upward (D : Set (W → ℕ)) := ∀ x ∈ D, ∀ y, x ≤ y → y ∈ D

theorem no_diagonal (hd : Upward D) (h : Decomposes Dᶜ P) (hp : p ∈ P)
    (hx : Near x p) (hy : y ∈ D) : ¬∀ i ∉ p.free, y i < x i := by
  intro hl
  let z := fun i => max (p.base i) (y i)
  have hz : p.contains z := by
    refine fun i => ⟨le_max_left _ _, fun hi => max_eq_left ?_⟩
    have := hl i hi
    have := hx.close i
    omega
  exact h.1 p hp z hz (hd y hy z (fun _ => le_max_right _ _))

variable [Fintype W]

omit [Fintype W] in
theorem fixed_exists (hd : Upward D) (h : Decomposes Dᶜ P) (hp : p ∈ P)
    (hx : Near x p) (hm : x ∈ D) : ∃ i, i ∉ p.free := by
  by_contra! hn
  exact no_diagonal hd h hp hx hm (fun i hi => (hi (hn i)).elim)

variable [DecidableEq W]

def reduced (x : W → ℕ) (Z : Finset W) (t : ℕ) : W → ℕ :=
  fun i => if i ∈ Z then 0 else x i - t

theorem reduced_sparse {d M : ℕ} {Z : Finset W} (h : ∀ i, x i ≤ M)
    (hc : Zᶜ.card ≤ d) : Sparse d M (reduced x Z 0) := by
  refine ⟨(card_le_card ?_).trans hc, fun i => ?_⟩
  · intro j hj
    exact mem_compl.mpr (fun hm => (mem_filter.mp hj).2 (by simp [reduced, hm]))
  unfold reduced
  split <;> simp [h]

theorem diagonal_sparse {d M : ℕ} {Z : Finset W} (h : ∀ i, x i ≤ M)
    (hc : Zᶜ.card ≤ d + 1) (hne : ∃ i, i ∉ Z) :
    ∃ t, (∀ i ∉ Z, t ≤ x i) ∧ Sparse d M (reduced x Z t) := by
  obtain ⟨j,hj⟩ := hne
  obtain ⟨i, hi, hl⟩ := exists_min_image Zᶜ x ⟨j, mem_compl.mpr hj⟩
  refine ⟨x i, fun _ h => hl _ (mem_compl.mpr h), ?_, fun l => ?_⟩
  · have hs : support (reduced x Z (x i)) ⊆ Zᶜ.erase i := by
      intro l hm
      have hh := (mem_filter.mp hm).2
      refine mem_erase.mpr ⟨?_, mem_compl.mpr (fun hi => hh (by simp [reduced, hi]))⟩
      rintro rfl
      simp [reduced] at hh
    have ht := card_le_card hs
    rw [card_erase_of_mem hi] at ht
    omega
  unfold reduced
  split
  · exact Nat.zero_le _
  exact (Nat.sub_le _ _).trans (h l)

omit [Fintype W] in
theorem restore {q : Space W} {t u : ℕ} (hd : Upward D) (h : Decomposes Dᶜ P)
    (hp : p ∈ P) (hq : q ∈ P) (hx : Near x p) (hy : Near y q)
    (hm : x ∈ D) (hn : y ∈ D) (hf : p.free = q.free)
    (ht : ∀ i ∉ p.free, t ≤ x i) (hu : ∀ i ∉ q.free, u ≤ y i)
    (he : reduced x p.free t = reduced y q.free u) :
    ∀ i ∉ p.free, x i = y i := by
  have eq (i) (hi : i ∉ p.free) : x i + u = y i + t := by
    have hi' : i ∉ q.free := hf ▸ hi
    have he' := congrFun he i
    simp [reduced, hi, hi'] at he'
    have h₁ := ht i hi
    have h₂ := hu i hi'
    omega
  rcases lt_trichotomy t u with hlt | rfl | hgt
  · apply (no_diagonal hd h hq hy hm ?_).elim
    intro i hi
    have := eq i (hf.symm ▸ hi)
    omega
  · exact fun i hi => Nat.add_right_cancel (eq i hi)
  apply (no_diagonal hd h hp hx hn ?_).elim
  intro i hi
  have := eq i hi
  omega

end TruthMines.Results.StanleyLimits
