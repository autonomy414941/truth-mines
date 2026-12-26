module

public import TruthMines.Results.MaximumDualVC.Maximum
import Mathlib.Tactic.Ring

/-!
# Polynomial evaluation vectors

For any family of sets $A_i$ of size at most $d$, form the column vectors
$\prod_{a\in A_i}(x-a)$ evaluated on the ground set. For fixed $p$, the
columns vanishing at $p$ lie in a space of dimension at most $d$, spanned
by the evaluations of $(x-p)x^j$ for $j<d$. They form a closed row.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC

open Finset Submodule Module

variable {n m d : ℕ} (A : Fin n → Finset (Fin m))

/-- The evaluated products of the linear factors from each column. -/
def values (i : Fin n) (x : Fin m) : ℚ :=
  ∏ a ∈ A i, ((x.val : ℚ) - a.val)

/-- Incidence row of a point. -/
def star (p : Fin m) := univ.filter fun i => p ∈ A i

private theorem values_zero (i : Fin n) (p : Fin m) :
    values A i p = 0 ↔ p ∈ A i := by
  simp [values, prod_eq_zero_iff, sub_eq_zero, Fin.val_inj]

private def generators (d : ℕ) (p : Fin m) : Finset (Fin m → ℚ) :=
  univ.image fun j : Fin d => fun x : Fin m => ((x.val : ℚ) - p.val) * (x.val : ℚ) ^ j.val

private theorem product_mem (p : Fin m) (B : Finset (Fin m)) (k : ℕ)
    (hk : k + B.card < d) :
    (fun x : Fin m => ((x.val : ℚ) - p.val) * (x.val : ℚ) ^ k *
      ∏ a ∈ B, ((x.val : ℚ) - a.val)) ∈ span ℚ (generators d p : Set (Fin m → ℚ)) := by
  induction B using Finset.induction_on generalizing k with
  | empty =>
    simp only [card_empty, add_zero, prod_empty, mul_one] at *
    exact subset_span (mem_image.mpr ⟨⟨k, hk⟩, mem_univ _, rfl⟩)
  | @insert a B ha ih =>
    rw [card_insert_of_notMem ha] at hk
    have hu := ih (k + 1) (by omega)
    have hv := ih k (by omega)
    let L := span ℚ (generators d p : Set (Fin m → ℚ))
    have h := L.sub_mem hu (L.smul_mem (a.val : ℚ) hv)
    convert h using 1
    ext x
    simp only [prod_insert ha, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem star_span (ha : ∀ i, (A i).card ≤ d) (p : Fin m) :
    space (values A) (star A p) ≤ span ℚ (generators d p : Set (Fin m → ℚ)) := by
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  have hp := (mem_filter.mp hi).2
  have hc : 0 < (A i).card := card_pos.mpr ⟨p, hp⟩
  have hk : 0 + ((A i).erase p).card < d := by
    rw [card_erase_of_mem hp]
    have := ha i
    omega
  have h := product_mem p _ _ hk
  change values A i ∈ span ℚ (generators d p : Set (Fin m → ℚ))
  convert h using 1
  ext x
  simp only [values, pow_zero, mul_one]
  exact (mul_prod_erase _ _ hp).symm

private theorem star_rank (ha : ∀ i, (A i).card ≤ d) (p : Fin m) :
    (pivots (values A) (star A p)).card ≤ d := by
  rw [pivots_card]
  refine (Submodule.finrank_mono (star_span A ha p)).trans ?_
  refine (finrank_span_finset_le_card (R := ℚ) (generators d p)).trans ?_
  exact card_image_le.trans (by simp)

private theorem vanishes (p : Fin m) {z : Fin m → ℚ} (hz : z ∈ space (values A) (star A p)) :
    z p = 0 := by
  apply Submodule.span_induction (p := fun z _ => z p = 0) _ _ _ _ hz
  · rintro _ ⟨i, hi, rfl⟩
    exact (values_zero ..).mpr (mem_filter.mp hi).2
  · rfl
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro a x _ hx
    simp [hx]

/-- Every incidence row occurs in the construction. -/
theorem star_mem (ha : ∀ i, (A i).card ≤ d) (p : Fin m) :
    star A p ∈ rows (values A) d := by
  rw [mem_rows, select_card]
  refine ⟨Subset.antisymm ?_ (subset_close ..), max_le (star_rank A ha p) (min_le_left ..)⟩
  intro i hi
  rcases (mem_close ..).mp hi with hin | hn
  · exact hin
  · by_contra h
    exact hn (select_of_outside _ _ _ fun hv =>
      h (mem_filter.mpr ⟨mem_univ _, (values_zero ..).mp (vanishes A p hv)⟩))

end TruthMines.Results.MaximumDualVC
