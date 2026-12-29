module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.IsPrimePow
public import TruthMines.Results.ZarankiewiczExtremalBounds.Defs

/-!
# Full projective-plane incidence matrices and arbitrary square deletions

Extend the self-dual coordinates of the four-deletion construction to
include the missing point and line at infinity. All strips now have
uniform size, so the correction is exactly the deleted block weight.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds.PlaneDeletion

open Finset Sum

noncomputable section

open scoped Classical

variable {K : Type} [Field K]

abbrev Index (K : Type) := Option ((K × K) ⊕ K)

abbrev affine (p : K × K) : Index K := some (inl p)
abbrev ideal (a : K) : Index K := some (inr a)

/-- The last point is the vertical direction, the last line the line at infinity. -/
def inc : Index K → Index K → Prop
  | some (inl (x, y)), some (inl (m, b)) => y + b = x * m
  | some (inl (x, _)), some (inr a) => x = a
  | some (inr a), some (inl (m, _)) => m = a
  | some (inr _), some (inr _) => False
  | none, some (inl _) | some (inl _), none => False
  | _, _ => True

private theorem inc_symm (r c : Index K) : inc r c ↔ inc c r := by
  rcases r with _ | (⟨x, y⟩ | a) <;> rcases c with _ | (⟨m, b⟩ | t) <;>
    simp [inc, add_comm, mul_comm]

private theorem unique_column (r s c d : Index K) (hrs : r ≠ s)
    (hrc : inc r c) (hrd : inc r d) (hsc : inc s c) (hsd : inc s d) : c = d := by
  rcases r with _ | (⟨x, y⟩ | u) <;> rcases s with _ | (⟨z, w⟩ | v) <;>
    rcases c with _ | (⟨m, b⟩ | a) <;> rcases d with _ | (⟨l, f⟩ | t) <;>
    simp [inc] at * <;> grind

def entry (r c : Index K) : ℕ := if inc r c then 1 else 0

def block (R C : Finset (Index K)) : ℕ := ∑ r ∈ R, ∑ c ∈ C, entry r c

private theorem block_symm (R C : Finset (Index K)) : block R C = block C R := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun r _ => by simp only [entry, inc_symm r c]

variable [Fintype K]

omit [Field K] in
theorem size : (univ : Finset (Index K)).card = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  simp [Index, sq]

private theorem regular (r : Index K) : ∑ c, entry r c = Fintype.card K + 1 := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases r with _ | (⟨x, y⟩ | a)
  · simp [entry, inc, add_comm]
  · simp [entry, inc, ← eq_sub_iff_add_eq']
    rw [sum_eq_single x] <;> simp [eq_comm]
    intro b hb
    simp [hb]
  · simp [entry, inc, add_comm]
    rw [sum_eq_single a]
    · simp [add_comm]
    · intro b _ hb
      simp [hb]
    · simp

private theorem strip (R : Finset (Index K)) :
    block R univ = R.card * (Fintype.card K + 1) := by
  simp only [block, regular, sum_const, smul_eq_mul]

private theorem split_block (R C : Finset (Index K)) :
    block (univ \ R) C + block R C = block univ C :=
  sum_sdiff (subset_univ R)

/-- Inclusion-exclusion for arbitrary deletions from the full incidence matrix. -/
theorem complement (R C : Finset (Index K)) :
    block (univ \ R) (univ \ C) + (R.card+C.card)*(Fintype.card K + 1) =
      (Fintype.card K ^ 2 + Fintype.card K + 1)*(Fintype.card K + 1) + block R C := by
  have hr := split_block R (univ \ C)
  rw [block_symm R, block_symm univ] at hr
  have hc := split_block C univ
  have ho := split_block C R
  rw [block_symm C, block_symm univ, strip] at ho
  rw [strip C, strip univ, size] at hc
  rw [add_mul]
  omega

omit [Fintype K] [Field K] in
private theorem reindex {n : ℕ} (S : Finset (Index K)) (e : Fin n ≃ ↥S) (f : Index K → ℕ) :
    ∑ i, f (e i) = ∑ r ∈ S, f r := by
  rw [← sum_attach S f]
  exact e.sum_comp (fun i => f i.val)

omit [Fintype K] in
private theorem as_matrix {n : ℕ} (R C : Finset (Index K)) (hr : R.card = n) (hc : C.card = n) :
    ∃ M : BinaryMatrix n, RectangleFree M ∧ totalOnes M = block R C := by
  let e : Fin n ≃ ↥R := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hr])
  let f : Fin n ≃ ↥C := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hc])
  let M : BinaryMatrix n := fun i j => decide (inc (e i).val (f j).val)
  refine ⟨M, ?_, ?_⟩
  · intro r s hrs c d hcd h
    simp only [M, decide_eq_true_eq] at h
    apply hcd
    apply f.injective
    exact Subtype.ext (unique_column _ _ _ _ (fun h => hrs (e.injective (Subtype.ext h)))
      h.1 h.2.1 h.2.2.1 h.2.2.2)
  · rw [← sum_rowDeg_eq_totalOnes, block, ← reindex R e]
    apply sum_congr rfl
    intro i _
    rw [rowDeg, rowSupport, card_eq_sum_ones, sum_filter, ← reindex C f]
    simp only [M, decide_eq_true_eq, entry]

theorem delete {q t z : ℕ} (hq : Fintype.card K = q) (htq : 2*t ≤ q^2+q+1)
    (R C : Finset (Index K)) (hr : R.card = t) (hc : C.card = t) (hz : block R C = z) :
    ZarankiewiczRectangleFreeLower (q^2+q+1-t) ((q+1)*(q^2+q+1-2*t)+z) := by
  have hR : (univ \ R).card = q^2+q+1-t := by
    rw [card_sdiff_of_subset (subset_univ _), size, hq, hr]
  have hC : (univ \ C).card = q^2+q+1-t := by
    rw [card_sdiff_of_subset (subset_univ _), size, hq, hc]
  obtain ⟨M, hM, he⟩ := as_matrix _ _ hR hC
  refine ⟨M, hM, ?_⟩
  have hu := complement R C
  rw [hq, hr, hc, hz, ← two_mul] at hu
  rw [mul_comm (q+1), Nat.sub_mul]
  have hb := Nat.mul_le_mul_right (q+1) htq
  omega

end

end TruthMines.Results.ZarankiewiczExtremalBounds.PlaneDeletion
