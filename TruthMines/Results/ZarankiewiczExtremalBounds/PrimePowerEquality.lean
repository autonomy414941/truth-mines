module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.IsPrimePow
public import TruthMines.Results.ZarankiewiczExtremalBounds.BelowPlane

/-!
# Exact Zarankiewicz numbers four below a projective plane

We give coordinates for the matching construction of Dybizbański, Dzido
and Radziszowski (Theorem 2 of arXiv:1303.5475). Omit one incident point
and line at infinity. The remaining matrix is indexed on each side by
`(K × K) ⊕ K`. Three more deletions per side remove a total of `6q - 2`
incidences, counting the five incidences common to the deletions only once.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset Sum

namespace PlaneDeletion

noncomputable section

open scoped Classical

variable {K : Type} [Field K]

private abbrev Index (K : Type) := (K × K) ⊕ K

private def inc : Index K → Index K → Prop
  | inl (x, y), inl (m, b) => y + b = x * m
  | inl (x, _), inr a => x = a
  | inr a, inl (m, _) => m = a
  | inr _, inr _ => False

private theorem inc_symm (r c : Index K) : inc r c ↔ inc c r := by
  rcases r with ⟨x, y⟩ | a <;> rcases c with ⟨m, b⟩ | t <;> simp [inc, add_comm, mul_comm]

private theorem unique_column (r s c d : Index K) (hrs : r ≠ s)
    (hrc : inc r c) (hrd : inc r d) (hsc : inc s c) (hsd : inc s d) : c = d := by
  rcases r with ⟨x, y⟩ | u <;> rcases s with ⟨z, w⟩ | v <;>
    rcases c with ⟨m, b⟩ | a <;> rcases d with ⟨l, f⟩ | t <;>
    simp [inc] at * <;> grind

private def entry (r c : Index K) : ℕ := if inc r c then 1 else 0

private def block (R C : Finset (Index K)) : ℕ := ∑ r ∈ R, ∑ c ∈ C, entry r c

private theorem block_symm (R C : Finset (Index K)) : block R C = block C R := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun r _ => by simp only [entry, inc_symm r c]

variable [Fintype K]

private theorem ordinary (x y : K) :
    ∑ c, entry (inl (x, y)) c = Fintype.card K + 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [entry, inc, ← eq_sub_iff_add_eq']
  rw [sum_eq_single x] <;> simp [eq_comm]
  intro b hb; simp [hb]

private theorem ideal (a : K) :
    ∑ c, entry (inr a) c = Fintype.card K := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [entry, inc]
  rw [sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

private theorem whole :
    block (K := K) univ univ = Fintype.card K ^ 3 + 2 * Fintype.card K ^ 2 := by
  rw [block, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [ordinary, ideal, -Fintype.sum_sum_type]
  ring

private def rows (K : Type) [Field K] : Finset (Index K) :=
  {inl (0, 0), inr 0, inr 1}

private def cols (K : Type) [Field K] : Finset (Index K) :=
  {inl (0, 0), inl (1, 0), inr 0}

private theorem removed_rows : block (rows K) univ = 3 * Fintype.card K + 1 := by
  simp [block, rows, ordinary, ideal, -Fintype.sum_sum_type]
  ring

private theorem removed_cols : block (cols K) univ = 3 * Fintype.card K + 2 := by
  simp [block, cols, ordinary, ideal, -Fintype.sum_sum_type]
  ring

omit [Fintype K] in
private theorem overlap : block (rows K) (cols K) = 5 := by
  simp [block, rows, cols, entry, inc]

private theorem split_block (R C : Finset (Index K)) :
    block (univ \ R) C + block R C = block univ C :=
  sum_sdiff (subset_univ R)

private theorem remaining :
    block (univ \ rows K) (univ \ cols K) + 6 * Fintype.card K =
      Fintype.card K ^ 3 + 2 * Fintype.card K ^ 2 + 2 := by
  have hr := split_block (rows K) (univ \ cols K)
  rw [block_symm (rows K), block_symm univ] at hr
  have hc := split_block (cols K) univ
  have ho := split_block (cols K) (rows K)
  rw [block_symm (cols K), block_symm univ, overlap, removed_rows] at ho
  rw [whole, removed_cols] at hc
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

theorem lower (K : Type) [Field K] [Fintype K] :
    let q := Fintype.card K
    ZarankiewiczRectangleFreeLower (q^2+q-3) (q^3+2*q^2-6*q+2) := by
  intro q
  have hr : (univ \ rows K).card = q^2+q-3 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [q, rows, Index, sq]
  have hc : (univ \ cols K).card = q^2+q-3 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [q, cols, Index, sq]
  obtain ⟨M, hM, ht⟩ := as_matrix _ _ hr hc
  refine ⟨M, hM, ?_⟩
  rw [ht]
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hbound : 6*q ≤ q^3+2*q^2 := by nlinarith [Nat.mul_le_mul_right (q^2) hq]
  have hh := remaining (K := K)
  unfold q at *
  omega

end

end PlaneDeletion

/-- Dybizbański–Dzido–Radziszowski, Conjecture 5. The same number is a
realized weight and an upper bound for all rectangle-free square matrices. -/
theorem zarankiewicz_4_below_plane_exact {q : ℕ} (hq : IsPrimePow q) :
    ZarankiewiczRectangleFreeLower (q^2+q-3) (q^3+2*q^2-6*q+2) ∧
    ZarankiewiczRectangleFreeUpper (q^2+q-3) (q^3+2*q^2-6*q+2) := by
  refine ⟨?_, zarankiewicz_4_below_plane q hq.one_lt⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let := Fintype.ofFinite (GaloisField p k)
  have hc : Fintype.card (GaloisField p k) = p^k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  simpa only [hc] using PlaneDeletion.lower (GaloisField p k)

end TruthMines.Results.ZarankiewiczExtremalBounds
