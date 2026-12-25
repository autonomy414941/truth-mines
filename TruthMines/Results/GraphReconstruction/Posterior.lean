module

public import TruthMines.Results.GraphReconstruction.Projection
public import Mathlib.Data.Fintype.BigOperators

/-!
# List size from matching projections

There is one sample for each pair of a candidate and a labelling. A view
matched to the report must map to a labelling of the report giving the
same string. For each candidate separately, matches at a fixed deletion
position must use distinct labellings. At any one report labelling the
fractions of samples in the fibre attributable to each candidate sum to
at most one. This remains true for strings outside the support.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction.Projection

variable {ι P I J : Type*} [Fintype ι] [Fintype P]
  (X : ι × P → I → Prop)

private def labels (A : Finset I) (K : I → Prop) (i : ι) : Finset P :=
  univ.filter fun p => view X A (i, p) = K

omit [Fintype ι] in
private theorem mem_labels {A : Finset I} {K : I → Prop} {i : ι} {p : P} :
    p ∈ labels X A K i ↔ view X A (i, p) = K := by
  simp [labels]

/-- Fraction of the samples giving string K that come from candidate i. -/
private def share (A : Finset I) (K : I → Prop) (i : ι) : ℝ :=
  ((labels X A K i).card : ℝ) /
    (univ.filter fun x => view X A x = K).card

private theorem share_sum (A : Finset I) (K : I → Prop) :
    (∑ i, share X A K i) ≤ 1 := by
  have he : (∑ i : ι, (univ.filter fun p => view X A (i, p) = K).card) =
      (univ.filter fun x => view X A x = K).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  unfold share labels
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, he]
  generalize ((univ.filter fun x => view X A x = K).card : ℝ) = a
  by_cases ha : a = 0
  · simp [ha]
  · rw [mul_inv_cancel₀ ha]

private theorem matched_sum (A : Finset I) (good : ι × P → Prop)
    (report : P → I → Prop) (lift : ι → P → P)
    (hinj : ∀ i, Set.InjOn (lift i) {p | good (i, p)})
    (hmatch : ∀ i p, good (i, p) → view X A (i, p) = report (lift i p)) :
    (∑ x : ι × P, if good x then share X A (view X A x) x.1 else 0) ≤
      (Fintype.card P : ℝ) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ q, share X A (report q) i := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      refine sum_le_sum_of_injOn (lift i) ?_ (subset_univ _) ?_ ?_
      · exact fun _ hp _ hq => hinj i (mem_filter.mp hp).2 (mem_filter.mp hq).2
      · intro p hp
        rw [hmatch i p (mem_filter.mp hp).2]
      · intro q _ _
        unfold share
        positivity
    _ ≤ ∑ _ : P, (1 : ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun q _ => share_sum X A (report q)
    _ = _ := by simp

variable [Fintype I]

private theorem full_le (sep : ∀ x y, X x = X y → x.1 = y.1) (A : Finset I) (x : ι × P) :
    (cell X univ x).card ≤ (labels X A (view X A x) x.1).card := by
  have same_index (y : ι × P) (hy : y ∈ cell X univ x) : y.1 = x.1 := by
    apply sep
    funext a
    simpa only [view, mem_univ, true_and] using congrFun ((mem_cell X).mp hy) a
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro y hy
    apply (mem_labels X).mpr
    rw [← same_index y hy, Prod.mk.eta]
    exact (mem_cell X).mp (cell_antitone X (subset_univ _) x hy)
  · intro y hy z hz h
    exact Prod.ext ((same_index y hy).trans (same_index z hz).symm) h

/-- Linearize the negative logarithm at the suggested average share
1/r. A smaller full fibre only increases the information loss. -/
private theorem share_loss (sep : ∀ x y, X x = X y → x.1 = y.1)
    {r : ℝ} (hr : 0 < r) (A : Finset I) (x : ι × P) :
    Real.log r + 1 - r * share X A (view X A x) x.1 ≤
      Real.log (cell X A x).card - Real.log (cell X univ x).card := by
  have hd : (0 : ℝ) < (cell X univ x).card := by exact_mod_cast cell_pos X univ x
  have hm : (0 : ℝ) < (cell X A x).card := by exact_mod_cast cell_pos X A x
  have he : ((cell X univ x).card : ℝ) / (cell X A x).card ≤ share X A (view X A x) x.1 := by
    unfold share
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (full_le X sep A x)) hm.le
  have hl := Real.log_le_sub_one_of_pos (mul_pos hr (div_pos hd hm))
  rw [Real.log_mul hr.ne' (div_pos hd hm).ne', Real.log_div hd.ne' hm.ne'] at hl
  linarith [mul_le_mul_of_nonneg_left he hr.le]

variable [Fintype J] (D : J → Finset I) (good : J → ι × P → Prop)
  (report : J → P → I → Prop) (lift : J → ι → P → P)

private theorem loss_lower (sep : ∀ x y, X x = X y → x.1 = y.1)
    {t : ℕ} (ht : ∀ x, (univ.filter fun j => good j x).card = t)
    (hinj : ∀ j i, Set.InjOn (lift j i) {p | good j (i, p)})
    (hmatch : ∀ j i p, good j (i, p) → view X (D j) (i, p) = report j (lift j i p))
    {r : ℝ} (hr : 0 < r) :
    (Fintype.card (ι × P) : ℝ) * (t * (Real.log r + 1)) -
        r * (Fintype.card J * (Fintype.card P : ℝ)) ≤
      ∑ j, ∑ x, (Real.log (cell X (D j) x).card - Real.log (cell X univ x).card) := by
  let a (j : J) (x : ι × P) : ℝ := if good j x then Real.log r + 1 else 0
  let b (j : J) (x : ι × P) : ℝ :=
    if good j x then share X (D j) (view X (D j) x) x.1 else 0
  have ha : (∑ j, ∑ x, a j x) = (Fintype.card (ι × P) : ℝ) * (t * (Real.log r + 1)) := by
    rw [sum_comm]
    simp only [a, ← sum_filter, sum_const, nsmul_eq_mul, ht, card_univ]
  have hb : (∑ j, ∑ x, b j x) ≤ Fintype.card J * (Fintype.card P : ℝ) := by
    refine le_trans (sum_le_sum (fun j _ =>
      matched_sum X (D j) (good j) (report j) (lift j) (hinj j) (hmatch j))) ?_
    simp
  rw [← ha]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hb hr.le) _).trans ?_
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
  by_cases hx : good j x
  · simpa only [a, b, hx, ite_true] using share_loss X sep hr (D j) x
  · simpa [a, b, hx] using sub_nonneg.mpr (log_cell_antitone X (subset_univ (D j)) x)

/-- A family of candidates giving different full strings, with t
observations each matching a common report up to relabelling. -/
theorem list_log [Nonempty ι] [Nonempty P] [Nonempty J]
    (sep : ∀ x y, X x = X y → x.1 = y.1)
    (hD : ∀ i, (univ.filter fun j => i ∉ D j).card ≤ 2)
    {t : ℕ} (ht₀ : 0 < t) (ht : ∀ x, (univ.filter fun j => good j x).card = t)
    (hinj : ∀ j i, Set.InjOn (lift j i) {p | good j (i, p)})
    (hmatch : ∀ j i p, good j (i, p) → view X (D j) (i, p) = report j (lift j i p)) :
    t * Real.log (Fintype.card ι * (t : ℝ) / Fintype.card J) ≤
      2 * Real.log (Fintype.card ι * (Fintype.card P : ℝ)) := by
  let r : ℝ := Fintype.card ι * (t : ℝ) / Fintype.card J
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have hr : 0 < r := div_pos (mul_pos hm (by exact_mod_cast ht₀)) hn
  have h := (loss_lower X D good report lift sep ht hinj hmatch hr).trans
    (information_loss X D hD)
  rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc r, show r * Fintype.card J =
    Fintype.card ι * (t : ℝ) from div_mul_cancel₀ _ hn.ne'] at h
  apply le_of_mul_le_mul_left _ (mul_pos hm hp)
  change _ * (t * Real.log r) ≤ _
  linarith

end TruthMines.Results.GraphReconstruction.Projection
