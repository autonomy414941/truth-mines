module

public import TruthMines.Results.SparseMahler.TorsionPattern
public import TruthMines.Results.SparseMahler.SignedPolygons

/-!
# A bounded signed expansion for all the cyclotomic roots

The weight of the expansion depends only on the number of terms.
Each of the at most k² tests costs a factor of three. Within a fixed
pattern there is only one further order to select, bounded by k factorial.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset
open scoped Classical

variable {k B : ℕ} {P : ℤ[X]}

private lemma signed_marks (k : ℕ) (D : Finset ℕ) (f : Finset ℕ → ℂ → ℤ)
    (hf : ∀ E ⊆ D, Signed (f E) B) :
    Signed (fun z ↦ f (marks D k z) z) (3 ^ #D * B) := by
  induction D using Finset.induction_on generalizing f with
  | empty => simpa [marks] using hf ∅ (empty_subset _)
  | @insert d D hd ih =>
    have h1 := ih (fun E ↦ f (insert d E)) fun _ h ↦ hf _ (insert_subset_insert d h)
    have h2 := ih f fun _ h ↦ hf _ (h.trans (subset_insert _ _))
    have h3 := h1.choose h2 (period k*d)
    rw [card_insert_of_notMem hd, pow_succ', mul_assoc]
    convert! h3 using 1
    funext z
    by_cases h : z ^ (period k*d) = 1 <;> simp [marks, filter_insert, h]

private def profile (P : ℤ[X]) (k : ℕ) (E : Finset ℕ) (z : ℂ) : ℤ :=
  if E = ∅ then 0 else
    ∑ h ∈ Icc 1 (period k), if orderOf (z ^ stepSize E) = h then cellValue P k E h else 0

private lemma signed_profile (hp : P ≠ 0) (hk : #P.support ≤ k) (E : Finset ℕ)
    (hs : E ⊆ gaps P.support) :
    Signed (profile P k E) (period k * (period k * k)) := by
  by_cases he : E = ∅
  · unfold profile
    simp only [he, ↓reduceIte]
    exact Signed.zero _
  have hl := stepSize_pos (nonempty_iff_ne_empty.mpr he) hs
  have hh (h : ℕ) (hm : h ∈ Icc 1 (period k)) :
      Signed (fun z ↦ if orderOf (z ^ stepSize E) = h then cellValue P k E h else 0)
        (period k * k) :=
    (signed_order hl (mem_Icc.mp hm).1 _).mono
      (Nat.mul_le_mul (mem_Icc.mp hm).2 (cellValue_bound hp hk E h))
  unfold profile
  simp only [he, ↓reduceIte]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
    Signed.sum_le (Icc 1 (period k)) _ hh

private lemma profile_eq (hp : P ≠ 0) (hk : #P.support ≤ k) (z : ℂ) :
    profile P k (marks (gaps P.support) k z) z = torsionCount P z := by
  let E := marks (gaps P.support) k z
  change profile P k E z = _
  unfold profile
  split_ifs with he
  · exact (no_cells hp hk he).symm
  have hl := stepSize_pos (nonempty_iff_ne_empty.mpr he) (show E ⊆ gaps P.support from
    filter_subset _ _)
  have hd : orderOf (z ^ stepSize E) ∣ period k := order_step_dvd rfl
  have hz : IsOfFinOrder z := IsOfFinOrder.of_pow
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,period_pos k,orderOf_dvd_iff_pow_eq_one.mp hd⟩) hl.ne'
  have hm : orderOf (z ^ stepSize E) ∈ Icc 1 (period k) :=
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (period_pos k), Nat.le_of_dvd (period_pos k) hd⟩
  rw [sum_eq_single_of_mem _ hm]
  · rw [ite_eq_left rfl]
    exact cellValue_eq hp hk ⟨hz,rfl,rfl⟩
  · exact fun h _ hne ↦ ite_eq_right (Ne.symm hne)

/-- An upper bound for the sum of absolute coefficients in the expansion. -/
def polygonBudget (k : ℕ) := 3 ^ (k^2) * (period k * (period k * k))

lemma budget_pos (hk : 0 < k) : 0 < polygonBudget k :=
  Nat.mul_pos (by positivity) (Nat.mul_pos (period_pos k) (Nat.mul_pos (period_pos k) hk))

theorem torsion_expansion (hp : P ≠ 0) (hk : #P.support ≤ k) :
    Signed (torsionCount P) (polygonBudget k) := by
  rw [← funext (profile_eq hp hk)]
  apply (signed_marks k _ (profile P k) (signed_profile hp hk)).mono
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3)
    ((gaps_card P.support).trans (Nat.pow_le_pow_left hk _)))

end TruthMines.Results.SparseMahler
