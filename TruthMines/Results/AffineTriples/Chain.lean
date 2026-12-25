module

public import TruthMines.Results.AffineTriples.Count
public import TruthMines.Results.AffineTriples.Kernel

/-! # Ordered chains and a discrete three-length bound -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

/-- Remove the least first endpoint and greatest last endpoint. On the
removed boundary the value of 2x+z determines both endpoints. -/
private theorem peel (A B C : ISet) (d : ℤ)
    (ha : A.Nonempty) (hc : C.Nonempty) :
    hits A B C d ≤ wt B + hits (A.erase (A.min' ha)) B (C.erase (C.max' hc)) d := by
  let a := A.min' ha
  let c := C.max' hc
  let S := triples A B C d
  let U := triples (A.erase a) B (C.erase c) d
  have sub : U ⊆ S := by
    rintro ⟨x,y,z⟩ h
    simp only [U,S,mem_triples,mem_erase] at h ⊢
    tauto
  have bd {x y z : ℤ} (h : (x,y,z) ∈ S \ U) :
      a ≤ x ∧ z ≤ c ∧ (x = a ∨ z = c) ∧ 2*x+z = 3*y+d := by
    simp only [U,S,mem_sdiff,mem_triples,mem_erase] at h
    exact ⟨min'_le _ _ h.1.1, le_max' _ _ h.1.2.2.1, by tauto, h.1.2.2.2⟩
  have hcard : (S \ U).card ≤ B.card := by
    apply card_le_card_of_injOn (fun p => p.2.1)
    · rintro ⟨x,y,z⟩ h
      exact (mem_triples.mp (mem_sdiff.mp h).1).2.1
    · rintro ⟨x,y,z⟩ h ⟨r,s,t⟩ k he
      have h₁ := bd h
      have h₂ := bd k
      change y = s at he
      simp only [Prod.mk.injEq]
      omega
  change (S.card : ℝ) ≤ (B.card : ℝ) + (U.card : ℝ)
  rw [← Nat.cast_add, Nat.cast_le]
  have := card_sdiff_add_card_eq_card sub
  omega

/-- Each of k successive chains contributes at most the middle cardinality.
The remaining rectangle contributes at most its area. -/
theorem chain_bound (A B C : ISet) (d : ℤ) (k : ℕ)
    (ha : k ≤ A.card) (hc : k ≤ C.card) :
    hits A B C d ≤ (k : ℝ) * wt B + (wt A - k) * (wt C - k) := by
  induction k generalizing A C with
  | zero => simpa using cap_ends A B C d
  | succ k ih =>
    have h₁ := card_pos.mp (by omega : 0 < A.card)
    have h₂ := card_pos.mp (by omega : 0 < C.card)
    have ea := card_erase_of_mem (min'_mem A h₁)
    have ec := card_erase_of_mem (max'_mem C h₂)
    have h := ih (A.erase (A.min' h₁)) (C.erase (C.max' h₂)) (by omega) (by omega)
    refine (peel A B C d h₁ h₂).trans ((add_le_add le_rfl h).trans (le_of_eq ?_))
    unfold wt
    rw [ea, ec, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

private theorem central_bound (A B C : ISet) (d : ℤ)
    (ha : wt A ≤ wt B + wt C) (hb : wt B ≤ wt A + wt C) (hc : wt C ≤ wt A + wt B) :
    hits A B C d ≤ phi (wt A) (wt B) (wt C) + 1/4 := by
  let k := (A.card + C.card - B.card) / 2
  have na : A.card ≤ B.card + C.card := by unfold wt at ha; exact_mod_cast ha
  have nb : B.card ≤ A.card + C.card := by unfold wt at hb; exact_mod_cast hb
  have nc : C.card ≤ A.card + B.card := by unfold wt at hc; exact_mod_cast hc
  have hp := chain_bound A B C d k (by unfold k; omega) (by unfold k; omega)
  have hlo : (2:ℝ)*k + wt B ≤ wt A + wt C := by
    unfold wt
    exact_mod_cast (show 2*k+B.card ≤ A.card+C.card by unfold k; omega)
  have hhi : wt A + wt C ≤ (2:ℝ)*k + wt B + 1 := by
    unfold wt
    exact_mod_cast (show A.card+C.card ≤ 2*k+B.card+1 by unfold k; omega)
  unfold phi
  rw [max_eq_right (by linarith only [ha] : wt A - wt B - wt C ≤ 0),
    max_eq_right (by linarith only [hb] : wt B - wt A - wt C ≤ 0),
    max_eq_right (by linarith only [hc] : wt C - wt A - wt B ≤ 0)]
  linarith only [hp, mul_nonneg (sub_nonneg.mpr hhi)
    (show 0 ≤ wt A + wt C - (2:ℝ)*k - wt B + 1 by linarith only [hlo])]

/-- At most one quarter of a solution is lost in passing to the area. -/
theorem discrete (A B C : ISet) (d : ℤ) :
    hits A B C d ≤ phi (wt A) (wt B) (wt C) + 1/4 := by
  rcases le_total (wt A) (wt B + wt C) with ha | ha
  · rcases le_total (wt B) (wt A + wt C) with hb | hb
    · rcases le_total (wt C) (wt A + wt B) with hc | hc
      · exact central_bound A B C d ha hb hc
      rw [phiFacts.swap23]
      rw [PhiKernel.phi_abs _ _ (wt_nonneg C), max_eq_right (sub_nonpos.mpr hc)]
      linarith only [cap_first A B C d, sq_nonneg (max (|wt A - wt B| - wt C) 0)]
    rw [PhiKernel.phi_abs _ _ (wt_nonneg B), max_eq_right (sub_nonpos.mpr hb)]
    linarith only [cap_ends A B C d, sq_nonneg (max (|wt A - wt C| - wt B) 0)]
  rw [phiFacts.swap12, PhiKernel.phi_abs _ _ (wt_nonneg A), max_eq_right (sub_nonpos.mpr ha)]
  linarith only [cap_last A B C d, sq_nonneg (max (|wt B - wt C| - wt A) 0)]

theorem priced (A B C : ISet) (d : ℤ) {r : ℝ} (hr : 0 ≤ r) (ha : r ≤ wt A) (hc : r ≤ wt C) :
    hits A B C d ≤ r * wt B + (wt A - r) * (wt C - r) + 1/4 := by
  have h := phiFacts.price (wt_nonneg A) (wt_nonneg B) (wt_nonneg C) hr
  rw [max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hc)] at h
  exact (discrete A B C d).trans (add_le_add h le_rfl)

end TruthMines.Results.AffineTriples
