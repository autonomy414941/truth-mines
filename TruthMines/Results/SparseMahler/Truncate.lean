module

public import TruthMines.Results.SparseMahler.Binomials

/-!
# Cutting across an empty interval of exponents

If a sparse polynomial times a short denominator agrees with a short
numerator at sufficiently many initial coefficients, a prefix already
gives exact equality. All coefficients of that prefix are kept unchanged.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)

variable {P : ℤ[X]} {U V R S : ℂ[X]} {k w N : ℕ}

private lemma choose_cut (hk : #P.support ≤ k) (hw : 0 < w) :
    ∃ j ∈ Icc 1 (k+1), ∀ i ∈ P.support, i < j*w ∨ (j+1)*w ≤ i := by
  obtain ⟨j,hj,hmiss⟩ : ∃ j ∈ Icc 1 (k+1), j ∉ P.support.image (· / w) := by
    by_contra! h
    have hsub : Icc 1 (k+1) ⊆ P.support.image (· / w) := fun j hj ↦ h j hj
    have hc := (card_le_card hsub).trans (card_image_le.trans hk)
    simp at hc
  refine ⟨j,hj,fun i hi ↦ ?_⟩
  have hn : i / w ≠ j := fun h ↦ hmiss (mem_image.mpr ⟨i,hi,h⟩)
  rcases hn.lt_or_gt with h | h
  · exact .inl ((Nat.div_lt_iff_lt_mul hw).mp h)
  · exact .inr ((Nat.le_div_iff_mul_le hw).mp h)

private lemma exists_prefix (P : ℤ[X]) (hN : 0 < N) :
    ∃ T : ℤ[X], T.support ⊆ P.support ∧ T.coeff 0 = P.coeff 0 ∧
      T.natDegree < N ∧ (X : ℂ[X])^N ∣ overC P - overC T := by
  let T := ∑ i ∈ range N, monomial i (P.coeff i)
  have he (j : ℕ) : T.coeff j = if j < N then P.coeff j else 0 := by
    simp [T,finsetSum_coeff,coeff_monomial]
  have hs : T.support ⊆ P.support := fun i hi ↦ by
    rw [mem_support_iff, he] at hi
    rw [mem_support_iff]
    split_ifs at hi <;> simp_all
  refine ⟨T,hs,(he 0).trans (ite_eq_left hN),?_,?_⟩
  · have hh : T.natDegree ≤ N-1 := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦
      (he m).trans (ite_eq_right (by omega))
    omega
  · rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, overC, overC, coeff_map, coeff_map, he i, ite_eq_left hi, sub_self]

private lemma short_eq (hr : R.natDegree < N) (hs : S.natDegree < N)
    (hd : X^N ∣ R-S) : R = S := by
  apply sub_eq_zero.mp
  by_contra he
  have h := (natDegree_le_of_dvd hd he).trans (natDegree_sub_le R S)
  rw [natDegree_X_pow] at h
  exact (not_lt_of_ge h) (max_lt hr hs)

theorem truncate (h0 : P.coeff 0 ≠ 0) (hk : #P.support ≤ k) (hw : 0 < w)
    (hu : U.natDegree ≤ w) (hv : V.natDegree ≤ w)
    (hd : (X : ℂ[X])^((k+2)*w) ∣ overC P * U - V) :
    ∃ T : ℤ[X], T.support ⊆ P.support ∧ T.coeff 0 = P.coeff 0 ∧
      T.natDegree ≤ (k+2)*w ∧ overC T * U = V := by
  obtain ⟨j,hj,hgap⟩ := choose_cut hk hw
  obtain ⟨hj1,hjk⟩ := mem_Icc.mp hj
  have hN : 0 < (j+1)*w := by positivity
  obtain ⟨T,hs,he,hdeg,hd'⟩ := exists_prefix P hN
  have ht : T ≠ 0 := fun h ↦ h0 (by rw [← he,h,coeff_zero])
  have hs' := hs (natDegree_mem_support_of_nonzero ht)
  have ht' := (hgap _ hs').resolve_right hdeg.not_ge
  have hle : (j+1)*w ≤ (k+2)*w := Nat.mul_le_mul_right w (by omega)
  refine ⟨T,hs,he,hdeg.le.trans hle,short_eq (N := (j+1)*w) ?_ ?_ ?_⟩
  · have ha : (overC T).natDegree ≤ T.natDegree := natDegree_map_le
    rw [add_mul,one_mul]
    exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_lt_of_le (ha.trans_lt ht') hu)
  · rw [add_mul,one_mul]
    exact hv.trans_lt (lt_add_of_pos_left w (Nat.mul_pos hj1 hw))
  · have h := dvd_sub ((pow_dvd_pow (X : ℂ[X]) hle).trans hd) (dvd_mul_of_dvd_left hd' U)
    rwa [sub_mul, sub_sub_sub_cancel_left] at h

end TruthMines.Results.SparseMahler
