module

public import TruthMines.Results.EFunctions.Holonomic

/-! # Extracting a scalar equation from a finite differential space -/

public section
noncomputable section

namespace TruthMines.EFunctions

open Module Finset PowerSeries

lemma holonomic_of_dependent {f : Series} {d : ℕ}
    (h : ¬ LinearIndependent Poly (fun i : Fin d => derivative^[i.val] f)) :
    Holonomic f := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨p,hp,j,hj⟩ := h
  let q (i : ℕ) := if hi : i < d then p ⟨i,hi⟩ else 0
  let u (i : ℕ) := q i • derivative^[i] f
  have he : ∑ i ∈ range d, u i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [u,q] using hp
  let s := (range d).filter fun i => q i ≠ 0
  have hm : j.val ∈ s := mem_filter.mpr ⟨mem_range.mpr j.isLt,by simpa [q] using hj⟩
  obtain ⟨n,hn,hN⟩ := s.exists_max_image id ⟨_,hm⟩
  obtain ⟨hd,hq⟩ := mem_filter.mp hn
  have hz : ∑ i ∈ range (n+1), u i = 0 := by
    refine Eq.trans (sum_subset (range_mono (mem_range.mp hd)) ?_) he
    intro i hi hi'
    have h₀ : q i = 0 := by
      by_contra hn'
      exact hi' (mem_range.mpr (Nat.lt_succ_of_le (hN i (mem_filter.mpr ⟨hi,hn'⟩))))
    simp [u,h₀]
  rw [sum_range_succ,← Fin.sum_univ_eq_sum_range] at hz
  refine ⟨n,q n,fun i => -q i.val,hq,?_⟩
  simp_rw [neg_smul,sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right hz

lemma holonomic_of_stable {W : Submodule Poly Series} [Module.Finite Poly W]
    (hd : ∀ y ∈ W, derivative y ∈ rationalSpan W) {x : Series} (hx : x ∈ W) :
    Holonomic x := by
  have he (k : ℕ) : derivative^[k] x ∈ rationalSpan W := by
    induction k with
    | zero => exact le_rationalSpan hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact diff_rationalSpan hd ih
  apply holonomic_of_dependent (d := finrank Poly W + 1)
  intro hi
  have h := card_le_span hi (fun i => he i.val)
  rw [Fintype.card_fin] at h
  omega

end TruthMines.EFunctions
