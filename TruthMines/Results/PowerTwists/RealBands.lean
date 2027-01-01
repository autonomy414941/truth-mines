module

public import TruthMines.Results.PowerTwists.Representation
public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormDirections

/-!
# Finite slopes for a form with no zero at infinity

A fixed denominator gives a union of bands in the numerator. The general
direction bound also allows a vertical direction. In that case the
leading coefficient forces a large value, so slope zero suffices.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

variable {F : ℤ[X]} {p : Point}

private lemma vertical_bound (hr : 0 < F.natDegree) {C K : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hc : ht p^F.natDegree ≤ C * max (magnitude F p : ℝ) (|(p.2:ℝ)|^F.natDegree))
    (hp : 0 < ht p)
    (he : |(p.2:ℝ)| * ht p^F.natDegree ≤ K * magnitude F p * ht p) :
    |(p.1:ℝ)| * ht p^F.natDegree ≤ C * (K+1) * magnitude F p * ht p := by
  have hb : |(p.2:ℝ)| ≤ ht p := le_max_right ..
  have hg := pow_le_of_le_one (div_nonneg (abs_nonneg _) hp.le)
    ((div_le_one hp).mpr hb) hr.ne'
  rw [div_pow,div_le_div_iff₀ (by positivity) hp] at hg
  have hu : max (magnitude F p : ℝ) (|(p.2:ℝ)|^F.natDegree) * ht p ≤
      (K+1) * magnitude F p * ht p := by
    rw [max_mul_of_nonneg _ _ hp.le,max_le_iff]
    constructor
    · gcongr
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact (hg.trans he).trans (by gcongr; linarith)
  rw [mul_comm |(p.1:ℝ)|]
  apply (mul_le_mul hc (show |(p.1:ℝ)| ≤ ht p from le_max_left ..)
    (abs_nonneg _) (by positivity)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu hC.le).trans_eq (by ring)

theorem real_bands (hf : Simple F) (hr : 0 < F.natDegree) :
    ∃ (S : Finset ℝ) (L : ℝ), 1 ≤ L ∧ ∀ p : Point, prim p →
      ∃ t ∈ S, |(p.1:ℝ)-t*p.2| * ht p^F.natDegree ≤ L * magnitude F p * ht p := by
  obtain ⟨S,K,hK,h⟩ := directions hf le_rfl (Nat.le_succ _) hr
  obtain ⟨C,hC,hc⟩ := form_lower hr (one_ne_zero : (1:ℤ) ≠ 0)
  have hk : 0 < C*(K+1) := by positivity
  refine ⟨S.image (fun r => r.getD 0),K+C*(K+1)+1,by linarith,?_⟩
  intro p hprim
  have hp := zero_lt_one.trans_le (ht_one hprim)
  obtain ⟨r,hr',he⟩ := h _ (unit_pt hp)
  rw [transverse_scale,poly_scale,poly_real,abs_mul,abs_inv,abs_of_pos hp,abs_mul,
    abs_pow,abs_inv,abs_of_pos hp,inv_pow] at he
  have hu : |transverse r (realPt p)| * ht p^F.natDegree ≤ K * magnitude F p * ht p := by
    rw [magnitude,Nat.cast_natAbs,Int.cast_abs]
    field_simp at he
    linarith only [he]
  refine ⟨_,mem_image_of_mem (fun r : Direction => r.getD 0) hr',?_⟩
  cases r with
  | none =>
    have hv := hc p hp
    rw [Int.cast_one,one_mul,abs_pow,← Int.cast_abs,← Nat.cast_natAbs] at hv
    simp only [Option.getD,zero_mul,sub_zero]
    apply (vertical_bound hr hC hK hv hp hu).trans
    gcongr
    linarith
  | some t =>
    apply hu.trans
    gcongr
    linarith

end PowerTwists
