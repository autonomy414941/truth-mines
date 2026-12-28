module

public import TruthMines.Results.SpherePackingArc.PengWu.Low
public import TruthMines.Results.SpherePackingArc.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open SpherePackingPW

namespace SpherePackingArc

/-- Translate the exact positive-measure alternative into the published
crossing-pair type. In particular this checks the normalization at a supremum. -/
theorem pw_gap (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, ∀ k : ℕ, 0 < k → K ≤ k → ¬attainable k (2/Real.pi + c) := by
  obtain ⟨K,_,exclude⟩ := no_normalized_crossing_pair_above_pCrit hc
  refine ⟨K, ?_⟩
  rintro k hk hK ⟨μ,ν,hμ,hμs,hνs,hi,he,hL⟩
  apply (exclude hK le_rfl).false
  refine {
    μ := μ, ν := ν
    hm := Nat.cast_pos.mpr hk
    hq := add_pos pCrit_pos hc
    hμ_ne := hμ, hμ_supp := hμs, hν_supp := hνs
    hμ_int := fun t ht => (hi t ht).1
    hν_int := fun t ht => (hi t ht).2
    hcross := ?_
    hnorm := ?_ }
  · intro t ht
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, one_div, ← inv_pow]
    exact he t ht
  · have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
    simp_rw [Real.rpow_natCast]
    refine IsLUB.ciSup_eq ?_
    rw [← Set.range_domRestrict] at hL
    exact hL

open Complex in
private lemma edge_eq (y : ℝ) (hy : y ≠ 0) :
    Z (1 + (y : ℂ)*I) = rightEdge y := by
  rw [Z_right, A_edge, ite_eq_right hy, T, div_mul_eq_mul_div]
  unfold rightEdge
  push_cast
  have hne : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp

/-- The same positive displacement works at both ends of the high arc. -/
theorem displaced :
    ∃ b > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ b → ∀ y ∈ highArc,
      Z (((1+ε : ℝ) : ℂ) - (y:ℂ)*Complex.I) ∈ window := by
  let f (p : ℝ × ℝ) := ((1+p.1 : ℝ) : ℂ) - (p.2:ℂ)*Complex.I
  let W := {p : ℝ × ℝ | f p ∈ U_strip ∧ Z (f p) ∈ window}
  have ho : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro p hp
    have hf : ContinuousAt f p := by unfold f; fun_prop
    have hg := Z_differentiableOn.continuousOn.continuousAt
      (isOpen_U_strip.mem_nhds hp.1)
    exact inter_mem (hf (isOpen_U_strip.mem_nhds hp.1))
      ((hg.comp hf) (isOpen_window.mem_nhds hp.2))
  have hc : IsCompact highArc := by
    have he : highArc = Icc (-259) 259 ∩ {y : ℝ | 257 ≤ |y|} := by
      ext y
      simp only [highArc, mem_ofPred_eq, mem_inter_iff, mem_Icc, abs_le, and_comm]
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hi : ({0} : Set ℝ) ×ˢ highArc ⊆ W := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = 0 at hx
    subst x
    change y ∈ highArc at hy
    refine ⟨by norm_num [U_strip, f], ?_⟩
    have hh : 257 ≤ |-y| := by rw [abs_neg]; exact hy.1
    have hh' : |-y| ≤ 259 := by rw [abs_neg]; exact hy.2
    have hne : -y ≠ 0 := abs_pos.mp (by linarith)
    have h0 : f (0,y) = 1 + ((-y : ℝ):ℂ) * Complex.I := by simp [f, sub_eq_add_neg]
    rw [h0, edge_eq _ hne]
    exact rightEdge_mem hh hh'
  obtain ⟨u,v,hu,_,hu0,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hc ho hi
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hu0 rfl))
  refine ⟨r/2, half_pos hr, ?_⟩
  intro ε hε hε' y hy
  have hmem : ε ∈ u := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    linarith)
  exact (hsub (show (ε,y) ∈ u ×ˢ v from ⟨hmem,hv hy⟩)).2

end SpherePackingArc
