module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourChanges
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2DirectionalPin

/-!
# Conditional poles on the four links of a plaquette

The exterior is fixed. In particular the effective field is allowed to
vanish. The representation by a Wilson pole is pointwise in the exterior.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open WilsonGradient WilsonCorner SU2WilsonBessel DirectionalPin
open scoped RealInnerProductSpace

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

private theorem cyclic (x y : SUN 2) : halfTrace (x*y) = halfTrace (y*x) := by
  change (x.1*y.1).trace.re / 2 = (y.1*x.1).trace.re / 2
  rw [Matrix.trace_mul_comm]

private theorem term_repr (a b c d : SUN 2) :
    halfTrace (a*b*c⁻¹*d⁻¹) = ⟪row ((b*c⁻¹*d⁻¹)⁻¹),row a⟫ ∧
    halfTrace (a*b*c⁻¹*d⁻¹) = ⟪row ((c⁻¹*d⁻¹*a)⁻¹),row b⟫ ∧
    halfTrace (a*b*c⁻¹*d⁻¹) = ⟪row (d⁻¹*a*b),row c⟫ ∧
    halfTrace (a*b*c⁻¹*d⁻¹) = ⟪row (a*b*c⁻¹),row d⟫ := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [row_inner,inv_inv,mul_assoc]
  · rw [row_inner, inv_inv, mul_assoc a b, mul_assoc a, cyclic a]
    simp only [mul_assoc]
  · rw [real_inner_comm, row_inner, cyclic _ d⁻¹]
    simp only [mul_assoc]
  · rw [real_inner_comm,row_inner]

theorem linear_face (hL : ∀ d, 2 ≤ L d) {q : Plaquette4D L} {e : Link4D L}
    (h : touches q e) (U : GaugeConfig 2 L) :
    ∃ z : SUN 2, ∀ x, u q (Function.update U e x) = ⟪row z,row x⟫ := by
  obtain ⟨i,rfl⟩ := h
  have ha (i j : Fin 4) (h : i ≠ j) := (edges_inj hL q).ne h
  let A := U (plaquetteEdge q 0)
  let B := U (plaquetteEdge q 1)
  let C := U (plaquetteEdge q 2)
  let D := U (plaquetteEdge q 3)
  have eq (i : Fin 4) (x : SUN 2) :
      u q (Function.update U (plaquetteEdge q i) x) =
      let v := Function.update U (plaquetteEdge q i) x
      halfTrace (v (plaquetteEdge q 0) * v (plaquetteEdge q 1) *
        (v (plaquetteEdge q 2))⁻¹ * (v (plaquetteEdge q 3))⁻¹) := rfl
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · refine ⟨(B*C⁻¹*D⁻¹)⁻¹,fun x => ?_⟩
    rw [eq]
    simp only [Function.update_self,Function.update_of_ne (ha 1 0 (by decide)),
      Function.update_of_ne (ha 2 0 (by decide)),Function.update_of_ne (ha 3 0 (by decide))]
    exact (term_repr x B C D).1
  · refine ⟨(C⁻¹*D⁻¹*A)⁻¹,fun x => ?_⟩
    rw [eq]
    simp only [Function.update_self,Function.update_of_ne (ha 0 1 (by decide)),
      Function.update_of_ne (ha 2 1 (by decide)),Function.update_of_ne (ha 3 1 (by decide))]
    exact (term_repr A x C D).2.1
  · refine ⟨D⁻¹*A*B,fun x => ?_⟩
    rw [eq]
    simp only [Function.update_self,Function.update_of_ne (ha 0 2 (by decide)),
      Function.update_of_ne (ha 1 2 (by decide)),Function.update_of_ne (ha 3 2 (by decide))]
    exact (term_repr A B x D).2.2.1
  · refine ⟨A*B*C⁻¹,fun x => ?_⟩
    rw [eq]
    simp only [Function.update_self,Function.update_of_ne (ha 0 3 (by decide)),
      Function.update_of_ne (ha 1 3 (by decide)),Function.update_of_ne (ha 2 3 (by decide))]
    exact (term_repr A B C x).2.2.2

theorem field_row (hL : ∀ d, 2 ≤ L d) (p : Plaquette4D L) (U : GaugeConfig 2 L)
    (i : Fin 4) : ∃ M : Row, ‖M‖ ≤ 5 ∧ ∀ x, field p U i x = ⟪M,row x⟫ := by
  let e := plaquetteEdge p i
  let S := otherFaces p e
  have h (q : Plaquette4D L) :
      ∃ z : SUN 2, q ∈ S → ∀ x, u q (Function.update U e x) = ⟪row z,row x⟫ := by
    by_cases hq : q ∈ S
    · obtain ⟨z,hz⟩ := linear_face hL (mem_otherFaces.mp hq).2 U
      exact ⟨z,fun _ => hz⟩
    · exact ⟨1,fun h' => (hq h').elim⟩
  choose a ha using h
  refine ⟨∑ q ∈ S, row (a q),?_,fun x => ?_⟩
  · have hc : S.card ≤ 5 := card_otherFaces ⟨i,rfl⟩
    apply (norm_sum_le _ _).trans
    simp only [norm_row,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
  · rw [sum_inner]
    exact Finset.sum_congr rfl fun q hq => ha q hq x

theorem field_pole (hL : ∀ d, 2 ≤ L d) {b : ℝ} (hb : 0 ≤ b)
    (p : Plaquette4D L) (U : GaugeConfig 2 L) (i : Fin 4) :
    ∃ r : ℝ, ∃ a : SUN 2, 0 ≤ r ∧ r ≤ 5*b ∧
      ∀ x, b * field p U i x = r * halfTrace (x*a⁻¹) := by
  obtain ⟨M,hm,he⟩ := field_row hL p U i
  by_cases h : M = 0
  · refine ⟨0,1,le_rfl,by positivity,fun x => ?_⟩
    simp [he,h]
  have hn := norm_pos_iff.mpr h
  obtain ⟨a,ha⟩ := row_surj (‖M‖⁻¹ • M)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
  refine ⟨‖M‖*b,a,mul_nonneg hn.le hb,mul_le_mul_of_nonneg_right hm hb,fun x => ?_⟩
  rw [he,← row_inner,ha,real_inner_smul_left]
  field_simp

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
