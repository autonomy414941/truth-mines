module

public import TruthMines.Results.FewDistances.ThreeDistance64.HexAxialProjection
public import TruthMines.Results.FewDistances.ThreeDistance64.HexSideVariation

/-! # Normalize real chord directions without losing turn or norm gap signs -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

theorem planarHexGauge_pos_of_ne_zero {p : ℝ × ℝ} (h : p≠0) : 0<planarHexGauge p := by
  by_cases hy : p.2=0
  · have hx : p.1≠0 := fun he => h (Prod.ext he hy)
    have hp : 0<(|p.1|+|p.2|)/2 := by
      rw [hy,abs_zero,add_zero]
      exact div_pos (abs_pos.mpr hx) (by norm_num)
    exact hp.trans_le (le_max_right _ _)
  · exact (abs_pos.mpr hy).trans_le (le_max_left _ _)

theorem planarHexGauge_smul_nonneg {q : ℝ} (hq : 0≤q) (p : ℝ × ℝ) :
    planarHexGauge (q • p)=q*planarHexGauge p := by
  change max |q*p.2| ((|q*p.1|+|q*p.2|)/2)=q*max |p.2| ((|p.1|+|p.2|)/2)
  simp only [abs_mul,abs_of_nonneg hq]
  rw [← mul_add,mul_div_assoc]
  rcases le_total |p.2| ((|p.1|+|p.2|)/2) with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h hq)]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h hq)]

theorem projectedArea_smul_both (p q : ℝ × ℝ) (a b : ℝ) :
    projectedArea (a • p) (b • q)=a*b*projectedArea p q := by
  change (a*p.1)*(b*q.2)-(a*p.2)*(b*q.1)=a*b*(p.1*q.2-p.2*q.1)
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {r α β : ℝ} {lam : Fin 3 → ℝ}

noncomputable def AxialChart.edgeScale (C : AxialChart P U D) (x : E) : ℝ :=
  (planarHexGauge (C.hexProjected (fun _ => 0) x))⁻¹

noncomputable def AxialChart.normalizedHexEdge (C : AxialChart P U D) (x : E) : E :=
  C.edgeScale x • x

theorem AxialChart.edgeScale_pos (C : AxialChart P U D) {x : E}
    (hx : C.hexProjected (fun _ => 0) x≠0) : 0<C.edgeScale x :=
  inv_pos.mpr (planarHexGauge_pos_of_ne_zero hx)

theorem AxialChart.normalizedHexEdge_gauge (C : AxialChart P U D) {x : E}
    (hx : C.hexProjected (fun _ => 0) x≠0) :
    planarHexGauge (C.hexProjected (fun _ => 0) (C.normalizedHexEdge x))=1 := by
  rw [AxialChart.normalizedHexEdge,map_smul,planarHexGauge_smul_nonneg (C.edgeScale_pos hx).le]
  exact inv_mul_cancel₀ (planarHexGauge_pos_of_ne_zero hx).ne'

theorem AxialChart.eq_physicalHexLift (C : AxialChart P U D) (x : E) :
    x=physicalHexLift P U D (C.hexProjected (fun _ => 0) x) (C.height x) := by
  rw [C.hexProjected_center]
  exact C.reconstruct_along_base_axes x

theorem AxialChart.normalized_edge_radius_half (C : AxialChart P U D)
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    {x : E} (hx : C.hexProjected (fun _ => 0) x≠0) :
    r/2≤‖C.normalizedHexEdge x‖ := by
  let y := C.normalizedHexEdge x
  let t (i : Fin 3) := C.horizontal i y
  have ht : ∑ i,t i=0 := C.horizontal_sum y
  have hg : triangleGauge t=1 := by
    rw [← planarHexGauge_eq_triangleGauge t ht]
    have h := C.normalizedHexEdge_gauge hx
    rw [C.hexProjected_center] at h
    exact h
  have hh := M.half_gauge_le_norm B t ht (C.height y)
  rw [hg,one_mul,← C.reconstruct y] at hh
  exact hh

theorem AxialChart.half_radius_le_normalized_gap (C : AxialChart P U D)
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    {x y : E} (hx : C.hexProjected (fun _ => 0) x≠0) (hy : C.hexProjected (fun _ => 0) y≠0)
    (h : ‖x+y‖≤max ‖x‖ ‖y‖) :
    r/2≤‖C.normalizedHexEdge y-C.normalizedHexEdge x‖ := by
  by_cases hxy : ‖x‖≤‖y‖
  · have hl : ‖y+x‖≤‖y‖ := by rw [add_comm]; exact h.trans (max_eq_right hxy).le
    have hh := normalized_longer_step_gap (a := C.edgeScale y) (C.edgeScale_pos hx).le hl
    have hY := C.normalized_edge_radius_half M B hy
    rw [AxialChart.normalizedHexEdge,norm_smul,Real.norm_eq_abs,abs_of_pos (C.edgeScale_pos hy)] at hY
    exact hY.trans hh
  · have hl : ‖x+y‖≤‖x‖ := h.trans (max_eq_left (le_of_not_ge hxy)).le
    have hh := normalized_longer_step_gap (a := C.edgeScale x) (C.edgeScale_pos hy).le hl
    rw [norm_sub_rev] at hh
    have hX := C.normalized_edge_radius_half M B hx
    rw [AxialChart.normalizedHexEdge,norm_smul,Real.norm_eq_abs,abs_of_pos (C.edgeScale_pos hx)] at hX
    exact hX.trans hh

theorem AxialChart.normalized_turn_of_hex_triangle (C : AxialChart P U D)
    (γ : Fin 3 → ℝ) {x y : E} (hx : C.hexProjected (fun _ => 0) x≠0) (hy : C.hexProjected (fun _ => 0) y≠0)
    (h : 0≤projectedArea (C.hexProjected γ x) (C.hexProjected γ (x+y))) :
    0≤projectedArea (C.hexProjected γ (C.normalizedHexEdge x))
      (C.hexProjected γ (C.normalizedHexEdge y)) := by
  rw [map_add,projectedArea_add_right,show projectedArea (C.hexProjected γ x) (C.hexProjected γ x)=0 by
    unfold projectedArea; ring,zero_add] at h
  rw [AxialChart.normalizedHexEdge,AxialChart.normalizedHexEdge,map_smul,map_smul,projectedArea_smul_both]
  exact mul_nonneg (mul_nonneg (C.edgeScale_pos hx).le (C.edgeScale_pos hy).le) h

end TruthMines.FewDistances.ThreeDistance64
