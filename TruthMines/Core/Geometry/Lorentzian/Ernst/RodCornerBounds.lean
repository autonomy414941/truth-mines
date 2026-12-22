module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform corner comparison from the regular geometric Weyl differential

Integrating the meridional Hodge equations yields sector bounds for the
centered Weyl height. The Killing Gram product controls the area radius,
so one gets sharp comparison with the squared rotation distance without
requiring a uniform square-root coordinate expansion.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

private theorem positiveBoundsAt {F : ℝ × ℝ → ℝ} (hC : ContinuousAt F 0) (hP : 0 < F 0) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ᶠ p in 𝓝 0, l ≤ F p ∧ F p ≤ L := by
  refine ⟨F 0/2,2*F 0,by linarith,by linarith,?_⟩
  have h : ∀ᶠ p in 𝓝 0, F p ∈ Ioo (F 0/2) (2*F 0) :=
    hC (Ioo_mem_nhds (by linarith) (by linarith))
  exact h.mono fun _ hp => ⟨hp.1.le,hp.2.le⟩

private theorem exists_closedQuadrant_in_nhds {s : Set (ℝ × ℝ)} (hn : s ∈ 𝓝 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ r, 0 < r ∧ r ≤ R ∧ closedCornerQuadrant r ⊆ s := by
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp hn
  let r := min R (δ/2)
  refine ⟨r,lt_min hR (by linarith),min_le_left _ _,?_⟩
  intro p hp
  apply hB
  have hx : p.1 ∈ Icc 0 r := hp.1
  have hy : p.2 ∈ Icc 0 r := hp.2
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hx.1,abs_of_nonneg hy.1]
  exact (max_le hx.2 hy.2).trans_lt ((min_le_right R (δ/2)).trans_lt (by linarith))

/-- The genuine conjugacy and regular metric determine the physical axial
scale at every angle of approach to a nondegenerate junction. No axis
norm bound or estimate for the reduced Ernst distance is assumed here. -/
theorem RegularCornerCoefficients.RegularAtCorner.exists_endpoint_scale
    {D : RegularCornerCoefficients} (h : D.RegularAtCorner)
    {R : ℝ} (hR : 0 < R) {z : ℝ × ℝ → ℝ} (h0 : z 0=0)
    (hW : WeylConjugacyOn D z (closedCornerQuadrant R)) :
    ∃ r l L : ℝ, 0 < r ∧ r ≤ R ∧ 0 < l ∧ 0 < L ∧
      ∀ u ∈ Ioo 0 r, ∀ v ∈ Ioo 0 r,
        l*u^2 ≤ endpointAxialScale (D.areaRadius (u,v)) (z (u,v)) ∧
          endpointAxialScale (D.areaRadius (u,v)) (z (u,v)) ≤ L*u^2 := by
  obtain ⟨⟨hAc,hAp⟩,⟨hHc,hHp⟩⟩ := RegularCornerCoefficients.RegularAtCorner.rates_continuous_positive D h
  obtain ⟨kl,kL,hkl,hkL,eK⟩ := positiveBoundsAt h.cK h.pK
  obtain ⟨xl,xL,hxl,hxL,eX⟩ := positiveBoundsAt hAc hAp
  obtain ⟨yl,yL,hyl,hyL,eY⟩ := positiveBoundsAt hHc hHp
  obtain ⟨r,hr,hrR,hbox⟩ := exists_closedQuadrant_in_nhds (eK.and (eX.and eY)) hR
  let a := yl/2
  let A := yL/2
  let b := min (xl/2) (kl^2/(4*A))
  let B := max (xL/2) (kL^2/(4*a))
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hb : 0 < b := by dsimp only [b]; exact lt_min (by positivity) (by positivity)
  have hB : 0 < B := (show 0 < xL/2 by positivity).trans_le (le_max_left _ _)
  have hbx : 2*b ≤ xl := by
    dsimp only [b]
    linarith only [min_le_left (xl/2) (kl^2/(4*A))]
  have hBx : xL ≤ 2*B := by
    dsimp only [B]
    linarith only [le_max_left (xL/2) (kL^2/(4*a))]
  have hbK : 4*b*A ≤ kl^2 := by
    have h := (le_div_iff₀ (show 0 < 4*A by positivity)).mp (min_le_right (xl/2) (kl^2/(4*A)))
    change b * (4*A) ≤ _ at h
    linarith only [h]
  have hBK : kL^2 ≤ 4*B*a := by
    have h := (div_le_iff₀ (show 0 < 4*a by positivity)).mp (le_max_right (xL/2) (kL^2/(4*a)))
    change _ ≤ B * (4*a) at h
    linarith only [h]
  have boundAt (u v : ℝ) (hu : u ∈ Icc 0 r) (hv : v ∈ Icc 0 r) :
      (kl ≤ D.kappa (u,v) ∧ D.kappa (u,v) ≤ kL) ∧
      (xl ≤ D.axisRate (u,v) ∧ D.axisRate (u,v) ≤ xL) ∧
      (yl ≤ D.horizonRate (u,v) ∧ D.horizonRate (u,v) ≤ yL) :=
    hbox (show (u,v) ∈ closedCornerQuadrant r from ⟨hu,hv⟩)
  have axis (u v : ℝ) (hu : u ∈ Icc 0 r) (hv : v ∈ Icc 0 r) :
      HasDerivAt (fun s => z (s,v)) (-u*D.axisRate (u,v)) u := by
    have hp : (u,v) ∈ closedCornerQuadrant R := ⟨⟨hu.1,hu.2.trans hrR⟩,⟨hv.1,hv.2.trans hrR⟩⟩
    have H := hW.height_axis (u,v) hp
    rwa [hW.radiusDifferential_eq hp,D.hodge_axis] at H
  have horizon (u v : ℝ) (hu : u ∈ Icc 0 r) (hv : v ∈ Icc 0 r) :
      HasDerivAt (fun s => z (u,s)) (v*D.horizonRate (u,v)) v := by
    have hp : (u,v) ∈ closedCornerQuadrant R := ⟨⟨hu.1,hu.2.trans hrR⟩,⟨hv.1,hv.2.trans hrR⟩⟩
    have H := hW.height_horizon (u,v) hp
    rwa [hW.radiusDifferential_eq hp,D.hodge_horizon] at H
  refine ⟨r,2*b,2*B,hr,hrR,by positivity,by positivity,?_⟩
  intro u hu v hv
  have hu_pos : 0 < u := hu.1
  have hv_pos : 0 < v := hv.1
  have hu' : u ∈ Icc 0 r := Ioo_subset_Icc_self hu
  have hv' : v ∈ Icc 0 r := Ioo_subset_Icc_self hv
  have hzero : 0 ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  have height : a*v^2-B*u^2 ≤ z (u,v) ∧ z (u,v) ≤ A*v^2-b*u^2 := by
    refine weylHeight_quadratic_bounds hu' hv' h0
      (fun s hs => (axis s v hs hv').continuousAt.continuousWithinAt)
      (fun t ht => (horizon 0 t hzero ht).continuousAt.continuousWithinAt)
      (fun s hs => axis s v (Ioo_subset_Icc_self hs) hv')
      (fun t ht => horizon 0 t hzero (Ioo_subset_Icc_self ht)) ?_ ?_ ?_ ?_
    · intro s hs
      have H := ((boundAt s v (Ioo_subset_Icc_self hs) hv').2.1.2).trans hBx
      linarith only [mul_le_mul_of_nonneg_left H hs.1.le]
    · intro s hs
      have H := hbx.trans (boundAt s v (Ioo_subset_Icc_self hs) hv').2.1.1
      linarith only [mul_le_mul_of_nonneg_left H hs.1.le]
    · intro s hs
      dsimp only [a]
      linarith only [mul_le_mul_of_nonneg_left (boundAt 0 s hzero (Ioo_subset_Icc_self hs)).2.2.1 hs.1.le]
    · intro s hs
      dsimp only [A]
      linarith only [mul_le_mul_of_nonneg_left (boundAt 0 s hzero (Ioo_subset_Icc_self hs)).2.2.2 hs.1.le]
  let ρ := D.areaRadius (u,v)
  have hK := (boundAt u v hu' hv').1
  have hρₗ : u*v*kl ≤ ρ := mul_le_mul_of_nonneg_left hK.1 (mul_nonneg hu.1.le hv.1.le)
  have hρᵤ : ρ ≤ u*v*kL := mul_le_mul_of_nonneg_left hK.2 (mul_nonneg hu.1.le hv.1.le)
  have hρ : 0 < ρ := (show 0 < u*v*kl by positivity).trans_le hρₗ
  have lr : 4*b*A*u^2*v^2 ≤ ρ^2 := by
    calc
      _ ≤ (u*v*kl)^2 := by
        linarith only [mul_le_mul_of_nonneg_right hbK (show 0 ≤ u^2*v^2 by positivity)]
      _ ≤ ρ^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hρₗ) (show 0 ≤ ρ+u*v*kl by positivity)]
  have ur : ρ^2 ≤ 4*B*a*u^2*v^2 := by
    calc
      _ ≤ (u*v*kL)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hρᵤ) (show 0 ≤ u*v*kL+ρ by positivity)]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hBK (show 0 ≤ u^2*v^2 by positivity)]
  exact endpointAxialScale_bounds hρ hb.le hB.le height.1 height.2 lr ur

/-- Local Ernst corner estimates from an actual Weyl conjugate and the
regular factors of the axial norm and twist differential. The constants
hold for the entire sufficiently small regular quadrant. -/
theorem RegularCornerCoefficients.RegularAtCorner.exists_ernst_corner_bounds
    {D : RegularCornerCoefficients} (h : D.RegularAtCorner)
    {R : ℝ} (hR : 0 < R) {z X U F K : ℝ × ℝ → ℝ} (h0 : z 0=0)
    (hW : WeylConjugacyOn D z (closedCornerQuadrant R))
    (hF : ContinuousAt F 0) (hF0 : 0 < F 0) (hK : ContinuousAt K 0)
    (hX : ∀ p ∈ closedCornerQuadrant R, X p=(p.1)^2*F p)
    (hU : ∀ p ∈ closedCornerQuadrant R, HasDerivAt (fun s => U (s,p.2)) (p.1*K p) p.1)
    (hAxis : ∀ v ∈ Icc 0 R, HasDerivAt (fun v => U (0,v)) 0 v) :
    ∃ r l L C : ℝ, 0 < r ∧ r ≤ R ∧ 0 < l ∧ 0 < L ∧ 0 ≤ C ∧
      (∀ v ∈ Icc 0 r, U (0,v)=U 0) ∧
      ∀ u ∈ Ioo 0 r, ∀ v ∈ Ioo 0 r,
        let S := endpointAxialScale (D.areaRadius (u,v)) (z (u,v))
        l*S ≤ X (u,v) ∧ X (u,v) ≤ L*S ∧ |U (u,v)-U 0| ≤ C*S := by
  obtain ⟨r,l,L,hr,hrR,hl,hL,hscale⟩ := h.exists_endpoint_scale hR h0 hW
  obtain ⟨fl,fL,hfl,hfL,eF⟩ := positiveBoundsAt hF hF0
  let C := |K 0|+1
  have hC : 0 < C := by dsimp only [C]; linarith [abs_nonneg (K 0)]
  have cK : ContinuousAt (fun p => |K p|) 0 := continuous_abs.continuousAt.comp hK
  have eK : ∀ᶠ p in 𝓝 0, |K p| ≤ 2*C := by
    have he : |K 0| < 2*C := by dsimp only [C]; linarith [abs_nonneg (K 0)]
    have heNear : ∀ᶠ p in 𝓝 0, |K p| < 2*C := cK (Iio_mem_nhds he)
    exact heNear.mono (fun _ hp => hp.le)
  obtain ⟨r',hr',hrr',hbox⟩ := exists_closedQuadrant_in_nhds (eF.and eK) hr
  have inc : r' ≤ R := hrr'.trans hrR
  have hsub (p : ℝ × ℝ) (hp : p ∈ closedCornerQuadrant r') : p ∈ closedCornerQuadrant R :=
    ⟨⟨hp.1.1,hp.1.2.trans inc⟩,⟨hp.2.1,hp.2.2.trans inc⟩⟩
  have hUest (u v : ℝ) (hu : u ∈ Icc 0 r') (hv : v ∈ Icc 0 r') :
      U (0,v)=U 0 ∧ |U (u,v)-U 0| ≤ C*u^2 := by
    refine twist_eq_axis_and_quadratic_error (A := K) hu hv
      (fun s hs => (hU (s,v) (hsub (s,v) ⟨hs,hv⟩)).continuousAt.continuousWithinAt)
      (fun t ht => (hAxis t ⟨ht.1,ht.2.trans inc⟩).continuousAt.continuousWithinAt)
      (fun s hs => hU (s,v) (hsub (s,v) ⟨Ioo_subset_Icc_self hs,hv⟩))
      (fun t ht => hAxis t ⟨ht.1.le,ht.2.le.trans inc⟩)
      (fun s hs => (hbox (show (s,v) ∈ closedCornerQuadrant r' from ⟨Ioo_subset_Icc_self hs,hv⟩)).2)
  have hzero : 0 ∈ Icc 0 r' := ⟨le_rfl,hr'.le⟩
  refine ⟨r',fl/L,fL/l,C/l,hr',inc,by positivity,by positivity,by positivity,
    fun v hv => (hUest 0 v hzero hv).1,?_⟩
  intro u hu v hv
  let S := endpointAxialScale (D.areaRadius (u,v)) (z (u,v))
  have hS := hscale u ⟨hu.1,hu.2.trans_le hrr'⟩ v ⟨hv.1,hv.2.trans_le hrr'⟩
  have hp : (u,v) ∈ closedCornerQuadrant r' := ⟨Ioo_subset_Icc_self hu,Ioo_subset_Icc_self hv⟩
  have hx := hX (u,v) (hsub (u,v) hp)
  have Fbounds := (hbox hp).1
  have hUcorner := (hUest u v hp.1 hp.2).2
  change fl/L*S ≤ X (u,v) ∧ X (u,v) ≤ fL/l*S ∧ |U (u,v)-U 0| ≤ C/l*S
  refine ⟨?_,?_,?_⟩
  · calc
      fl/L*S ≤ fl/L*(L*u^2) := mul_le_mul_of_nonneg_left hS.2 (by positivity)
      _ = fl*u^2 := by rw [← mul_assoc,div_mul_cancel₀ _ hL.ne']
      _ ≤ X (u,v) := by rw [hx,mul_comm fl]; exact mul_le_mul_of_nonneg_left Fbounds.1 (sq_nonneg _)
  · calc
      X (u,v) ≤ u^2*fL := by rw [hx]; exact mul_le_mul_of_nonneg_left Fbounds.2 (sq_nonneg _)
      _ = (fL/l)*(l*u^2) := by rw [← mul_assoc,div_mul_cancel₀ _ hl.ne',mul_comm fL]
      _ ≤ fL/l*S := mul_le_mul_of_nonneg_left hS.1 (by positivity)
  · calc
      |U (u,v)-U 0| ≤ C*u^2 := hUcorner
      _ = (C/l)*(l*u^2) := by rw [← mul_assoc,div_mul_cancel₀ _ hl.ne']
      _ ≤ C/l*S := mul_le_mul_of_nonneg_left hS.1 (by positivity)

end

end TruthMines.Core.Geometry.Lorentzian.Ernst
