-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.DualIndentationRegular4

/-! # Exact dual indentation and the principal-series residue, at arbitrary height -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Complex
open scoped Classical BigOperators Interval Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- A finite rectangle around zero carries precisely the residue of an
analytic numerator times the actual Gaussian Mellin pole. -/
theorem finiteRectangleSimplePole4 (F H : ℂ→ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hH : DifferentiableOn ℂ H U) (x y T : ℝ) (hx : x<0) (hy : 0<y) (hT : 0<T)
    (hRect : Icc x y ×ℂ Icc (-T) T⊆U)
    (hEq : ∀ z∈U,z≠0→F z=H z*gaussianMellinTilde z) :
    IntervalIntegrable (fun t : ℝ=>F (vertical4 y t)) volume (-T) T ∧
    IntervalIntegrable (fun t : ℝ=>F (vertical4 x t)) volume (-T) T ∧
    IntervalIntegrable (fun u : ℝ=>F (vertical4 u T)) volume x y ∧
    IntervalIntegrable (fun u : ℝ=>F (vertical4 u (-T))) volume x y ∧
    ((2*Real.pi:ℝ):ℂ)⁻¹*rectFlux4 F x y T=H 0 := by
  have h0 : (0:ℂ)∈U := hRect ⟨by simp [hx.le,hy.le],by simp [hT.le]⟩
  let G := fun z : ℂ=>dslope H 0 z*Complex.exp (z^2)
  have hG : DifferentiableOn ℂ G U :=
    ((Complex.differentiableOn_dslope (hU.mem_nhds h0)).mpr hH).mul
      (differentiable_id.pow 2 |>.cexp |>.differentiableOn)
  have he (z : ℂ) (hz : z∈U) (hn : z≠0) : F z=G z+H 0*gaussianMellinTilde z := by
    rw [hEq z hz hn]
    unfold G gaussianMellinTilde
    have hh := sub_smul_dslope H 0 z
    simp only [sub_zero,smul_eq_mul] at hh
    have hh' : dslope H 0 z=(H z-H 0)/z := (eq_div_iff hn).mpr (by rw [mul_comm]; exact hh)
    rw [hh']
    field_simp [hn]
    ring
  have hEdge (a b : ℝ) (hab : a≤b) (γ : ℝ→ℂ) (hγ : Continuous γ)
      (hγU : ∀ t∈Icc a b,γ t∈U) (hγ0 : ∀ t∈Icc a b,γ t≠0) :
      IntervalIntegrable (fun t=>F (γ t)) volume a b ∧
      (∫ t in a..b,F (γ t))=(∫ t in a..b,G (γ t))+H 0*(∫ t in a..b,gaussianMellinTilde (γ t)) := by
    have hGc : ContinuousOn (fun t=>G (γ t)) (Icc a b) := hG.continuousOn.comp hγ.continuousOn hγU
    have hgC : ContinuousOn (fun t=>gaussianMellinTilde (γ t)) (Icc a b) := by
      unfold gaussianMellinTilde
      exact (Complex.continuous_exp.comp (hγ.pow 2)).continuousOn.div hγ.continuousOn hγ0
    have hF : ContinuousOn (fun t=>F (γ t)) (Icc a b) :=
      (hGc.add (hgC.const_mul (H 0))).congr fun t ht=>he (γ t) (hγU t ht) (hγ0 t ht)
    have hgI : IntervalIntegrable (fun t=>gaussianMellinTilde (γ t)) volume a b :=
      (show ContinuousOn (fun t=>gaussianMellinTilde (γ t)) (uIcc a b) from by simpa [uIcc_of_le hab] using hgC).intervalIntegrable
    have hGI : IntervalIntegrable (fun t=>G (γ t)) volume a b :=
      (show ContinuousOn (fun t=>G (γ t)) (uIcc a b) from by simpa [uIcc_of_le hab] using hGc).intervalIntegrable
    refine ⟨(show ContinuousOn (fun t=>F (γ t)) (uIcc a b) from by simpa [uIcc_of_le hab] using hF).intervalIntegrable,?_⟩
    rw [intervalIntegral.integral_congr (fun t ht=>he (γ t) (hγU t (by rwa [uIcc_of_le hab] at ht)) (hγ0 t (by rwa [uIcc_of_le hab] at ht))),
      intervalIntegral.integral_add hGI (hgI.const_mul _),intervalIntegral.integral_const_mul]
  have hVert (v : ℝ) (hv : v∈Icc x y) (hv0 : v≠0) :=
    hEdge (-T) T (by linarith) (vertical4 v) (continuous_vertical4 v)
      (fun t ht=>hRect ⟨by simpa [vertical4] using hv,by simpa [vertical4] using ht⟩)
      (fun t _ h=>hv0 (by simpa [vertical4] using congrArg Complex.re h))
  obtain ⟨hIy,hEy⟩ := hVert y ⟨by linarith,le_rfl⟩ hy.ne'
  obtain ⟨hIx,hEx⟩ := hVert x ⟨le_rfl,by linarith⟩ hx.ne
  have hHoriz (v : ℝ) (hv : v∈Icc (-T) T) (hv0 : v≠0) :=
    hEdge x y (by linarith) (fun u=>vertical4 u v) (by unfold vertical4; fun_prop)
      (fun u hu=>hRect ⟨by simpa [vertical4] using hu,by simpa [vertical4] using hv⟩)
      (fun u _ h=>hv0 (by simpa [vertical4] using congrArg Complex.im h))
  obtain ⟨hTt,hEt⟩ := hHoriz T ⟨by linarith,le_rfl⟩ hT.ne'
  obtain ⟨hTb,hEb⟩ := hHoriz (-T) ⟨le_rfl,by linarith⟩ (neg_ne_zero.mpr hT.ne')
  refine ⟨hIy,hIx,hTt,hTb,?_⟩
  have hZero := rectFlux4_eq_zero G x y T (by linarith) hT.le (hG.mono hRect)
  have hGauss := gaussianRectFlux4 x y T hx hy hT
  have hFlux : rectFlux4 F x y T=rectFlux4 G x y T+H 0*rectFlux4 gaussianMellinTilde x y T := by
    unfold rectFlux4
    rw [hEy,hEx,hEt,hEb]
    ring
  rw [hFlux,hZero,zero_add,mul_left_comm,hGauss,mul_one]

/-- The exact frozen indented contour equals the straight right-hand
vertical integral minus its central residue. -/
theorem dualIndentedZeroModeShift4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (α η T : ℝ) (hα : α<1) (hη : 0<η) (hη' : η<1/4) (hT : 0<T)
    (hI : Integrable (fun t : ℝ=>zeroModeIntegrand2 f p k α (vertical4 η t))) :
    ∃ emax : ℝ,0<emax ∧ ∀ e : ℝ,0<e→e<emax→
      IntervalIntegrable (fun x : ℝ=>zeroModeIntegrand2 f p k α (vertical4 x T)) volume (-e) η ∧
      IntervalIntegrable (fun x : ℝ=>zeroModeIntegrand2 f p k α (vertical4 x (-T))) volume (-e) η ∧
      IntervalIntegrable (fun t : ℝ=>zeroModeIntegrand2 f p k α (vertical4 (-e) t)) volume (-T) T ∧
      ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,zeroModeIntegrand2 f p k α (vertical4 η t))=
        -((1:ℂ)/4)*globalPrincipalSeriesTrace4 p hp k f+shiftedContourQ2 f p k α η e T := by
  obtain ⟨emax,hem,hRect⟩ := exists_dualIndentationWidth4 α η T hα hη hη' hT
  refine ⟨emax,hem,fun e he he'=>?_⟩
  let F := zeroModeIntegrand2 f p k α
  let H := dualCentralFactor4 f p k α
  obtain ⟨hIy,hIx,hIt,hIb,hFlux⟩ := finiteRectangleSimplePole4 F H (dualIndentationDomain4 α)
    (dualIndentationDomain4_open α) (dualCentralFactor4_differentiableOn f hf p k hp α)
    (-e) η T (by linarith) hη hT (hRect e he he')
    (dualCentralFactor4_eq f p k α)
  refine ⟨hIt,hIb,hIx,?_⟩
  have hComp : {t : ℝ|T < |t|}=(Icc (-T) T)ᶜ := by
    ext t
    rw [mem_setOf_eq,mem_compl_iff,mem_Icc,←abs_le]
    exact lt_iff_not_ge
  have hSplit : (∫ t : ℝ,F (vertical4 η t))=
      (∫ t in (-T)..T,F (vertical4 η t))+
      ∫ t in {t : ℝ|T < |t|},F (vertical4 η t) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T≤T),←integral_Icc_eq_integral_Ioc,hComp]
    exact (integral_add_compl isClosed_Icc.measurableSet hI).symm
  rw [show H 0= -((1:ℂ)/4)*globalPrincipalSeriesTrace4 p hp k f from dualCentralFactor4_zero f hf p hp k α] at hFlux
  change ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,F (vertical4 η t))=_
  rw [hSplit]
  unfold shiftedContourQ2 indentedVerticalContour
  simp only [F,vertical4,Complex.ofReal_neg,neg_mul,sub_eq_add_neg,mul_comm Complex.I] at hFlux ⊢
  unfold rectFlux4 at hFlux
  simp only [vertical4,Complex.ofReal_neg,neg_mul,sub_eq_add_neg,mul_comm Complex.I] at hFlux
  have hDen : (2*(Real.pi:ℂ)*I)⁻¹=((2*Real.pi:ℝ):ℂ)⁻¹*I⁻¹ := by
    push_cast
    rw [mul_inv]
  rw [hDen]
  linear_combination hFlux

end TruthMines.Results.GL4BeyondEndoscopy
