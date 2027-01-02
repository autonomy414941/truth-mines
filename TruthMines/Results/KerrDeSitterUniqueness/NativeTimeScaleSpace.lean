/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTimeScaleCurvature
public import TruthMines.Results.KerrDeSitterUniqueness.B1GlobalEndgame
import Mathlib.Tactic

/-! Time-scale change of an actual frozen Space, with the genuine
equivariant isometries and preserved physical invariants. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

theorem source_metric_eq (S:Space){c:ℝ}(hc:0<c):
    conformalCircularMetric4 S.μ (fun p=>c*S.u₀ p) S.v₀ S.a (fun p=>c*S.drag p)=
      metricPull c hc.ne' S.metric4:=by
  funext q
  ext i j
  rw [metricPull_entry]
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.metric4
  unfold conformalCircularMetric4 circularMetricSqMat4
  simp only [map_apply,Matrix.of_apply,weight,show (2:Fin 4)≠0 by decide,
    show (3:Fin 4)≠0 by decide,ite_false,one_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem reflected_const_mul (c:ℝ){f:OrbitPlane→ℝ}(hf:IsReflectedEven2D f):
    IsReflectedEven2D (fun p=>c*f p):=by
  intro x y
  obtain ⟨h1,h2,h3,h4⟩:=hf x y
  exact ⟨congrArg (c*·) h1,congrArg (c*·) h2,congrArg (c*·) h3,congrArg (c*·) h4⟩

/-- Actual time-rescaled spacetime, obtained by the diagonal
coordinate transformation, with no extra Ricci assumption. -/
def rescale (S:Space)(c:ℝ)(hc:0<c):Space where
  Λ:=S.Λ
  μ:=S.μ
  u₀:=fun p=>c*S.u₀ p
  v₀:=S.v₀
  a:=S.a
  drag:=fun p=>c*S.drag p
  Λ_pos:=S.Λ_pos
  μ_pos:=S.μ_pos
  u₀_smooth:=contDiff_const.mul S.u₀_smooth
  v₀_smooth:=S.v₀_smooth
  a_smooth:=S.a_smooth
  drag_smooth:=contDiff_const.mul S.drag_smooth
  u₀_reflected:=reflected_const_mul c S.u₀_reflected
  v₀_reflected:=S.v₀_reflected
  a_reflected:=S.a_reflected
  drag_reflected:=reflected_const_mul c S.drag_reflected
  quotient_pos:=fun p hp=>⟨mul_pos hc (S.quotient_pos p hp).1,(S.quotient_pos p hp).2⟩
  strut_free_axes:=S.strut_free_axes
  einstein_de_sitter:=by
    dsimp only
    intro q h i j
    rw [source_metric_eq S hc,metricPull_ricci,metricPull_entry,
      S.einstein_de_sitter _ (map_exterior hc.ne' h)]
    ring

theorem rescale_U (S:Space){c:ℝ}(hc:0<c)(p:OrbitPlane):
    (rescale S c hc).U p=c*S.U p:=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  change Real.sin p.1*(c*S.u₀ p)=c*(Real.sin p.1*S.u₀ p)
  ring

theorem rescale_V (S:Space){c:ℝ}(hc:0<c)(p:OrbitPlane):
    (rescale S c hc).V p=S.V p:=rfl

theorem rescale_areaLeft (S:Space){c:ℝ}(hc:0<c):
    (rescale S c hc).horizonAreaLeft=S.horizonAreaLeft:=rfl

theorem rescale_areaRight (S:Space){c:ℝ}(hc:0<c):
    (rescale S c hc).horizonAreaRight=S.horizonAreaRight:=rfl

theorem rescale_orbitD (S:Space){c:ℝ}(hc:0<c)(i:OrbitSlot)(p:OrbitPlane):
    orbD i (rescale S c hc).drag p=c*orbD i S.drag p:=by
  change orbD i (c • S.drag) p=_
  unfold orbD
  rw [fderiv_const_smul_field]
  rfl

theorem rescale_komar (S:Space){c:ℝ}(hc:0<c)(x:ℝ):
    (rescale S c hc).komarAngularMomentumSlice x=S.komarAngularMomentumSlice x:=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.komarAngularMomentumSlice
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  change S.μ⁻¹*(rescale S c hc).V (x,y)^3/(rescale S c hc).U (x,y)*
    orbD 0 (rescale S c hc).drag (x,y)=S.μ⁻¹*S.V (x,y)^3/S.U (x,y)*orbD 0 S.drag (x,y)
  rw [rescale_U,rescale_V,rescale_orbitD]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  field_simp [hc.ne']

theorem rescale_spin (S:Space){c:ℝ}(hc:0<c):
    actualSpin (rescale S c hc)=actualSpin S:=rescale_komar S hc _

theorem map_axial {c:ℝ}(hc:c≠0)(q:Vec4)(θ:ℝ):
    map c hc (axialShift4 θ q)=axialShift4 θ (map c hc q):=by
  ext i
  fin_cases i <;> simp [map_apply,weight,axialShift4]

theorem map_time {c:ℝ}(hc:c≠0)(q:Vec4)(τ:ℝ):
    map c hc (timeShift4 τ q)=timeShift4 (c*τ) (map c hc q):=by
  ext i
  fin_cases i <;> simp [map_apply,weight,timeShift4,mul_add]

/-- The literal isometry obtained by a positive time rescaling of
the source. In particular the target metric and axial generator are
unchanged, and the time and frame coefficients are scaled together. -/
def rescaleIsometry {S:Space}{Ω:Set Vec4}{g:Sym2Field4}
    (A:IsEquivariantlyIsometricTo4 S Ω g){c:ℝ}(hc:0<c):
    IsEquivariantlyIsometricTo4 (rescale S c hc) Ω g where
  s:=A.s*c
  B:=A.B*c
  s_pos:=mul_pos A.s_pos hc
  Υ:=A.Υ∘map c hc.ne'
  Υ_inv:=(map c hc.ne').symm∘A.Υ_inv
  Υ_smooth:=fun i=>(A.Υ_smooth i).comp (map c hc.ne').contDiff.contDiffOn (map_exterior hc.ne')
  Υ_inv_smooth:=contDiffOn_pi.mp ((map c hc.ne').symm.contDiff.contDiffOn.comp
    (contDiffOn_pi.mpr A.Υ_inv_smooth) A.Υ_inv_maps)
  Υ_maps:=A.Υ_maps.comp (map_exterior hc.ne')
  Υ_inv_maps:=by
    intro q h
    change (map c hc.ne').symm (A.Υ_inv q)∈exteriorRectDomain4
    rw [←map_inv_apply hc.ne']
    exact map_exterior (inv_ne_zero hc.ne') (A.Υ_inv_maps h)
  Υ_left_inv:=by
    intro q h
    change (map c hc.ne').symm (A.Υ_inv (A.Υ (map c hc.ne' q)))=q
    rw [A.Υ_left_inv _ (map_exterior hc.ne' h),ContinuousLinearEquiv.symm_apply_apply]
  Υ_right_inv:=by
    intro q h
    change A.Υ (map c hc.ne' ((map c hc.ne').symm (A.Υ_inv q)))=q
    rw [ContinuousLinearEquiv.apply_symm_apply,A.Υ_right_inv _ h]
  axial_equivariant:=by
    intro θ q h
    change A.Υ (map c hc.ne' (axialShift4 θ q))=_
    rw [map_axial,A.axial_equivariant _ _ (map_exterior hc.ne' h)]
    rfl
  stationary_equivariant:=by
    intro τ q h
    change A.Υ (map c hc.ne' (timeShift4 τ q))=_
    rw [map_time,A.stationary_equivariant _ _ (map_exterior hc.ne' h)]
    simp only [Function.comp_apply,mul_assoc]
  metric_pullback_eq:=by
    intro q h
    change pullbackSym2_4 (A.Υ∘map c hc.ne') g q=
      conformalCircularMetric4 S.μ (fun p=>c*S.u₀ p) S.v₀ S.a (fun p=>c*S.drag p) q
    rw [source_metric_eq S hc]
    unfold pullbackSym2_4 metricPull
    rw [jac_comp_map,Matrix.transpose_mul,D_transpose]
    change D c*(jacobianMat4 A.Υ (map c hc.ne' q)).transpose*g (A.Υ (map c hc.ne' q))*
      (jacobianMat4 A.Υ (map c hc.ne' q)*D c)=D c*S.metric4 (map c hc.ne' q)*D c
    simp only [Matrix.mul_assoc]
    rw [←A.metric_pullback_eq _ (map_exterior hc.ne' h)]
    unfold pullbackSym2_4
    simp only [Matrix.mul_assoc]

theorem rescale_inverse (S:Space){c:ℝ}(hc:0<c):
    rescale (rescale S c hc) c⁻¹ (inv_pos.mpr hc)=S:=by
  cases S
  unfold rescale
  congr
  · funext p
    rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  · funext p
    rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

theorem rescale_model_forward (S:Space){c:ℝ}(hc:0<c)(h:IsModel S):
    IsModel (rescale S c hc):=by
  rcases h with ⟨P,⟨A⟩⟩|⟨Q,⟨A⟩⟩
  · exact Or.inl ⟨P,⟨rescaleIsometry A hc⟩⟩
  · exact Or.inr ⟨Q,⟨rescaleIsometry A hc⟩⟩

theorem rescale_model_iff (S:Space){c:ℝ}(hc:0<c):
    IsModel (rescale S c hc)↔IsModel S:=by
  constructor
  · intro h
    have H:=rescale_model_forward (rescale S c hc) (inv_pos.mpr hc) h
    rwa [rescale_inverse S hc] at H
  · exact rescale_model_forward S hc

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
