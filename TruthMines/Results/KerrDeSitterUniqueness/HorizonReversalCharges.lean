module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import Mathlib.Tactic

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Matrix
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal

def orbitRev(p:OrbitPlane):OrbitPlane:=(Real.pi-p.1,p.2)

theorem orbitRev_smooth:ContDiff ℝ ∞ orbitRev:=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

theorem orbitRev_closed:MapsTo orbitRev closedOrbitRect2 closedOrbitRect2:=by
  intro p h
  change Real.pi-p.1∈Icc 0 Real.pi ∧ p.2∈Icc 0 Real.pi
  exact ⟨⟨by linarith [h.1.2],by linarith [h.1.1]⟩,h.2⟩

theorem even_comp {f:OrbitPlane→ℝ}(h:IsReflectedEven2D f):IsReflectedEven2D (f∘orbitRev):=by
  intro x y
  change f (Real.pi-(-x),y)=f (Real.pi-x,y) ∧
    f (Real.pi-(2*Real.pi-x),y)=f (Real.pi-x,y) ∧
    f (Real.pi-x,-y)=f (Real.pi-x,y) ∧
    f (Real.pi-x,2*Real.pi-y)=f (Real.pi-x,y)
  refine ⟨?_,?_,(h (Real.pi-x) y).2.2.1,(h (Real.pi-x) y).2.2.2⟩
  · rw [show Real.pi-(-x)=2*Real.pi-(Real.pi-x) by ring]
    exact (h (Real.pi-x) y).2.1
  · rw [show Real.pi-(2*Real.pi-x)=-(Real.pi-x) by ring]
    exact (h (Real.pi-x) y).1

theorem source_metric_eq (S:Space):
    conformalCircularMetric4 S.μ (S.u₀∘orbitRev) (S.v₀∘orbitRev) (S.a∘orbitRev)
      (S.drag∘orbitRev)=reflectedMetric S.metric4:=by
  funext q
  ext i j
  rw [reflected_entry,rev_apply]
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.metric4
  unfold conformalCircularMetric4 circularMetricSqMat4
  simp only [Function.comp_apply,orbitRev,Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [sign,Real.sin_pi_sub] <;> ring

def swap(S:Space):Space where
  Λ:=S.Λ
  μ:=S.μ
  u₀:=S.u₀∘orbitRev
  v₀:=S.v₀∘orbitRev
  a:=S.a∘orbitRev
  drag:=S.drag∘orbitRev
  Λ_pos:=S.Λ_pos
  μ_pos:=S.μ_pos
  u₀_smooth:=S.u₀_smooth.comp orbitRev_smooth
  v₀_smooth:=S.v₀_smooth.comp orbitRev_smooth
  a_smooth:=S.a_smooth.comp orbitRev_smooth
  drag_smooth:=S.drag_smooth.comp orbitRev_smooth
  u₀_reflected:=even_comp S.u₀_reflected
  v₀_reflected:=even_comp S.v₀_reflected
  a_reflected:=even_comp S.a_reflected
  drag_reflected:=even_comp S.drag_reflected
  quotient_pos:=fun p hp=>S.quotient_pos (orbitRev p) (orbitRev_closed hp)
  strut_free_axes:=by
    intro x hx
    have h:Real.pi-x∈Icc 0 Real.pi:=⟨by linarith [hx.2],by linarith [hx.1]⟩
    exact S.strut_free_axes (Real.pi-x) h
  einstein_de_sitter:=by
    dsimp only
    intro q h i j
    rw [source_metric_eq,ricci_reflected,reflected_entry,S.einstein_de_sitter _ (rev_maps h)]
    ring

theorem swapped_U(S:Space)(p:OrbitPlane):(swap S).U p=S.U (orbitRev p):=by
  change Real.sin p.1*S.u₀ (orbitRev p)=Real.sin (Real.pi-p.1)*S.u₀ (orbitRev p)
  rw [Real.sin_pi_sub]

theorem swapped_V(S:Space)(p:OrbitPlane):(swap S).V p=S.V (orbitRev p):=rfl

theorem swapped_areaLeft(S:Space):(swap S).horizonAreaLeft=S.horizonAreaRight:=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaLeft TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaRight
  simp only [swapped_V,orbitRev,sub_zero]
  have h:(fun y:ℝ=>S.V (Real.pi,y)*Real.exp ((swap S).a (0,y)))=
      fun y=>S.V (Real.pi,y)*Real.exp (S.a (Real.pi,y)):=by
    funext y
    change _*Real.exp (S.a (Real.pi-0,y))=_
    rw [sub_zero]
  rw [h]

theorem swapped_areaRight(S:Space):(swap S).horizonAreaRight=S.horizonAreaLeft:=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaRight TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaLeft
  simp only [swapped_V,orbitRev,sub_self]
  have h:(fun y:ℝ=>S.V (0,y)*Real.exp ((swap S).a (Real.pi,y)))=
      fun y=>S.V (0,y)*Real.exp (S.a (0,y)):=by
    funext y
    change _*Real.exp (S.a (Real.pi-Real.pi,y))=_
    rw [sub_self]
  rw [h]

theorem swapped_gravityLeft(S:Space):surfaceGravityProfile (swap S) (0,0)=
    surfaceGravityProfile S (Real.pi,0):=by
  change S.u₀ (Real.pi-0,0)*Real.exp (-S.a (Real.pi-0,0))*S.μ⁻¹=_
  rw [sub_zero]
  rfl

theorem swapped_gravityRight(S:Space):surfaceGravityProfile (swap S) (Real.pi,0)=
    surfaceGravityProfile S (0,0):=by
  change S.u₀ (Real.pi-Real.pi,0)*Real.exp (-S.a (Real.pi-Real.pi,0))*S.μ⁻¹=_
  rw [sub_self]
  rfl

theorem swapped_ratio(S:Space):CanonicalFlux.actualRatio (swap S)=(CanonicalFlux.actualRatio S)⁻¹:=by
  unfold CanonicalFlux.actualRatio CanonicalFlux.fluxLeft CanonicalFlux.fluxRight
  rw [swapped_areaLeft,swapped_areaRight,swapped_gravityLeft,swapped_gravityRight,inv_div]

theorem orbit_derivative_rev {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(x y:ℝ):
    pderivOrbitX (f∘orbitRev) (x,y)= -pderivOrbitX f (Real.pi-x,y):=by
  have h:HasDerivAt (fun t:ℝ=>Real.pi-t) (-1) x:=by
    simpa using (hasDerivAt_const x Real.pi).fun_sub (hasDerivAt_id x)
  have A:= (sliceX_hasDeriv hf (Real.pi-x) y).comp x h
  have B:=sliceX_hasDeriv (hf.comp orbitRev_smooth) x y
  change HasDerivAt (fun t=>f (Real.pi-t,y)) _ x at A B
  have e:=B.unique A
  change pderivOrbitX (f∘orbitRev) (x,y)=pderivOrbitX f (Real.pi-x,y)*(-1) at e
  rw [e]
  ring

theorem swapped_komar(S:Space)(x:ℝ):
    (swap S).komarAngularMomentumSlice x= -S.komarAngularMomentumSlice (Real.pi-x):=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.komarAngularMomentumSlice
  have h:(fun y=>(swap S).μ⁻¹*((swap S).V (x,y))^3/(swap S).U (x,y)*
      pderivOrbitX (swap S).drag (x,y))=
      fun y=> -(S.μ⁻¹*(S.V (Real.pi-x,y))^3/S.U (Real.pi-x,y)*
      pderivOrbitX S.drag (Real.pi-x,y)):=by
    funext y
    rw [swapped_U,swapped_V]
    change S.μ⁻¹*(S.V (Real.pi-x,y))^3/S.U (Real.pi-x,y)*
      pderivOrbitX (S.drag∘orbitRev) (x,y)=_
    rw [orbit_derivative_rev S.drag_smooth]
    ring
  rw [h,intervalIntegral.integral_neg]
  ring

theorem rev_axial(q:Vec4)(θ:ℝ):rev (axialShift4 θ q)=axialShift4 θ (rev q):=by
  rw [rev_apply,rev_apply]
  ext i
  fin_cases i <;> simp [axialShift4]

theorem rev_time(q:Vec4)(τ:ℝ):rev (timeShift4 τ q)=timeShift4 τ (rev q):=by
  rw [rev_apply,rev_apply]
  ext i
  fin_cases i <;> simp [timeShift4]

theorem jac_comp_rev (F:Vec4→Vec4)(q:Vec4):
    jacobianMat4 (F∘rev) q=jacobianMat4 F (rev q)*D:=by
  ext i j
  change pderiv4 j ((fun z=>F z i)∘rev) q=_
  rw [derivative_comp]
  unfold D
  rw [mul_diagonal]
  change _=pderiv4 j (fun z=>F z i) (rev q)*sign j
  ring

theorem D_transpose:D.transpose=D:=by
  ext i j
  unfold D
  rw [transpose_apply]
  by_cases h:i=j
  · subst j;rfl
  · simp [h,Ne.symm h]

/-- Genuine equivariant isometry of the horizon-reversed source. -/
def swappedIsometry {S:Space}{Ω:Set Vec4}{g:Sym2Field4}
    (A:IsEquivariantlyIsometricTo4 S Ω g):
    IsEquivariantlyIsometricTo4 (swap S) Ω g where
  s:=A.s
  B:=A.B
  s_pos:=A.s_pos
  Υ:=A.Υ∘rev
  Υ_inv:=rev∘A.Υ_inv
  Υ_smooth:=fun i=>(A.Υ_smooth i).comp rev_smooth.contDiffOn rev_maps
  Υ_inv_smooth:=contDiffOn_pi.mp (rev_smooth.contDiffOn.comp (contDiffOn_pi.mpr A.Υ_inv_smooth)
    A.Υ_inv_maps)
  Υ_maps:=A.Υ_maps.comp rev_maps
  Υ_inv_maps:=rev_maps.comp A.Υ_inv_maps
  Υ_left_inv:=by intro q h;change rev (A.Υ_inv (A.Υ (rev q)))=q;rw [A.Υ_left_inv _ (rev_maps h),rev_rev]
  Υ_right_inv:=by intro q h;change A.Υ (rev (rev (A.Υ_inv q)))=q;rw [rev_rev,A.Υ_right_inv _ h]
  axial_equivariant:=by intro θ q h;change A.Υ (rev (axialShift4 θ q))=_;rw [rev_axial,A.axial_equivariant _ _ (rev_maps h)];rfl
  stationary_equivariant:=by intro τ q h;change A.Υ (rev (timeShift4 τ q))=_;rw [rev_time,A.stationary_equivariant _ _ (rev_maps h)];rfl
  metric_pullback_eq:=by
    intro q h
    change pullbackSym2_4 (A.Υ∘rev) g q=conformalCircularMetric4 S.μ
      (S.u₀∘orbitRev) (S.v₀∘orbitRev) (S.a∘orbitRev) (S.drag∘orbitRev) q
    rw [source_metric_eq]
    unfold pullbackSym2_4 reflectedMetric
    rw [jac_comp_rev,Matrix.transpose_mul,D_transpose]
    change D*(jacobianMat4 A.Υ (rev q)).transpose*g (A.Υ (rev q))*
      (jacobianMat4 A.Υ (rev q)*D)=D*S.metric4 (rev q)*D
    simp only [Matrix.mul_assoc]
    rw [←A.metric_pullback_eq _ (rev_maps h)]
    unfold pullbackSym2_4
    simp only [Matrix.mul_assoc]

end TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal
