module

public import TruthMines.Results.KerrDeSitterUniqueness.CyclicJets
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The horizon dragging equation and its genuine regularization

The cyclic Einstein equation becomes a divergence. At a horizon,
multiply this equation by the vanishing signed lapse coordinate.
Its remaining tangential divergence is zero and the axial radius
forces the integration constant to vanish. Consequently the
horizon angular velocity is constant, without presupposing it. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

abbrev weight (S:Space) (p:OrbitPlane) := S.V p^3/S.U p

theorem orbD_mul_at {F H:OrbitPlane→ℝ} {p:OrbitPlane}
    (hF:DifferentiableAt ℝ F p)(hH:DifferentiableAt ℝ H p)(a:OrbitSlot):
    orbD a (fun z=>F z*H z) p = orbD a F p*H p+F p*orbD a H p := by
  change fderiv ℝ (F*H) p (planarBasis a)=_
  rw [(hF.hasFDerivAt.mul hH.hasFDerivAt).fderiv]
  simp [orbD]
  ring

theorem orbD_div_at {F H:OrbitPlane→ℝ} {p:OrbitPlane}
    (hF:DifferentiableAt ℝ F p)(hH:DifferentiableAt ℝ H p)(hn:H p≠0)(a:OrbitSlot):
    orbD a (fun z=>F z/H z) p = (orbD a F p*H p-F p*orbD a H p)/(H p)^2 := by
  have HI:HasFDerivAt (fun z=> (H z)⁻¹) ((-((H p)^2)⁻¹) • fderiv ℝ H p) p := by
    exact (hasDerivAt_inv hn).comp_hasFDerivAt p hH.hasFDerivAt
  have D:=hF.hasFDerivAt.fun_mul HI
  simp only [orbD,div_eq_mul_inv]
  rw [D.fderiv]
  simp
  field_simp [hn]
  ring

theorem weight_diff (S:Space) {p:OrbitPlane}(hp:p∈Exterior):
    DifferentiableAt ℝ (weight S) p := by
  change DifferentiableAt ℝ (fun q=>S.V q^3/S.U q) p
  simp only [div_eq_mul_inv]
  exact (((V_smooth S).pow 3).differentiable (by simp) p).mul
    ((hasDerivAt_inv (U_pos S hp).ne').differentiableAt.comp p ((U_smooth S).differentiable (by simp) p))

theorem dragging_divergence (S:Space) {p:OrbitPlane}(hp:p∈Exterior):
    S.μ⁻¹^2*orbD 0 (fun q=>weight S q*orbD 0 S.drag q) p+
      orbD 1 (fun q=>weight S q*orbD 1 S.drag q) p=0 := by
  have F(a:OrbitSlot):orbD a (fun q=>weight S q*orbD a S.drag q) p=
      weight S p*orbDD a a S.drag p+
      ((3*S.V p^2*orbD a S.V p*S.U p-S.V p^3*orbD a S.U p)/S.U p^2)*
        orbD a S.drag p := by
    rw [orbD_mul_at (weight_diff S hp) ((orbD_smooth S.drag_smooth a).differentiable (by simp) p)]
    change orbD a (fun q=>S.V q^3/S.U q) p*orbD a S.drag p+weight S p*orbDD a a S.drag p=_
    rw [orbD_div_at (((V_smooth S).pow 3).differentiable (by simp) p)
      ((U_smooth S).differentiable (by simp) p) (U_pos S hp).ne',
      orbD_pow (V_smooth S) 3]
    norm_num
    ring
  rw [F 0,F 1]
  have W:= (cyclic_reduced S hp).2.1
  have eq:
      S.μ⁻¹^2*(weight S p*orbDD 0 0 S.drag p+
        ((3*S.V p^2*orbD 0 S.V p*S.U p-S.V p^3*orbD 0 S.U p)/S.U p^2)*orbD 0 S.drag p)+
      (weight S p*orbDD 1 1 S.drag p+
        ((3*S.V p^2*orbD 1 S.V p*S.U p-S.V p^3*orbD 1 S.U p)/S.U p^2)*orbD 1 S.drag p)=
        weight S p*(lap S.μ S.drag p+3*dot S.μ S.V S.drag p/S.V p-dot S.μ S.U S.drag p/S.U p) := by
    unfold weight lap dot
    field_simp [(U_pos S hp).ne',(V_pos S hp).ne']
    ring
  rw [eq,W,mul_zero]

def dragXQuotient (S:Space) := smoothSinQuotientX (orbD 0 S.drag)

theorem dragXQuotient_smooth (S:Space):
    ContDiff ℝ ∞ (dragXQuotient S) :=
  smooth_sin_quotient_x (orbD_smooth S.drag_smooth 0)
    (fun _ h=>reflected_derivativeX_zero S.drag_smooth S.drag_reflected h)

theorem dragX_factor (S:Space) (p:OrbitPlane) :
    orbD 0 S.drag p=Real.sin p.1*dragXQuotient S p :=
  smooth_sin_factor (fun _ h=>reflected_derivativeX_zero S.drag_smooth S.drag_reflected h) p

def regularDragFluxX (S:Space)(p:OrbitPlane):ℝ :=
  S.V p^3/S.u₀ p*dragXQuotient S p

def regularDragFluxY (S:Space)(p:OrbitPlane):ℝ :=
  S.V p^3/S.u₀ p*orbD 1 S.drag p

theorem regularDragFluxX_smooth (S:Space):
    ContDiff ℝ ∞ (regularDragFluxX S) :=
  (((V_smooth S).pow 3).div S.u₀_smooth (fun p=>(uProfile_pos S p).ne')).mul
    (dragXQuotient_smooth S)

theorem regularDragFluxY_smooth (S:Space):
    ContDiff ℝ ∞ (regularDragFluxY S) :=
  (((V_smooth S).pow 3).div S.u₀_smooth (fun p=>(uProfile_pos S p).ne')).mul
    (orbD_smooth S.drag_smooth 1)

theorem regularDragFluxX_eq (S:Space){p:OrbitPlane}(hp:p∈Exterior):
    weight S p*orbD 0 S.drag p=regularDragFluxX S p := by
  rw [dragX_factor]
  unfold weight regularDragFluxX TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  field_simp [(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne',(uProfile_pos S p).ne']

theorem regularDragFluxY_eq (S:Space){p:OrbitPlane}(hp:p∈Exterior):
    Real.sin p.1*(weight S p*orbD 1 S.drag p)=regularDragFluxY S p := by
  unfold weight regularDragFluxY TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  field_simp [(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne',(uProfile_pos S p).ne']

theorem horizon_regularized_divergence (S:Space) (p:OrbitPlane) (hp:p∈closedOrbitRect2):
    Real.sin p.1*S.μ⁻¹^2*orbD 0 (regularDragFluxX S) p+
      orbD 1 (regularDragFluxY S) p=0 := by
  let fs:=fun p:OrbitPlane=>Real.sin p.1*S.μ⁻¹^2*orbD 0 (regularDragFluxX S) p+
        orbD 1 (regularDragFluxY S) p
  have F:ContDiff ℝ ∞ fs:=
    (((Real.contDiff_sin.comp contDiff_fst).mul contDiff_const).mul
      (orbD_smooth (regularDragFluxX_smooth S) 0)).add
          (orbD_smooth (regularDragFluxY_smooth S) 1)
  have eq:EqOn fs (fun _=>0) Exterior := by
    intro q hq
    have A:(fun q=>weight S q*orbD 0 S.drag q)=ᶠ[𝓝 q] regularDragFluxX S:=
      Filter.eventually_of_mem ((regularBlocks S).isOpen.mem_nhds hq) (fun z hz=>regularDragFluxX_eq S hz)
    have B:(fun q=>Real.sin q.1*(weight S q*orbD 1 S.drag q))=ᶠ[𝓝 q] regularDragFluxY S:=
      Filter.eventually_of_mem ((regularBlocks S).isOpen.mem_nhds hq) (fun z hz=>regularDragFluxY_eq S hz)
    have a:orbD 0 (fun q=>weight S q*orbD 0 S.drag q) q=orbD 0 (regularDragFluxX S) q:=
      congrArg (fun F:OrbitPlane→L[ℝ]ℝ=>F (planarBasis 0)) A.fderiv_eq
    have b:orbD 1 (fun q=>Real.sin q.1*(weight S q*orbD 1 S.drag q)) q=orbD 1 (regularDragFluxY S) q:=
      congrArg (fun F:OrbitPlane→L[ℝ]ℝ=>F (planarBasis 1)) B.fderiv_eq
    have dSin:orbD 1 (fun p:OrbitPlane=>Real.sin p.1) q=0:=by
      have D:=sliceY_hasDeriv (Real.contDiff_sin.comp contDiff_fst) q.1 q.2
      exact D.unique (hasDerivAt_const q.2 (Real.sin q.1))
    have hdSin:DifferentiableAt ℝ (fun z:OrbitPlane=>Real.sin z.1) q:=
      (Real.contDiff_sin.comp contDiff_fst : ContDiff ℝ ∞ (fun z:OrbitPlane=>Real.sin z.1)).differentiable (by simp) q
    have hdW:DifferentiableAt ℝ (fun z=>weight S z*orbD 1 S.drag z) q:=
      (weight_diff S hq).mul ((orbD_smooth S.drag_smooth 1).differentiable (by simp) q)
    rw [orbD_mul_at hdSin hdW,dSin,zero_mul,zero_add] at b
    have Z:=dragging_divergence S hq
    rw [a] at Z
    change Real.sin q.1*S.μ⁻¹^2*orbD 0 (regularDragFluxX S) q+
      orbD 1 (regularDragFluxY S) q=0
    rw [←b]
    linear_combination Real.sin q.1*Z
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have H := eq.of_subset_closure F.continuous.continuousOn continuous_const.continuousOn
    (show Exterior⊆closedOrbitRect2 from by rw [←cl];exact subset_closure)
    (by rw [cl])
  exact H hp

theorem horizon_drag_derivative_zero (S:Space) {x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Icc (0:ℝ) Real.pi):
    orbD 1 S.drag (x,y)=0 := by
  have sx:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  have xMem:x∈Icc (0:ℝ) Real.pi:=by
    rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have hzero(t:ℝ)(ht:t∈Icc (0:ℝ) Real.pi):orbD 1 (regularDragFluxY S) (x,t)=0:=by
    have E:=horizon_regularized_divergence S (x,t) ⟨xMem,ht⟩
    simpa [sx] using E
  have e:regularDragFluxY S (x,y)=regularDragFluxY S (x,0) :=
    constant_of_has_deriv_right_zero (f:=fun y=>regularDragFluxY S (x,y))
      (((regularDragFluxY_smooth S).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun t ht=>(hzero t (Ico_subset_Icc_self ht) ▸
        sliceY_hasDeriv (regularDragFluxY_smooth S) x t).hasDerivWithinAt) y hy
  have ez:regularDragFluxY S (x,0)=0:=by
    simp [regularDragFluxY,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  rw [ez] at e
  rcases eq_or_lt_of_le hy.1 with h0|h0
  · rw [←h0]
    exact reflected_derivativeY_zero S.drag_smooth S.drag_reflected (by simp)
  rcases eq_or_lt_of_le hy.2 with hπ|hπ
  · rw [hπ]
    exact reflected_derivativeY_zero S.drag_smooth S.drag_reflected (by simp)
  have V0:0<S.V (x,y):=mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ) (vProfile_pos S _)
  have W0:S.V (x,y)^3/S.u₀ (x,y)≠0:=div_ne_zero (pow_ne_zero _ V0.ne') (uProfile_pos S _).ne'
  exact (mul_eq_zero.mp e).resolve_left W0

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
