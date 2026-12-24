module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Along
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The genuine Jacobi equation and the differential of the spray

The curvature equation is stated in the native tangent spaces. Its
equivalence to the coordinate linearized geodesic equation is a theorem,
not a definition of a substitute for Jacobi fields.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.Jacobi
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)

def jacobiForce (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I₀ (γ t))
    (t : ℝ) : TangentSpace I₀ (γ t) :=
  alongRate D γ (alongRate D γ V) t +
    CurvatureOperator.curvatureTensor D hreg htor (γ t)
      (V t) (curveVelocity (I := I₀) γ t) (curveVelocity (I := I₀) γ t)

/-- The classical second-order covariant Jacobi equation along
a genuine affine geodesic. This definition uses actual curvature. -/
def IsJacobiOn (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I₀ (γ t))
    (J : Set ℝ) : Prop :=
  SmoothOn γ V J ∧ ∀ t ∈ J, jacobiForce D hreg htor γ V t = 0

/-- The components of a tangent variation in the true chart phase
space: position components and their ordinary time derivative. -/
def chartPhase (c : OpenPartialHomeomorph M E) (γ : ℝ → M)
    (V : (t : ℝ) → TangentSpace I₀ (γ t)) (t : ℝ) : E × E :=
  (chartField c γ V t, deriv (chartField c γ V) t)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I₀ ∞ M] in
/-- Linearization of the existing geometric coordinate spray. -/
theorem spray_fderiv (Γ : E → E →L[ℝ] E →L[ℝ] E) (x v w k : E)
    (hΓ : DifferentiableAt ℝ Γ x) :
    fderiv ℝ (spray Γ) (x,v) (w,k) =
      (k,-(fderiv ℝ Γ x w v v + Γ x k v + Γ x v k)) := by
  have hi : HasFDerivAt Γ (fderiv ℝ Γ x) ((ContinuousLinearMap.fst ℝ E E) (x,v)) :=
    hΓ.hasFDerivAt
  have hG := HasFDerivAt.comp (f := (ContinuousLinearMap.fst ℝ E E : E × E → E)) (g := Γ) (x,v) hi (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have hV := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt (x := (x,v))
  have h := hV.prodMk (((hG.clm_apply hV).clm_apply hV).neg)
  change HasFDerivAt (spray Γ) _ (x,v) at h
  rw [h.fderiv]
  apply Prod.ext
  · rfl
  · change -(Γ x v k + (Γ x k + fderiv ℝ Γ x w v) v) = _
    simp only [add_apply]
    abel

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem derivative_eval (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {x : E} (hΓ : DifferentiableAt ℝ Γ x) (u v w : E) :
    fderiv ℝ (fun y => Γ y u v) x w = fderiv ℝ Γ x w u v := by
  have h := (hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const x (c := u))).clm_apply
    (hasFDerivAt_const x (c := v))
  rw [h.fderiv]
  simp

variable {γ : ℝ → M} {V : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)}
  {J : Set ℝ} {t : ℝ}

/-- The cancellation of the two connection-rate terms against curvature.
Both rates are calculated in one actual chart, and the curvature term
uses the true tensor's arbitrary-vector chart formula. -/
theorem jacobiForce_chart
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (geo : IsGeodesicOn D γ J) (oJ : IsOpen J) (hV : SmoothOn γ V J)
    (ht : t ∈ J) (hp : γ t ∈ c.source) :
    chartField c γ (jacobiForce D hreg htor γ V) t =
      deriv (deriv (chartField c γ V)) t +
      fderiv ℝ (fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y))
        (c (γ t)) (chartField c γ V t) (chartVelocity c γ t) (chartVelocity c γ t) +
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
        (deriv (chartField c γ V) t) (chartVelocity c γ t) +
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
        (chartVelocity c γ t) (deriv (chartField c γ V) t) := by
  let Γ := fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
  let x := c (γ t)
  let W := chartField c γ V
  let A := chartVelocity c γ
  let w := W t
  let v := A t
  let k := deriv W t
  have hγ := geo.1.contMDiffAt (oJ.mem_nhds ht)
  have hJ := hV.contMDiffAt (oJ.mem_nhds ht)
  have hx := c.map_source hp
  have hΓ : DifferentiableAt ℝ Γ x := ((chartSymbol_smooth (Module.finBasis ℝ E) c hc D hreg).contDiffAt
    (c.open_target.mem_nhds hx)).differentiableAt (by simp)
  have gpoint : AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t) = Γ x := by
    dsimp [Γ,x]
    rw [c.left_inv hp]
  have hW : ContDiffAt ℝ ∞ W t := chartField_smoothAt c hc hp hJ
  have hv : HasDerivAt A (-(Γ x v v)) t := by
    have h := geo.2 c hc t ht hp
    rwa [←AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) c hc D hp,gpoint] at h
  have hpos : HasDerivAt (fun s => c (γ s)) v t :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp) hγ
  have hΓcurve : HasDerivAt (fun s => Γ (c (γ s))) (fderiv ℝ Γ x v) t :=
    HasFDerivAt.comp_hasDerivAt (x := t) (f := fun s : ℝ => c (γ s)) (l := Γ) hΓ.hasFDerivAt hpos
  have hW' := (hW.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have rate := hW'.hasDerivAt.add ((hΓcurve.clm_apply
    (hW.differentiableAt (by simp)).hasDerivAt).clm_apply hv)
  have eg : (fun s => deriv W s + Γ (c (γ s)) (W s) (A s)) =ᶠ[𝓝 t]
      chartField c γ (alongRate D γ V) := by
    filter_upwards [oJ.mem_nhds ht,
      hγ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with s hs hh
    rw [alongRate_chart D c hc hh (geo.1.contMDiffAt (oJ.mem_nhds hs))
      (hV.contMDiffAt (oJ.mem_nhds hs))]
    dsimp [Γ,W,A]
    rw [c.left_inv hh]
  have hQ := (rate.congr_of_eventuallyEq eg.symm).deriv
  have second := alongRate_chart D c hc hp hγ
    ((alongRate_smoothOn D hreg oJ geo.1 hV).contMDiffAt (oJ.mem_nhds ht))
  rw [hQ,alongRate_chart D c hc hp hγ hJ,gpoint] at second
  have fieldW : AtlasChart.field c w (γ t) = V t := by
    apply (AtlasChart.deriv_invertible c hc hp).injective
    rw [AtlasChart.push_field c hc _ hp]
    rfl
  have fieldA : AtlasChart.field c v (γ t) = curveVelocity (I := I₀) γ t := by
    apply (AtlasChart.deriv_invertible c hc hp).injective
    rw [AtlasChart.push_field c hc _ hp]
    rfl
  have curv := AtlasChart.curvatureTensor_chart (Module.finBasis ℝ E) c hc D hreg htor hp w v v
  rw [fieldW,fieldA,gpoint,derivative_eval Γ hΓ,derivative_eval Γ hΓ] at curv
  change _ = fderiv ℝ Γ x w v v - fderiv ℝ Γ x v v w +
    Γ x (Γ x v v) w - Γ x (Γ x v w) v at curv
  have sym (a b : E) : Γ x a b = Γ x b a := by
    rw [←gpoint]
    exact AtlasChart.connectionSymbol_symmetric D htor c hc hp a b
  have esym : (fun y => Γ y w v) =ᶠ[𝓝 x] fun y => Γ y v w := by
    filter_upwards [c.open_target.mem_nhds hx] with y hy
    exact AtlasChart.connectionSymbol_symmetric D htor c hc (c.map_target hy) w v
  have dsym : fderiv ℝ Γ x v w v = fderiv ℝ Γ x v v w := by
    rw [←derivative_eval Γ hΓ,←derivative_eval Γ hΓ,esym.fderiv_eq]
  unfold chartField jacobiForce
  rw [map_add]
  change chartField c γ (alongRate D γ (alongRate D γ V)) t + _ = _
  rw [second,curv,gpoint]
  change deriv (deriv W) t +
      ((fderiv ℝ Γ x v w + Γ x k) v + Γ x w (-(Γ x v v))) +
      Γ x (k + Γ x w v) v +
      (fderiv ℝ Γ x w v v - fderiv ℝ Γ x v v w + Γ x (Γ x v v) w -
        Γ x (Γ x v w) v) =
    deriv (deriv W) t + fderiv ℝ Γ x w v v + Γ x k v + Γ x v k
  simp only [add_apply,map_add,map_neg]
  rw [dsym,sym w (Γ x v v),sym w v,sym v k]
  abel

/-- The intrinsic Jacobi equation is equivalent to the derivative of
the actual first-order geodesic spray at any parameter in any chart. -/
theorem jacobi_iff_linearized
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (geo : IsGeodesicOn D γ J) (oJ : IsOpen J) (hV : SmoothOn γ V J)
    (ht : t ∈ J) (hp : γ t ∈ c.source) :
    jacobiForce D hreg htor γ V t = 0 ↔
      HasDerivAt (chartPhase c γ V)
        (fderiv ℝ (spray (fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)))
          (c (γ t),chartVelocity c γ t) (chartPhase c γ V t)) t := by
  let Γ := fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
  let W := chartField c γ V
  have hW : ContDiffAt ℝ ∞ W t :=
    chartField_smoothAt c hc hp (hV.contMDiffAt (oJ.mem_nhds ht))
  have h1 := (hW.differentiableAt (by simp)).hasDerivAt
  have h2 := ((hW.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hphase : HasDerivAt (chartPhase c γ V) (deriv W t,deriv (deriv W) t) t :=
    h1.prodMk h2
  have hg := ((chartSymbol_smooth (Module.finBasis ℝ E) c hc D hreg).contDiffAt
    (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have hcalc := jacobiForce_chart D hreg htor c hc geo oJ hV ht hp
  have gp : AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t) = Γ (c (γ t)) := by
    dsimp [Γ]
    rw [c.left_inv hp]
  rw [gp] at hcalc
  rw [spray_fderiv Γ _ _ _ _ hg]
  have zero_iff : jacobiForce D hreg htor γ V t = 0 ↔
      chartField c γ (jacobiForce D hreg htor γ V) t = 0 := by
    constructor
    · intro h
      simp [chartField,h]
    · intro h
      apply (AtlasChart.deriv_invertible c hc hp).injective
      change mvfderiv I₀ c (γ t) (jacobiForce D hreg htor γ V t) = mvfderiv I₀ c (γ t) 0
      rw [map_zero]
      exact h
  rw [zero_iff,hcalc]
  constructor
  · intro h
    have e : deriv (deriv W) t = -(fderiv ℝ Γ (c (γ t)) (W t)
        (chartVelocity c γ t) (chartVelocity c γ t) +
      Γ (c (γ t)) (deriv W t) (chartVelocity c γ t) +
      Γ (c (γ t)) (chartVelocity c γ t) (deriv W t)) := by
      rw [← add_eq_zero_iff_eq_neg]
      simpa only [add_assoc] using h
    rw [e] at hphase
    exact hphase
  · intro h
    have e := congrArg Prod.snd (hphase.unique h)
    change deriv (deriv W) t = -(fderiv ℝ Γ (c (γ t)) (W t)
        (chartVelocity c γ t) (chartVelocity c γ t) +
      Γ (c (γ t)) (deriv W t) (chartVelocity c γ t) +
      Γ (c (γ t)) (chartVelocity c γ t) (deriv W t)) at e
    rw [e]
    abel

end TruthMines.Core.Geometry.Lorentzian.Jacobi
