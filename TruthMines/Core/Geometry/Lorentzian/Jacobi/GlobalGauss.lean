module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate

/-! # Gauss's lemma on the full maximal exponential domain

Unlike the local normal-coordinate Gauss lemma, this theorem does not
require the exponential to be a local diffeomorphism at the given
vector. In particular it remains valid at conjugate points. The
argument uses the tangential component of the genuine velocity
variation established in this chapter.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.Jacobi
open GeodesicExponential GeodesicFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (g : PseudoRiemannianMetric 𝓘(ℝ,E) M)
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)

/-- The radial differential of the full genuine exponential is the
terminal velocity of the actual affine geodesic. -/
theorem exponential_radial_velocity (u : TM) (hu : u ∈ exponentialDomain D hreg) :
    mfderiv I₀ I₀ (fiberExponential D hreg u.1) (u.2 : E) u.2 =
      curveVelocity (I := I₀) (maximalGeodesic D hreg u) 1 := by
  let v : E := u.2
  let f := fiberExponential D hreg u.1
  let γ := maximalGeodesic D hreg u
  let line := fun s : ℝ => s • v
  have hl : HasDerivAt line v 1 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (1:ℝ)).smul_const v
  have hF : ContMDiffAt I₀ I₀ ∞ f (line 1) := by
    simpa only [line,one_smul] using fiberExponential_smoothAt D hreg u.1 (v := v) hu
  have hf := mfderiv_comp (1:ℝ) (hF.mdifferentiableAt (by simp))
    hl.differentiableAt.mdifferentiableAt
  have ev : f ∘ line =ᶠ[𝓝 (1:ℝ)] γ := by
    filter_upwards [(geodesicTimeDomain_open D hreg u).mem_nhds hu] with s hs
    exact (exponential_radial D hreg u hs).2
  change mfderiv I₀ I₀ f v v = mfderiv 𝓘(ℝ,ℝ) I₀ γ 1 (1:ℝ)
  have dline : (mfderiv 𝓘(ℝ,ℝ) I₀ line 1 (1:ℝ) : E) = v := by
    rw [mfderiv_eq_fderiv,hl.hasFDerivAt.fderiv]
    change (1:ℝ) • v = v
    exact one_smul ℝ v
  have e := ev.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := I₀)
  have e' : (mfderiv 𝓘(ℝ,ℝ) I₀ (f ∘ line) 1 (1:ℝ) : E) =
      mfderiv 𝓘(ℝ,ℝ) I₀ γ 1 (1:ℝ) := by rw [e]; rfl
  rw [←e',hf]
  change mfderiv I₀ I₀ f v v = mfderiv I₀ I₀ f (line 1)
    (mfderiv 𝓘(ℝ,ℝ) I₀ line 1 (1:ℝ))
  rw [dline]
  exact congrArg (fun z : E => (mfderiv I₀ I₀ f z v : E)) (by simp [line] : v = line 1)

include htor in
/-- Global Gauss lemma: the differential of the actual maximal
exponential preserves the metric pairing with its radial vector,
everywhere in its true domain, including singular differentials and
null or zero radial vectors. -/
theorem global_gauss_lemma (met : g.Compatible D)
    (u : TM) (hu : u ∈ exponentialDomain D hreg) (w : E) :
    g.form (exponential D hreg u)
      (mfderiv I₀ I₀ (fiberExponential D hreg u.1) (u.2 : E) u.2)
      (mfderiv I₀ I₀ (fiberExponential D hreg u.1) (u.2 : E) w) =
        g.form u.1 u.2 w := by
  let γ := maximalGeodesic D hreg u
  let J := geodesicTimeDomain D hreg u
  obtain ⟨V,jac,v0,vd,v1⟩ := exponential_variational_jacobi D hreg htor u hu w
  have geo := (maximalGeodesic_spec D hreg u).1
  have aff := jacobi_tangential_affine g D hreg htor met geo
    (geodesicTimeDomain_open D hreg u) (geodesicTimeDomain_interval D hreg u) jac
    (geodesicTimeDomain_zero D hreg u) hu
  change g.form (γ 1) (V 1) (curveVelocity (I := I₀) γ 1) =
    g.form (γ 0) (V 0) (curveVelocity (I := I₀) γ 0) +
      ((1:ℝ)-0) * g.form (γ 0) (alongRate D γ V 0) (curveVelocity (I := I₀) γ 0) at aff
  have q0 : γ 0 = u.1 := by
    change ((maximalGeodesicFlow D hreg).flow 0 u).1 = u.1
    rw [(maximalGeodesicFlow D hreg).initial]
  have vel0 : (curveVelocity (I := I₀) γ 0 : E) = u.2 :=
    congrArg (fun q : TM => (q.2 : E)) (maximalGeodesic_initial D hreg u)
  rw [v0,map_zero,zero_apply,zero_add,sub_zero,one_mul,vd,vel0,q0] at aff
  rw [v1,←exponential_radial_velocity D hreg u hu] at aff
  change g.form (γ 1)
    (mfderiv I₀ I₀ (fiberExponential D hreg u.1) (u.2 : E) u.2)
    (mfderiv I₀ I₀ (fiberExponential D hreg u.1) (u.2 : E) w) = _
  exact (g.symmetric _ _ _).trans (aff.trans (g.symmetric _ _ _))

end TruthMines.Core.Geometry.Lorentzian.Jacobi
