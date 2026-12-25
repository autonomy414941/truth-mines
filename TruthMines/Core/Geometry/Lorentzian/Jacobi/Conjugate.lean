module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.InitialVariation

/-! # Conjugate points and the true exponential differential

A conjugate point is defined by a nontrivial native Jacobi field
vanishing at both endpoints. The classical criterion is that the
differential of the actual maximal exponential in its tangent fiber
is not injective. Variations of initial velocity identify the field
at time one with that genuine manifold differential.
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
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "I₂" => 𝓘(ℝ,ℝ × ℝ)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)

omit [T2Space M] in
/-- Smooth inclusion of an actual tangent fiber into the native tangent
bundle, with its original manifold structure. -/
theorem fiberEmbedding_smooth (p : M) :
    ContMDiff I₀ I₁ ∞ (fun v : E => (TotalSpace.mk' E p v : TM)) := by
  intro v
  rw [modelWithCornersSelf_prod]
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_const,?_⟩
  let c := chartAt E p
  have ev : (fun w : E => (trivializationAt E (TangentSpace I₀) p
      (TotalSpace.mk' E p w)).2) = (mvfderiv I₀ c p : E → E) := by
    funext w
    rw [AtlasConnection.mvfderiv_chart_trivialization p p (mem_chart_source E p)]
    exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt E (TangentSpace I₀) p) (mem_chart_source E p) w).symm
  change ContMDiffAt I₀ I₀ ∞ (fun w : E => (trivializationAt E (TangentSpace I₀) p
      (TotalSpace.mk' E p w)).2) v
  rw [ev]
  let L : E →L[ℝ] E := mvfderiv I₀ c p
  exact L.contDiff.contMDiff.contMDiffAt

/-- The actual exponential map restricted to a single tangent fiber. -/
def fiberExponential (p : M) (v : E) : M :=
  exponential D hreg (TotalSpace.mk' E p v)

theorem fiberExponential_smoothAt (p : M) {v : E}
    (hv : TotalSpace.mk' E p v ∈ exponentialDomain D hreg) :
    ContMDiffAt I₀ I₀ ∞ (fiberExponential D hreg p) v :=
  ((exponential_smooth D hreg).contMDiffAt ((exponentialDomain_open D hreg).mem_nhds hv)).comp v
    (fiberEmbedding_smooth p).contMDiffAt

/-- The initial curve keeps the event fixed and varies the actual
initial velocity by a straight line in the tangent fiber. -/
def velocityCurve (u : TM) (w : E) (s : ℝ) : TM :=
  let v : E := u.2
  TotalSpace.mk' E u.1 (v + s • w)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] [T2Space M] in
theorem velocityCurve_zero (u : TM) (w : E) : velocityCurve u w 0 = u := by
  have e : ((velocityCurve u w 0).2 : E) = u.2 := by simp [velocityCurve]
  exact TotalSpace.ext rfl (heq_of_eq e)

omit [T2Space M] in
theorem velocityCurve_smooth (u : TM) (w : E) :
    ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ (velocityCurve u w) := by
  let v : E := u.2
  have hl : ContDiff ℝ ∞ (fun s : ℝ => v + s • w) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (fiberEmbedding_smooth u.1).comp hl.contMDiff

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem velocityCurve_chart_rate (u : TM) (w : E) :
    HasDerivAt (fun s => chartAt (E × E) u (velocityCurve u w s))
      (0,mvfderiv I₀ (chartAt E u.1) u.1 w) 0 := by
  let c := chartAt E u.1
  let L : E →L[ℝ] E := mvfderiv I₀ c u.1
  let v : E := u.2
  have e : (fun s => chartAt (E × E) u (velocityCurve u w s)) =
      fun s => (c u.1,L (v + s • w)) := by
    funext s
    exact tangent_chart_formula u (velocityCurve u w s) (mem_chart_source E u.1)
  have hv : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
  have hr := L.hasFDerivAt.comp_hasDerivAt 0 hv
  rw [e]
  exact (hasDerivAt_const (0:ℝ) (c u.1)).prodMk hr

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I₀ ∞ M] in
theorem variationField_slice (α : ℝ × ℝ → M) (t : ℝ)
    (h : ContMDiffAt I₂ I₀ ∞ α (t,0)) :
    (variationField α t : E) = curveVelocity (I := I₀) (fun s => α (t,s)) 0 := by
  have line : HasDerivAt (fun s : ℝ => (t,s)) ((0:ℝ),(1:ℝ)) 0 :=
    (hasDerivAt_const (0:ℝ) t).prodMk (hasDerivAt_id (0:ℝ))
  have e := mfderiv_comp 0 (h.mdifferentiableAt (by simp))
    line.differentiableAt.mdifferentiableAt
  unfold variationField curveVelocity
  change _ = mfderiv 𝓘(ℝ,ℝ) I₀ (α ∘ fun s => (t,s)) 0 (1:ℝ)
  rw [e,mfderiv_eq_fderiv,line.hasFDerivAt.fderiv]
  simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply]
  rfl

/-- For each tangent direction, varying the initial velocity gives a
Jacobi field on the complete maximal interval, with initial value zero,
initial covariant derivative given by that direction, and value at one
equal to the actual fiber-exponential differential. -/
theorem exponential_variational_jacobi (u : TM) (hu : u ∈ exponentialDomain D hreg) (w : E) :
    ∃ V : (t : ℝ) → TangentSpace I₀ (maximalGeodesic D hreg u t),
      IsJacobiOn D hreg htor (maximalGeodesic D hreg u) V (geodesicTimeDomain D hreg u) ∧
      (V 0 : E) = 0 ∧
      (alongRate D (maximalGeodesic D hreg u) V 0 : E) = w ∧
      (V 1 : E) = mfderiv I₀ I₀ (fiberExponential D hreg u.1) (u.2 : E) w := by
  let β := velocityCurve u w
  let α := phaseVariation D hreg β
  let U := phaseVariationDomain D hreg β (univ : Set ℝ)
  have var := phaseVariation_isVariation D hreg β isOpen_univ (velocityCurve_smooth u w).contMDiffOn
  have cent := phaseVariation_center D hreg u β (velocityCurve_zero u w) (mem_univ (0:ℝ))
  have data := phaseVariation_initial_data D hreg u β 0 w isOpen_univ (mem_univ _)
    (velocityCurve_zero u w) (velocityCurve_smooth u w).contMDiffOn (by
      dsimp only
      simp only [map_zero,zero_apply,sub_zero]
      exact velocityCurve_chart_rate u w)
  have jac := variation_isJacobi D hreg htor var
  have ht : ((1:ℝ),(0:ℝ)) ∈ U := by
    refine ⟨mem_univ _,?_⟩
    change 1 ∈ geodesicTimeDomain D hreg (velocityCurve u w 0)
    rw [velocityCurve_zero]
    exact hu
  have he := variationField_slice α 1 (var.2.1.contMDiffAt (var.1.mem_nhds ht))
  let f := fiberExponential D hreg u.1
  let v : E := u.2
  have hF := fiberExponential_smoothAt D hreg u.1 (v := v) hu
  have line : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
  have hF' : ContMDiffAt I₀ I₀ ∞ f (v + (0:ℝ) • w) := by simpa only [zero_smul,add_zero] using hF
  have ep := mfderiv_comp (0:ℝ) (hF'.mdifferentiableAt (by simp)) line.differentiableAt.mdifferentiableAt
  have ev : (variationField α 1 : E) = mfderiv I₀ I₀ f (u.2 : E) w := by
    rw [he]
    change mfderiv 𝓘(ℝ,ℝ) I₀ (f ∘ fun s : ℝ => v + s • w) 0 (1:ℝ) = _
    have dline : (mfderiv 𝓘(ℝ,ℝ) I₀ (fun s : ℝ => v+s•w) 0 (1:ℝ) : E) = w := by
      rw [mfderiv_eq_fderiv,line.hasFDerivAt.fderiv]
      change (1:ℝ) • w = w
      exact one_smul ℝ w
    rw [ep]
    change mfderiv I₀ I₀ f (v + (0:ℝ) • w)
      (mfderiv 𝓘(ℝ,ℝ) I₀ (fun s : ℝ => v+s•w) 0 (1:ℝ)) = _
    rw [dline]
    exact congrArg (fun z : E => (mfderiv I₀ I₀ f z w : E)) (by simp : v+(0:ℝ)•w = v)
  refine ⟨fun t => variationField α t,?_,data.1,?_,ev⟩
  · rw [←cent.1,←cent.2]
    exact jac
  · rw [←cent.1]
    exact data.2

omit [CompleteSpace E] [T2Space M] in
/-- The zero field has zero covariant derivative, on every curve. -/
theorem alongRate_zero (γ : ℝ → M) :
    alongRate D γ (fun _ => 0) = fun _ => 0 := by
  funext t
  have he : chartField (chartAt E (γ t)) γ (fun _ => 0) = fun _ => 0 := by
    funext s
    simp [chartField]
  simp [alongRate,he,AtlasChart.field,VectorField.mpullback]

omit [T2Space M] in
/-- The zero field is a native Jacobi field on any open smooth curve
interval. -/
theorem zero_isJacobi {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J)
    (hg : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J) :
    IsJacobiOn D hreg htor γ (fun _ => 0) J := by
  refine ⟨?_,?_⟩
  · intro t ht
    apply ContMDiffAt.contMDiffWithinAt
    apply smoothAt_of_chartField (hg.contMDiffAt (oJ.mem_nhds ht))
    have e : chartField (chartAt E (γ t)) γ (fun _ => 0) = fun _ => 0 := by
      funext s
      simp [chartField]
    rw [e]
    exact contDiffAt_const
  · intro t ht
    simp [jacobiForce,alongRate_zero]

omit [CompleteSpace E] [T2Space M] in
/-- If a field vanishes on an open neighborhood along the curve, its
covariant derivative there also vanishes. -/
theorem alongRate_zero_of_eqOn {γ : ℝ → M}
    {V : (s : ℝ) → TangentSpace I₀ (γ s)} {J : Set ℝ} (oJ : IsOpen J)
    {t : ℝ} (ht : t ∈ J) (hV : ∀ s ∈ J, V s = 0) :
    alongRate D γ V t = 0 := by
  let c := chartAt E (γ t)
  have e : chartField c γ V =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [oJ.mem_nhds ht] with s hs
    simp [chartField,hV s hs]
  have e0 : chartField c γ V t = 0 := e.eq_of_nhds
  have e' : deriv (chartField c γ V) t = 0 := by rw [e.deriv_eq,deriv_const]
  change AtlasChart.field c (deriv (chartField c γ V) t +
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
      (chartField c γ V t) (chartVelocity c γ t)) (γ t) = 0
  rw [e0,e']
  simp [AtlasChart.field,VectorField.mpullback]

/-- Conjugacy along the actual maximal geodesic at its time-one event,
defined solely by a nontrivial intrinsic Jacobi field with both endpoint
values zero. -/
def ConjugateAtOne (u : TM) : Prop :=
  ∃ V : (t : ℝ) → TangentSpace I₀ (maximalGeodesic D hreg u t),
    IsJacobiOn D hreg htor (maximalGeodesic D hreg u) V (geodesicTimeDomain D hreg u) ∧
      V 0 = 0 ∧ V 1 = 0 ∧ ∃ t ∈ geodesicTimeDomain D hreg u, V t ≠ 0

/-- The conjugate-point criterion on the full exponential domain:
the genuine differential loses rank precisely at the conjugate
points (Landsman, Proposition 5.11). No regularity of the exponential
differential or restriction to a normal neighborhood is assumed. -/
theorem conjugate_iff_exponential_singular (u : TM) (hu : u ∈ exponentialDomain D hreg) :
    ConjugateAtOne D hreg htor u ↔
      ¬ Function.Injective (mfderiv I₀ I₀ (fiberExponential D hreg u.1) (u.2 : E)) := by
  let γ := maximalGeodesic D hreg u
  let J := geodesicTimeDomain D hreg u
  let A := mfderiv I₀ I₀ (fiberExponential D hreg u.1) (u.2 : E)
  have oJ := geodesicTimeDomain_open D hreg u
  have ord := geodesicTimeDomain_interval D hreg u
  have hz := geodesicTimeDomain_zero D hreg u
  have geo := (maximalGeodesic_spec D hreg u).1
  constructor
  · rintro ⟨V,jac,h0,h1,t,ht,hne⟩ hinj
    let w : E := alongRate D γ V 0
    have wn : w ≠ 0 := by
      intro hw
      have e := jacobi_unique D hreg htor oJ ord geo jac (zero_isJacobi D hreg htor oJ geo.1) hz
        ⟨h0,by rw [alongRate_zero]; exact hw⟩
      exact hne (e t ht).1
    obtain ⟨W,jw,w0,w1,endw⟩ := exponential_variational_jacobi D hreg htor u hu w
    have e := jacobi_unique D hreg htor oJ ord geo jac jw hz ⟨h0.trans w0.symm,w1.symm⟩
    have az : A w = 0 := endw.symm.trans ((e 1 hu).1.symm.trans h1)
    exact wn (hinj (az.trans (map_zero A).symm))
  · intro hn
    have hex : ∃ w : E, w ≠ 0 ∧ A w = 0 := by
      change ¬ ∀ {x y : E}, A x = A y → x = y at hn
      push Not at hn
      obtain ⟨x,y,e,ne⟩ := hn
      exact ⟨x-y,sub_ne_zero.mpr ne,by rw [map_sub,e,sub_self]⟩
    obtain ⟨w,wn,az⟩ := hex
    obtain ⟨V,jac,v0,vd,v1⟩ := exponential_variational_jacobi D hreg htor u hu w
    refine ⟨V,jac,v0,v1.trans az,?_⟩
    by_contra! h
    exact wn (vd.symm.trans (alongRate_zero_of_eqOn D oJ hz h))

end TruthMines.Core.Geometry.Lorentzian.Jacobi
