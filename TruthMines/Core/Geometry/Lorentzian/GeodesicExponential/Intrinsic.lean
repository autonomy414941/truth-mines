module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Realization
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Tactic.Linarith

/-! # Intrinsic exponential map near the zero vector

This constructs a smooth local diffeomorphism from the actual tangent
space at every point to the manifold, with identity differential and
actual affine geodesics realizing every initial tangent vector in its
source. It uses the existing smooth connection and real maximal-atlas
charts, without completeness or signature restrictions.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set Metric Bundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- The actual exponential on a small tangent ball, with the full radial
curve identity on affine times of absolute value at most one. The same
normalized spray supplies the endpoint, the tangent differential and the
radial curves; no separate normal-coordinate hypothesis is needed. -/
theorem geodesic_exp_radial_ball (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (p : M) :
    ∃ (exp : OpenPartialHomeomorph E M) (r : ℝ),
      0 < r ∧ exp.source = ball 0 r ∧ exp 0 = p ∧
      ContMDiffOn I₀ I₀ ∞ (exp : E → M) exp.source ∧
      ContMDiffOn I₀ I₀ ∞ (exp.symm : M → E) exp.target ∧
      mfderiv I₀ I₀ (exp : E → M) 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ v ∈ exp.source, ∃ γ : ℝ → M,
        IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧ γ 0 = p ∧
        (curveVelocity (I := I₀) γ 0 : E) = v ∧ γ 1 = exp v ∧
        ∀ t ∈ Icc (-1:ℝ) 1, γ t = exp (t • v) := by
  let b := Module.finBasis ℝ E
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  let Γ := fun y => AtlasChart.connectionSymbol b c D (c.symm y)
  have hSpray : ContDiffOn ℝ ∞ (spray Γ) (c.target ×ˢ (univ : Set E)) := chartSpray_smooth b c hc D hreg
  obtain ⟨F⟩ := exists_sprayFlow c.open_target hSpray (c.map_source hp)
  let τ := F.δ / 4
  have hτ : 0 < τ := by dsimp [τ]; linarith [F.δ_pos]
  have htime : 2*τ < F.δ := by dsimp [τ]; linarith [F.δ_pos]
  have ht : τ ∈ Ioo (-F.δ) F.δ := ⟨by linarith [F.δ_pos],by linarith⟩
  have hx : (c p,(0:E)) ∈ ball (c p,0) F.r := mem_ball_self F.r_pos
  obtain ⟨e,he,h0,e0,hsrc,htgt,hse,hsei⟩ :=
    F.endpoint_local_diffeomorphism c.open_target hSpray ht hτ.ne' hx
  let C : E →L[ℝ] E := mvfderiv I₀ c p
  have hC : C.IsInvertible := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
  obtain ⟨L,hL⟩ := hC
  let u : OpenPartialHomeomorph E E := L.toHomeomorph.toOpenPartialHomeomorph
  let exp : OpenPartialHomeomorph E M := (u.trans e).trans c.symm
  have heq (v : E) : exp v = c.symm (e (L v)) := rfl
  have hsrc' (v : E) : v ∈ exp.source ↔ L v ∈ e.source := by
    constructor
    · intro h
      exact h.1.2
    · intro h
      exact ⟨⟨trivial,h⟩,htgt (e.map_source h)⟩
  have h0exp : (0 : E) ∈ exp.source := (hsrc' 0).mpr (by rw [map_zero]; exact h0)
  have hexp0 : exp 0 = p := by
    rw [heq (0:E),map_zero,e0,c.left_inv hp]
  have hs (v : E) (hv : v ∈ exp.source) : ContMDiffAt I₀ I₀ ∞ exp v := by
    have hv' := (hsrc' v).mp hv
    have he' := (hse.contDiffAt (e.open_source.mem_nhds hv')).comp v L.contDiff.contDiffAt
    have hce := contMDiffAt_symm_of_mem_maximalAtlas hc (htgt (e.map_source hv'))
    change ContMDiffAt I₀ I₀ ∞ ((c.symm : E → M) ∘ ((e : E → E) ∘ (L : E → E))) v
    exact hce.comp v he'.contMDiffAt
  have hsi (q : M) (hq : q ∈ exp.target) : ContMDiffAt I₀ I₀ ∞ exp.symm q := by
    have hqc : q ∈ c.source := hq.1
    have hqe : c q ∈ e.target := hq.2.1
    have hce := contMDiffAt_of_mem_maximalAtlas hc hqc
    have hei := (hsei.contDiffAt (e.open_target.mem_nhds hqe)).contMDiffAt.comp q hce
    have hLsi : ContDiffAt ℝ ∞ (L.symm : E → E) (e.symm (c q)) := L.symm.contDiff.contDiffAt
    change ContMDiffAt I₀ I₀ ∞ ((L.symm : E → E) ∘ ((e.symm : E → E) ∘ (c : M → E))) q
    exact hLsi.contMDiffAt.comp q hei
  have hder : mfderiv I₀ I₀ (exp : E → M) 0 = ContinuousLinearMap.id ℝ E := by
    have hE : HasFDerivAt (e : E → E) (ContinuousLinearMap.id ℝ E) 0 := by
      rw [he]
      exact F.endpoint_hasFDerivAt_zero c.open_target hSpray ht hτ.ne' hx
    have hEL : HasFDerivAt (fun v : E => e (L v)) L.toContinuousLinearMap 0 := by
      have hE' : HasFDerivAt (e : E → E) (ContinuousLinearMap.id ℝ E) (L 0) := by simpa using hE
      simpa [Function.comp_def] using hE'.comp 0 L.toContinuousLinearMap.hasFDerivAt
    have hCE : MDifferentiableAt I₀ I₀ c.symm (e (L 0)) := by
      rw [map_zero,e0]
      exact (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)).mdifferentiableAt (by simp)
    change mfderiv I₀ I₀ (c.symm ∘ fun v : E => e (L v)) 0 = _
    rw [mfderiv_comp 0 hCE hEL.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hEL.fderiv]
    rw [map_zero,e0]
    have cMD : c.MDifferentiable I₀ I₀ :=
      ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
        fun q hq => (contMDiffAt_symm_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv I₀ I₀ c.symm (c p) (L v) = v
    rw [show L v = mfderiv I₀ I₀ c p v from DFunLike.congr_fun hL v]
    exact (cMD.mfderiv hp).left_inv v
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp exp.open_source 0 h0exp
  let ex := exp.restrOpen (ball 0 r) isOpen_ball
  have src : ex.source = ball 0 r := by
    change (exp.restrOpen (ball 0 r) isOpen_ball).source = _
    rw [OpenPartialHomeomorph.restrOpen_source,inter_eq_right.mpr hball]
  have exsub : ex.source ⊆ exp.source := src.symm ▸ hball
  refine ⟨ex,r,hr,src,hexp0,fun v hv => (hs v (exsub hv)).contMDiffWithinAt,
    fun q hq => (hsi q hq.1).contMDiffWithinAt,hder,?_⟩
  intro v hv
  have hv' := (hsrc' v).mp (exsub hv)
  let z : E × E := (c p,τ⁻¹ • L v)
  let γ : ℝ → M := fun t => c.symm (F.flow (τ*t) z).1
  have rr := realize_geodesic_explicit b c hc D F hτ htime (hsrc _ hv')
  change IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧ γ 0 = c.symm (c p) ∧
    chartVelocity c γ 0 = L v ∧ γ 1 = c.symm (F.endpoint τ (c p) (L v)) ∧ _ at rr
  obtain ⟨hgeo,hγ0,hvel,hγ1,_⟩ := rr
  rw [c.left_inv hp] at hγ0
  refine ⟨γ,hgeo,hγ0,?_,?_,?_⟩
  · apply L.injective
    have eC : (show E →L[ℝ] E from mvfderiv I₀ c (γ 0)) = C := by
      dsimp [C]
      rw [hγ0]
    have h' : C (curveVelocity (I := I₀) γ 0) = L v := by
      change (show E →L[ℝ] E from mvfderiv I₀ c (γ 0)) (curveVelocity (I := I₀) γ 0) = L v at hvel
      rw [eC] at hvel
      exact hvel
    exact (DFunLike.congr_fun hL (curveVelocity (I := I₀) γ 0)).trans h'
  · change γ 1 = exp v
    rw [heq v,he]
    exact hγ1
  · intro t ht'
    have habs : |t| ≤ 1 := abs_le.mpr ht'
    have vb : v ∈ ball (0:E) r := src ▸ hv
    have tvb : t • v ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs]
      rw [mem_ball,dist_zero_right] at vb
      exact (mul_le_of_le_one_left (norm_nonneg _) habs).trans_lt vb
    have htv := (hsrc' (t • v)).mp (hball tvb)
    have hz : z ∈ ball (c p,0) F.r := hsrc _ hv'
    have scale : scalePhase t z = (c p,τ⁻¹ • L (t • v)) := by
      ext <;> simp [scalePhase,z,smul_smul,mul_comm]
    have hscaled : scalePhase t z ∈ ball (c p,0) F.r := by
      rw [scale]
      exact hsrc _ htv
    have eq := F.scale_flow c.open_target hSpray hz habs hscaled ht
    rw [scale] at eq
    have fst := congrArg (fun w : E × E => w.1) eq
    change γ t = exp (t • v)
    rw [heq (t • v),he]
    exact congrArg c.symm (by simpa [γ,z,scalePhase,SprayFlow.endpoint,mul_comm t τ] using fst.symm)

/-- Intrinsic local exponential theorem for a smooth tangent connection.
The tangent fibre has its native model-space identification. Each image
is the unit-time endpoint of an affine geodesic defined on an open
interval containing the entire segment from time zero to one. -/
theorem geodesic_exp_local_diffeomorphism (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (p : M) :
    ∃ exp : OpenPartialHomeomorph E M,
      0 ∈ exp.source ∧ exp 0 = p ∧
      ContMDiffOn I₀ I₀ ∞ (exp : E → M) exp.source ∧
      ContMDiffOn I₀ I₀ ∞ (exp.symm : M → E) exp.target ∧
      mfderiv I₀ I₀ (exp : E → M) 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ v ∈ exp.source, ∃ γ : ℝ → M,
        IsGeodesicOn D γ (Ioo (-2:ℝ) 2) ∧ γ 0 = p ∧
        (curveVelocity (I := I₀) γ 0 : E) = v ∧ γ 1 = exp v := by
  obtain ⟨exp,r,hr,src,h0,sm,smi,d,rad⟩ := geodesic_exp_radial_ball D hreg p
  refine ⟨exp,src.symm ▸ mem_ball_self hr,h0,sm,smi,d,?_⟩
  intro v hv
  obtain ⟨γ,hγ,hγ0,hγv,hγ1,_⟩ := rad v hv
  exact ⟨γ,hγ,hγ0,hγv,hγ1⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
