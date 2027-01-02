/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveHopfRinow
public import TruthMines.Core.Geometry.Lorentzian.MGHD.ParallelFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Actual parallel normal frames and the Bonnet--Myers test fields

Parallel transport preserves the genuine positive metric by metric
compatibility. A unit tangent extends to a real orthonormal basis and
its parallel extension contains the true velocity. The Ricci contraction
is the genuine orthonormal trace. The sine fields of Taylor, Theorem
12.2, are smooth, proper, normal fields with their actual covariant
derivative. No index inequality or second variation is assumed here. -/

@[expose] public noncomputable section
open Set Filter Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.MGHD
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {E M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
attribute [local instance] tangentProductCharts tangentProductManifold
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)

/-- The actual parallel transport preserves any compatible metric,
without imposing the Lorentzian signature on the positive metric. -/
theorem positiveParallelTransport_preserves_metric
    (g:PseudoRiemannianMetric I₀ M)(D:Conn)(hm:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {γ:ℝ→M}{J:Set ℝ}(hJ:IsOpen J)(ord:J.OrdConnected)
    (hg:ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J){s t:ℝ}(hs:s∈J)(ht:t∈J)
    (u v:TangentSpace I₀ (γ s)):
    g.form (γ t) (parallelTransport D hreg γ hJ ord hg hs (t₁:=t) u)
      (parallelTransport D hreg γ hJ ord hg hs (t₁:=t) v)=g.form (γ s) u v:=by
  let U:=fun t=>parallelTransport D hreg γ hJ ord hg hs (t₁:=t) u
  let V:=fun t=>parallelTransport D hreg γ hJ ord hg hs (t₁:=t) v
  have hU:=parallelTransport_isParallel D hreg γ hJ ord hg hs u
  have hV:=parallelTransport_isParallel D hreg γ hJ ord hg hs v
  have hderiv:∀t∈J,HasDerivAt (fun q=>g.form (γ q) (U q) (V q)) 0 t:=fun t ht=>by
    have h:=Jacobi.metric_along_deriv g D hm (hg.contMDiffAt (hJ.mem_nhds ht))
      (hU.1.contMDiffAt (hJ.mem_nhds ht)) (hV.1.contMDiffAt (hJ.mem_nhds ht))
    simpa [hU.2 t ht,hV.2 t ht] using h
  have H:=hJ.is_const_of_deriv_eq_zero ord.isPreconnected
    (fun t ht=>(hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(hderiv t ht).deriv) ht hs
  simpa [U,V,parallelTransport_self D hreg γ hJ ord hg hs] using H

/-- In the actual positive Riemannian bundle the parallel transport
linear equivalence is an isometry for the original metric. -/
def positiveParallelTransport_isometry
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {γ:ℝ→M}{J:Set ℝ}(hJ:IsOpen J)(ord:J.OrdConnected)
    (hg:ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J){s t:ℝ}(hs:s∈J)(ht:t∈J):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    TangentSpace I₀ (γ s) ≃ₗᵢ[ℝ] TangentSpace I₀ (γ t):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  refine {toLinearEquiv:=parallelTransportEquiv D hreg γ hJ ord hg hs ht,norm_map':=fun v=>?_}
  let w:=parallelTransport D hreg γ hJ ord hg hs (t₁:=t) v
  change ‖w‖=‖v‖
  have h₁:=positiveRiemannian_norm_sq g hpos (γ t) w
  have h₂:=positiveRiemannian_norm_sq g hpos (γ s) v
  have H:=positiveParallelTransport_preserves_metric g D hm hreg hJ ord hg hs ht v v
  change g.form (γ t) w w=g.form (γ s) v v at H
  nlinarith [norm_nonneg w,norm_nonneg v]

/-- A genuine global unit-speed affine geodesic carries an actual
parallel orthonormal frame with distinguished vector equal to its
true tangent. -/
theorem positiveGeodesic_parallel_orthonormal_frame
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {γ:ℝ→M}(hg:IsGeodesicOn D γ univ)
    (hunit:∀t:ℝ,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1)
    (hn:0<Module.finrank ℝ E):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    ∃b:(t:ℝ)→OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I₀ (γ t)),
      (∀t:ℝ,b t ⟨0,hn⟩=curveVelocity (I:=I₀) γ t)∧
      ∀i:Fin (Module.finrank ℝ E),IsParallelOn D γ (fun t=>b t i) univ:=by
  classical
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let V:=curveVelocity (I:=I₀) γ
  let i₀:Fin (Module.finrank ℝ E):=⟨0,hn⟩
  let s:Set (Fin (Module.finrank ℝ E)):={i₀}
  let v:Fin (Module.finrank ℝ E)→TangentSpace I₀ (γ 0):=fun _=>V 0
  have ortho:Orthonormal ℝ (s.domRestrict v):=by
    rw [orthonormal_iff_ite]
    intro i j
    have he:i=j:=Subtype.ext ((mem_singleton_iff.mp i.2).trans (mem_singleton_iff.mp j.2).symm)
    rw [ite_eq_left he]
    change inner ℝ (V 0) (V 0)=1
    rw [positiveRiemannian_inner g hpos,hunit 0]
  have card:Module.finrank ℝ (TangentSpace I₀ (γ 0))=Fintype.card (Fin (Module.finrank ℝ E)):=by
    change Module.finrank ℝ E=Fintype.card (Fin (Module.finrank ℝ E))
    simp
  obtain ⟨b₀,hb₀⟩:=ortho.exists_orthonormalBasis_extension_of_card_eq card
  have bi:b₀ i₀=V 0:=hb₀ i₀ (mem_singleton _)
  let L(t:ℝ):TangentSpace I₀ (γ 0) ≃ₗᵢ[ℝ] TangentSpace I₀ (γ t):=
    positiveParallelTransport_isometry g hpos D hm hreg isOpen_univ
      (show (univ:Set ℝ).OrdConnected from inferInstance) hg.1 (mem_univ 0) (mem_univ t)
  let b(t:ℝ):OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I₀ (γ t)):=b₀.map (L t)
  have bpar(i:Fin (Module.finrank ℝ E)):IsParallelOn D γ (fun t=>b t i) univ:=
    parallelTransport_isParallel D hreg γ isOpen_univ
      (show (univ:Set ℝ).OrdConnected from inferInstance) hg.1 (mem_univ 0) (b₀ i)
  have vpar:IsParallelOn D γ V univ:=by
    refine ⟨?_,fun t ht=>Jacobi.alongRate_geodesic_velocity_zero D hg isOpen_univ ht⟩
    intro t ht
    have H:Jacobi.SmoothAt γ V t:=by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have H:=tangentLift_smoothAt (hg.1.contMDiffAt (isOpen_univ.mem_nhds ht))
      rw [modelWithCornersSelf_prod] at H
      exact H
    exact H.contMDiffWithinAt
  refine ⟨b,fun t=>?_,bpar⟩
  change b t i₀=V t
  change parallelTransport D hreg γ isOpen_univ
    (show (univ:Set ℝ).OrdConnected from inferInstance) hg.1 (mem_univ 0) (t₁:=t) (b₀ i₀)=V t
  rw [bi]
  exact (parallelTransport_eq_of_isParallelOn D hreg isOpen_univ
    (show (univ:Set ℝ).OrdConnected from inferInstance) hg.1 vpar (mem_univ 0) (mem_univ t))

/-- True Ricci is the orthonormal trace, using the repository curvature
convention R(w,v)u and the actual positive metric. -/
theorem positiveRicci_orthonormal_trace
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (htor:D.torsion=0)(p:M){ι:Type*}[Fintype ι][DecidableEq ι]
    (b:letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
      OrthonormalBasis ι ℝ (TangentSpace I₀ p))(u v:TangentSpace I₀ p):
    CurvatureOperator.ricciTensor D hreg htor p u v=
      ∑i,g.form p (CurvatureOperator.curvatureTensor D hreg htor p (b i) v u) (b i):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let A:=(((CurvatureOperator.curvatureTensor D hreg htor p).flip v).flip u).toLinearMap
  change LinearMap.trace ℝ (TangentSpace I₀ p) A=_
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  change (∑i,LinearMap.toMatrix b.toBasis b.toBasis A i i)=_
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.coe_toBasis,b.repr_apply_apply,
    positiveRiemannian_inner g hpos,g.symmetric p]
  rfl

/-- For the velocity direction the corresponding trace summand vanishes;
the remaining terms are exactly the normal Ricci trace. -/
theorem positiveRicci_normal_trace
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (htor:D.torsion=0)(p:M){ι:Type*}[Fintype ι][DecidableEq ι]
    (b:letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
      OrthonormalBasis ι ℝ (TangentSpace I₀ p))(T:TangentSpace I₀ p)
    (i₀:ι)(hi:b i₀=T):
    CurvatureOperator.ricciTensor D hreg htor p T T=
      ∑i∈Finset.univ.erase i₀,g.form p (CurvatureOperator.curvatureTensor D hreg htor p (b i) T T) (b i):=by
  rw [positiveRicci_orthonormal_trace g hpos D hreg htor p b T T]
  let f:=fun i=>g.form p (CurvatureOperator.curvatureTensor D hreg htor p (b i) T T) (b i)
  have F:f i₀=0:=by
    change g.form p (CurvatureOperator.curvatureTensor D hreg htor p (b i₀) T T) (b i₀)=0
    rw [hi]
    have H:=CurvatureOperator.curvatureTensor_metric_skew g D hm hreg htor p T T T T
    linarith
  have H:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ i₀)
  rw [F,add_zero] at H
  exact H.symm

/-- Multiplication of an actual smooth field along a curve by a
smooth varying scalar preserves smoothness. -/
theorem positiveSmoothAt_scalarField {γ:ℝ→M}{V:(t:ℝ)→TangentSpace I₀ (γ t)}
    {f:ℝ→ℝ}{t:ℝ}(hg:ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hV:Jacobi.SmoothAt γ V t)(hf:ContDiffAt ℝ ∞ f t):
    Jacobi.SmoothAt γ (fun s=>f s•V s) t:=by
  let c:=chartAt E (γ t)
  have hc:c∈IsManifold.maximalAtlas I₀ ∞ M:=IsManifold.chart_mem_maximalAtlas _
  have hp:γ t∈c.source:=mem_chart_source E _
  apply Jacobi.smoothAt_of_chartField hg
  have eq:chartField c γ (fun s=>f s•V s)=fun s=>f s•chartField c γ V s:=by
    funext s
    simp [chartField]
  rw [eq]
  exact hf.smul (Jacobi.chartField_smoothAt c hc hp hV)

/-- The true covariant derivative satisfies Leibniz for a varying scalar. -/
theorem positiveAlongRate_scalarField (D:Conn)
    {γ:ℝ→M}{V:(t:ℝ)→TangentSpace I₀ (γ t)}
    {f:ℝ→ℝ}{t:ℝ}(hg:ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hV:Jacobi.SmoothAt γ V t)(hf:ContDiffAt ℝ ∞ f t):
    Jacobi.alongRate D γ (fun s=>f s•V s) t=
      deriv f t•V t+f t•Jacobi.alongRate D γ V t:=by
  let c:=chartAt E (γ t)
  have hc:c∈IsManifold.maximalAtlas I₀ ∞ M:=IsManifold.chart_mem_maximalAtlas _
  have hp:γ t∈c.source:=mem_chart_source E _
  have eq:chartField c γ (fun s=>f s•V s)=fun s=>f s•chartField c γ V s:=by
    funext s
    simp [chartField]
  have dV:=((Jacobi.chartField_smoothAt c hc hp hV).differentiableAt (by simp)).hasDerivAt
  have df:HasDerivAt f (deriv f t) t:=(hf.differentiableAt (by simp)).hasDerivAt
  have H:HasDerivAt (fun s=>f s•chartField c γ V s)
      (deriv f t•chartField c γ V t+f t•deriv (chartField c γ V) t) t:=by
    have he:(f•chartField c γ V)=(fun s=>f s•chartField c γ V s):=by funext s;rfl
    have H:=df.smul dV
    rw [he,add_comm] at H
    exact H
  apply (AtlasChart.deriv_invertible c hc hp).injective
  change chartField c γ (Jacobi.alongRate D γ (fun s=>f s•V s)) t=
    mvfderiv I₀ c (γ t) (deriv f t•V t+f t•Jacobi.alongRate D γ V t)
  rw [Jacobi.alongRate_chart D c hc hp hg (positiveSmoothAt_scalarField hg hV hf),eq,
    H.deriv]
  simp only [map_add,map_smul,smul_apply]
  change _=deriv f t•chartField c γ V t+f t•chartField c γ (Jacobi.alongRate D γ V) t
  rw [Jacobi.alongRate_chart D c hc hp hg hV]
  simp only [smul_add]
  abel

/-- The classical proper normal sine test field along a unit parallel
normal field, including its genuine covariant derivative and pointwise
metric energy. No variational index inequality is asserted. -/
theorem positiveParallel_normal_sineField
    (g:PseudoRiemannianMetric I₀ M)(D:Conn)
    {γ:ℝ→M}(hg:ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ univ)
    (W:(t:ℝ)→TangentSpace I₀ (γ t))(hW:IsParallelOn D γ W univ)
    (hunit:∀t,g.form (γ t) (W t) (W t)=1)
    (hnormal:∀t,g.form (γ t) (W t) (curveVelocity (I:=I₀) γ t)=0)
    {L:ℝ}(hL:0<L):
    let V:=(fun t:ℝ=>Real.sin (Real.pi*t/L)•W t)
    Jacobi.SmoothOn γ V univ∧V 0=0∧V L=0∧
      ∀t:ℝ,g.form (γ t) (V t) (curveVelocity (I:=I₀) γ t)=0∧
        Jacobi.alongRate D γ V t=(Real.pi/L*Real.cos (Real.pi*t/L))•W t∧
        g.form (γ t) (Jacobi.alongRate D γ V t) (Jacobi.alongRate D γ V t)=
          (Real.pi/L*Real.cos (Real.pi*t/L))^2:=by
  let f:=fun t:ℝ=>Real.sin (Real.pi*t/L)
  let V:=fun t:ℝ=>f t•W t
  have fs:ContDiff ℝ ∞ f:=(contDiff_const.mul contDiff_id |>.div_const L).sin
  have fd(t:ℝ):HasDerivAt f (Real.pi/L*Real.cos (Real.pi*t/L)) t:=by
    have h:=(((hasDerivAt_id t).const_mul Real.pi).div_const L).sin
    simpa [f,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h
  have vs:Jacobi.SmoothOn γ V univ:=fun t ht=>
    (positiveSmoothAt_scalarField (hg.contMDiffAt (isOpen_univ.mem_nhds ht))
      (hW.1.contMDiffAt (isOpen_univ.mem_nhds ht)) fs.contDiffAt).contMDiffWithinAt
  refine ⟨vs,?_,?_,fun t=>?_⟩
  · change Real.sin (Real.pi*0/L)•W 0=0
    simp
  · change Real.sin (Real.pi*L/L)•W L=0
    simp [hL.ne']
  · have H:=positiveAlongRate_scalarField D (hg.contMDiffAt (isOpen_univ.mem_nhds (mem_univ t)))
      (hW.1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ t))) fs.contDiffAt
    rw [hW.2 t (mem_univ t),(fd t).deriv,smul_zero,add_zero] at H
    refine ⟨?_,H,?_⟩
    · simp only [map_smul,smul_apply,hnormal,smul_zero]
    · rw [H]
      simp only [map_smul,smul_apply,smul_eq_mul,hunit,pow_two,mul_one]


/-- Supply the actual proper normal sine fields from the transported
orthonormal frame of a genuine global unit geodesic. -/
theorem positiveGeodesic_parallel_normal_sineFrame
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {γ:ℝ→M}(hg:IsGeodesicOn D γ univ)
    (hunit:∀t:ℝ,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1)
    (hn:0<Module.finrank ℝ E){L:ℝ}(hL:0<L):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    ∃b:(t:ℝ)→OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I₀ (γ t)),
      (∀t:ℝ,b t ⟨0,hn⟩=curveVelocity (I:=I₀) γ t)∧
      (∀i:Fin (Module.finrank ℝ E),IsParallelOn D γ (fun t=>b t i) univ)∧
      ∀i:Fin (Module.finrank ℝ E),i≠⟨0,hn⟩→
        let V:=(fun t:ℝ=>Real.sin (Real.pi*t/L)•b t i)
        Jacobi.SmoothOn γ V univ∧V 0=0∧V L=0∧
          ∀t:ℝ,g.form (γ t) (V t) (curveVelocity (I:=I₀) γ t)=0∧
            Jacobi.alongRate D γ V t=(Real.pi/L*Real.cos (Real.pi*t/L))•b t i∧
            g.form (γ t) (Jacobi.alongRate D γ V t) (Jacobi.alongRate D γ V t)=
              (Real.pi/L*Real.cos (Real.pi*t/L))^2:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  obtain ⟨b,hb,hpar⟩:=positiveGeodesic_parallel_orthonormal_frame g hpos D hm hreg hg hunit hn
  refine ⟨b,hb,hpar,fun i hi=>?_⟩
  have hu(t:ℝ):g.form (γ t) (b t i) (b t i)=1:=by
    rw [←positiveRiemannian_inner g hpos]
    simp
  have hp(t:ℝ):g.form (γ t) (b t i) (curveVelocity (I:=I₀) γ t)=0:=by
    rw [←hb t,←positiveRiemannian_inner g hpos]
    simp [hi]
  exact positiveParallel_normal_sineField g D hg.1 (fun t=>b t i) (hpar i) hu hp hL

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
