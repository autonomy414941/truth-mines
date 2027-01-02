/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticRoundJacobi
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.InitialVariation
import Mathlib.Tactic.Ring

/-! # Actual radial geodesics and angular Jacobi fields on a round surface

All families here are evaluations of the native maximal geodesic
flow, on their genuine admitted domain. A perpendicular, unit initial
variation gives the sine normal Jacobi field, including its behavior
at the antipodal radius.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Jacobi
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.RoundJacobi

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [T2Space N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "I₂" => 𝓘(ℝ,ℝ × ℝ)
local notation "TM" => TangentBundle I₀ N
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- Data of a genuine native complete constant-curvature polar family;
the initial unit direction curve is measured by the actual metric. -/
structure PolarFamily (g : PseudoRiemannianMetric I₀ N) (D : Conn)
    (hreg : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (p : N) (K : ℝ) where
  compatible : g.Compatible D
  torsion : D.torsion = 0
  complete : ∀ u : TM, geodesicTimeDomain D hreg u = univ
  positiveK : 0 < K
  curvature : ∀ q∈connectedComponent p, ∀ u v w : TangentSpace I₀ q,
    CurvatureOperator.curvatureTensor D hreg torsion q u v w =
      K • ((g.form q v w) • u - (g.form q u w) • v)
  direction : ℝ → E
  direction_smooth : ContDiff ℝ ∞ direction
  unit : ∀ θ, g.form p (direction θ) (direction θ) = 1
  normal : ∀ θ, g.form p (deriv direction θ) (direction θ) = 0
  angular_unit : ∀ θ, g.form p (deriv direction θ) (deriv direction θ) = 1

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) N}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : N → Type _)}
variable {hreg : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U}
variable {p : N} {K : ℝ} (A : PolarFamily g D hreg p K)

def PolarFamily.initial (θ : ℝ) : TM :=
  TotalSpace.mk' E p (A.direction θ)

def PolarFamily.map (z : ℝ × ℝ) : N :=
  phaseVariation D hreg A.initial z

def PolarFamily.shifted (θ : ℝ) (z : ℝ × ℝ) : N :=
  phaseVariation D hreg (fun s => A.initial (θ+s)) z

def PolarFamily.central (θ : ℝ) : ℝ → N :=
  centerCurve (A.shifted θ)

def PolarFamily.angular (θ : ℝ) (t : ℝ) :
    TangentSpace I₀ (A.central θ t) :=
  variationField (A.shifted θ) t

theorem PolarFamily.initial_smooth :
    ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ A.initial :=
  (fiberEmbedding_smooth p).comp A.direction_smooth.contMDiff

theorem PolarFamily.shifted_initial_smooth (θ : ℝ) :
    ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ (fun s => A.initial (θ+s)) :=
  A.initial_smooth.comp (contDiff_const.add contDiff_id).contMDiff

theorem PolarFamily.map_variation :
    IsVariation D A.map univ := by
  have h := phaseVariation_isVariation D hreg A.initial isOpen_univ A.initial_smooth.contMDiffOn
  have hdom : phaseVariationDomain D hreg A.initial univ = univ := by
    ext z; simp [phaseVariationDomain,A.complete]
  rw [hdom] at h
  exact h

theorem PolarFamily.shifted_variation (θ : ℝ) :
    IsVariation D (A.shifted θ) univ := by
  have h := phaseVariation_isVariation D hreg (fun s=> A.initial (θ+s)) isOpen_univ
    (A.shifted_initial_smooth θ).contMDiffOn
  have hdom : phaseVariationDomain D hreg (fun s=> A.initial (θ+s)) univ = univ := by
    ext z; simp [phaseVariationDomain,A.complete]
  rw [hdom] at h
  exact h

theorem PolarFamily.map_smooth :
    ContMDiff I₂ I₀ ∞ A.map :=
  contMDiffOn_univ.mp A.map_variation.2.1

theorem PolarFamily.central_eq (θ : ℝ) :
    A.central θ = maximalGeodesic D hreg (A.initial θ) := by
  funext t
  simp [PolarFamily.central,PolarFamily.shifted,centerCurve,phaseVariation]

theorem PolarFamily.central_eq_map (θ t : ℝ) :
    A.central θ t = A.map (t,θ) := by
  simp [PolarFamily.central,PolarFamily.shifted,PolarFamily.map,centerCurve,phaseVariation]

theorem PolarFamily.central_geodesic (θ : ℝ) :
    IsGeodesicOn D (A.central θ) univ := by
  rw [A.central_eq,←A.complete (A.initial θ)]
  exact (maximalGeodesic_spec D hreg (A.initial θ)).1

theorem PolarFamily.central_initial (θ : ℝ) :
    A.central θ 0 = p ∧ (curveVelocity (I:=I₀) (A.central θ) 0 : E) = A.direction θ := by
  rw [A.central_eq]
  have h := maximalGeodesic_initial D hreg (A.initial θ)
  exact ⟨congrArg (fun u : TM=>u.1) h,congrArg (fun u : TM=>(u.2:E)) h⟩

theorem PolarFamily.central_component (θ t : ℝ) :
    A.central θ t ∈ connectedComponent p := by
  have h := isPreconnected_univ.image (A.central θ) (A.central_geodesic θ).1.continuousOn
  exact h.subset_connectedComponent
    ⟨0,mem_univ _,(A.central_initial θ).1⟩ ⟨t,mem_univ _,rfl⟩

theorem PolarFamily.angular_initial (θ : ℝ) :
    (A.angular θ 0 : E) = 0 ∧
      (alongRate D (A.central θ) (A.angular θ) 0 : E) = deriv A.direction θ := by
  let β := fun s=>A.initial (θ+s)
  let u := A.initial θ
  have hβ : β 0=u := by simp [β,u]
  have e := phaseVariation_initial_data D hreg u β 0 (deriv A.direction θ) isOpen_univ
    (mem_univ (0:ℝ)) hβ (A.shifted_initial_smooth θ).contMDiffOn
  have rate : let c := chartAt E p
      HasDerivAt (fun s => chartAt (E × E) u (β s))
        (0,mvfderiv I₀ c p (deriv A.direction θ)) 0 := by
    let c := chartAt E p
    let L : E →L[ℝ] E := mvfderiv I₀ c p
    have eq : (fun s => chartAt (E × E) u (β s)) =
        fun s => (c p,L (A.direction (θ+s))) := by
      funext s
      exact tangent_chart_formula u (β s) (mem_chart_source E p)
    have hlin : HasDerivAt (fun s : ℝ=>θ+s) 1 0 :=
      (hasDerivAt_id (0:ℝ)).const_add θ
    have hbase : HasDerivAt A.direction (deriv A.direction θ) (θ+0) := by
      simpa only [add_zero] using (A.direction_smooth.differentiable (by simp) θ).hasDerivAt
    have hd := hbase.hasFDerivAt.comp_hasDerivAt 0 hlin
    have hv : HasDerivAt (fun s=>A.direction (θ+s)) (deriv A.direction θ) 0 := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul,Function.comp_def] using hd
    rw [eq]
    exact (hasDerivAt_const (0:ℝ) (c p)).prodMk (L.hasFDerivAt.comp_hasDerivAt 0 hv)
  apply e
  change HasDerivAt (fun s => chartAt (E × E) u (β s))
    (mvfderiv I₀ (chartAt E p) p 0,mvfderiv I₀ (chartAt E p) p (deriv A.direction θ) -
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) (chartAt E p) D p
        (mvfderiv I₀ (chartAt E p) p 0) (mvfderiv I₀ (chartAt E p) p u.2)) 0
  simp only [map_zero,zero_apply,sub_zero]
  exact rate

theorem PolarFamily.angular_diff (θ t : ℝ) :
    (A.angular θ t : E) = mfderiv I₂ I₀ A.map (t,θ) ((0:ℝ),(1:ℝ)) := by
  have hs : A.shifted θ = A.map ∘ (fun z : ℝ × ℝ => (z.1,θ+z.2)) := by
    funext z
    rfl
  have hline : HasFDerivAt (fun z : ℝ × ℝ => (z.1,θ+z.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t,0) := by
    have h : HasFDerivAt (fun z : ℝ × ℝ => ((0:ℝ),θ)+z)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t,0) :=
      (hasFDerivAt_id (𝕜:=ℝ) (t,(0:ℝ))).const_add ((0:ℝ),θ)
    convert h using 1
    funext z
    exact Prod.ext (zero_add z.1).symm rfl
  have eq := mfderiv_comp (t,(0:ℝ))
    (A.map_smooth.contMDiffAt.mdifferentiableAt (by simp))
    hline.differentiableAt.mdifferentiableAt
  change (mfderiv I₂ I₀ (A.shifted θ) (t,0) ((0:ℝ),(1:ℝ)) : E) = _
  rw [hs,eq,mfderiv_eq_fderiv,hline.fderiv]
  change (mfderiv I₂ I₀ A.map (t,θ+0) ((0:ℝ),(1:ℝ)) : E) = _
  rw [add_zero]

theorem PolarFamily.radial_diff (θ t : ℝ) :
    (curveVelocity (I:=I₀) (A.central θ) t : E) =
      mfderiv I₂ I₀ A.map (t,θ) ((1:ℝ),(0:ℝ)) := by
  have hc : A.central θ = A.map ∘ (fun s : ℝ=>(s,θ)) := by
    funext s; exact A.central_eq_map θ s
  have hl : HasDerivAt (fun s : ℝ=>(s,θ)) ((1:ℝ),(0:ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
  have hm := mfderiv_comp t (A.map_smooth.contMDiffAt.mdifferentiableAt (by simp))
    hl.differentiableAt.mdifferentiableAt
  change (mfderiv 𝓘(ℝ,ℝ) I₀ (A.central θ) t (1:ℝ) : E) = _
  have dline : (mfderiv 𝓘(ℝ,ℝ) I₂ (fun s : ℝ=>(s,θ)) t (1:ℝ) : ℝ × ℝ) = (1,0) := by
    rw [mfderiv_eq_fderiv,hl.hasFDerivAt.fderiv]
    change (1:ℝ) • ((1:ℝ),(0:ℝ)) = _
    exact one_smul ℝ _
  rw [hc,hm]
  change (mfderiv I₂ I₀ A.map (t,θ) (mfderiv 𝓘(ℝ,ℝ) I₂ (fun s : ℝ=>(s,θ)) t (1:ℝ)) : E) = _
  rw [dline]

/-- The genuine angular variation is the sine solution, with unit
parallel normal and the actual covariant cosine derivative. -/
theorem PolarFamily.angular_jacobi (θ : ℝ) :
    ∃ P : (t : ℝ) → TangentSpace I₀ (A.central θ t),
      IsParallelOn D (A.central θ) P univ ∧
      (∀ t, g.form (A.central θ t) (P t) (P t)=1) ∧
      (∀ t, g.form (A.central θ t) (P t) (curveVelocity (I:=I₀) (A.central θ) t)=0) ∧
      (∀ t, g.form (A.central θ t) (curveVelocity (I:=I₀) (A.central θ) t)
        (curveVelocity (I:=I₀) (A.central θ) t)=1) ∧
      (∀ t, A.angular θ t = ((Real.sqrt K)⁻¹ * Real.sin (Real.sqrt K*t)) • P t) ∧
      ∀ t, alongRate D (A.central θ) (A.angular θ) t = Real.cos (Real.sqrt K*t) • P t := by
  let γ := A.central θ
  let W := A.angular θ
  let V := curveVelocity (I:=I₀) γ
  have geo := A.central_geodesic θ
  obtain ⟨hγ0,hv0⟩ := A.central_initial θ
  obtain ⟨hw0,hdw0⟩ := A.angular_initial θ
  have hcurv (t : ℝ) (u v w : TangentSpace I₀ (γ t)) :=
    A.curvature (γ t) (A.central_component θ t) u v w
  change (V 0:E) = A.direction θ at hv0
  have hv : g.form (γ 0) (V 0) (V 0)=1 := by
    change g.form (A.central θ 0) (V 0) (V 0)=1
    have h := A.unit θ
    change g.form (γ 0) (V 0 : E) (V 0 : E)=1
    rw [hv0,show γ 0=p from hγ0]
    exact h
  obtain ⟨P,hP,hP0⟩ := parallelTransport_exists D hreg isOpen_univ ordConnected_univ geo.1
    (mem_univ (0:ℝ)) (show TangentSpace I₀ (γ 0) from deriv A.direction θ)
  have hp0 : (P 0:E)=deriv A.direction θ := hP0
  have hp : g.form (γ 0) (P 0) (P 0)=1 := by
    rw [show γ 0=p from hγ0,hp0]
    exact A.angular_unit θ
  have ho : g.form (γ 0) (P 0) (V 0)=0 := by
    rw [hp0,hv0,show γ 0=p from hγ0]
    exact A.normal θ
  have hvel := velocity_parallel_univ D geo
  have hj := variation_isJacobi D hreg A.torsion (A.shifted_variation θ)
  have hj' : IsJacobiOn D hreg A.torsion γ W univ := by
    change IsJacobiOn D hreg A.torsion γ W {t : ℝ | (t,(0:ℝ)) ∈ (univ:Set (ℝ × ℝ))} at hj
    rw [show {t : ℝ | (t,(0:ℝ)) ∈ (univ:Set (ℝ × ℝ))} = univ by ext; simp] at hj
    exact hj
  obtain ⟨hsine,hsineRate,hsineZero,hsineInitial⟩ :=
    normal_sine_jacobi g D hreg A.torsion A.compatible K A.positiveK geo hcurv P hP hv ho
  let B : (t : ℝ) → TangentSpace I₀ (γ t) := fun t =>
    ((Real.sqrt K)⁻¹ * Real.sin (Real.sqrt K*t)) • P t
  have hinit : W 0=B 0 ∧ alongRate D γ W 0=alongRate D γ B 0 := by
    constructor
    · exact hw0.trans hsineZero.symm
    · exact hdw0.trans (hp0.symm.trans hsineInitial.symm)
  have heq := jacobi_unique D hreg A.torsion isOpen_univ ordConnected_univ geo hj' hsine
    (mem_univ (0:ℝ)) hinit
  refine ⟨P,hP,?_,?_,?_,?_,?_⟩
  · intro t; exact (parallel_pair_constant g D A.compatible geo.1 hP hP t).trans hp
  · intro t; exact (parallel_pair_constant g D A.compatible geo.1 hP hvel t).trans ho
  · intro t; exact (parallel_pair_constant g D A.compatible geo.1 hvel hvel t).trans hv
  · intro t; exact (heq t (mem_univ t)).1
  · intro t; exact (heq t (mem_univ t)).2.trans (hsineRate t)

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.RoundJacobi

