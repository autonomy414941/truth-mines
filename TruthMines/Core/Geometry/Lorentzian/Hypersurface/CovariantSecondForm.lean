module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.GaussCodazzi
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Tensoriality of the native covariant second-form derivative

The two connection corrections cancel the derivatives of the arbitrary
smooth extensions. Thus the Codazzi equation holds for any smooth field
germs, not merely for fields that happen to be coordinate-constant.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Bilin" => (X →L[ℝ] X →L[ℝ] ℝ)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)
local notation "FieldS" => PseudoRiemannianMetric.TangentField Iₛ S

namespace SpacelikeMarking

/-- The native covariant derivative evaluated on tangent vectors via the
canonical smooth local extensions. The theorem below proves equality with
any differentiable extensions having the same point values. -/
def covariantSecondFormAt (C : ConnS)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (s : S) (u v w : TangentSpace Iₛ s) : ℝ :=
  covariantSecondFormAlong C K (FiberBundle.extend X u) (FiberBundle.extend X v)
    (FiberBundle.extend X w) s

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem covariantSecondFormAt_symmetric (C : ConnS)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (symK : ∀ s v w, K s v w = K s w v) (s : S) (u v w : TangentSpace Iₛ s) :
    covariantSecondFormAt C K s u v w = covariantSecondFormAt C K s u w v := by
  unfold covariantSecondFormAt covariantSecondFormAlong
  have eq : (fun q => K q (FiberBundle.extend X v q) (FiberBundle.extend X w q)) =
      (fun q => K q (FiberBundle.extend X w q) (FiberBundle.extend X v q)) :=
    funext fun q => symK q _ _
  rw [eq,symK s (C (FiberBundle.extend X v) s _) _,symK s (FiberBundle.extend X v s) _]
  ring

/-- The chart representative of the bilinear form as a continuous bilinear
map, used only to compute the tensorial derivative. -/
def bilinearInChart (c : OpenPartialHomeomorph S X)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ) (y : X) : Bilin :=
  let q := c.symm y
  let J := (mfderiv Iₛ Iₛ c q).inverse
  (K q).bilinearComp J J

theorem bilinearInChart_smooth (c : OpenPartialHomeomorph S X)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s))) :
    ContDiffOn ℝ ∞ (bilinearInChart c K) c.target := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  exact AtlasChart.formInChart_smooth c hc K smoothK v

/-- The covariant derivative at a point depends only on the three field
values. The coordinate-constant representatives may therefore be replaced
by the supplied genuine differentiable spatial fields. -/
theorem covariantSecondForm_tensorial (c : OpenPartialHomeomorph S X)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ) (C : ConnS)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ c.source) (U Y Z : FieldS)
    (hy : MDiffAt (T% Y) s) (hz : MDiffAt (T% Z) s) :
    covariantSecondFormAlong C K U Y Z s =
      covariantSecondFormAlong C K
        (AtlasChart.field c (mfderiv Iₛ Iₛ c s (U s)))
        (AtlasChart.field c (mfderiv Iₛ Iₛ c s (Y s)))
        (AtlasChart.field c (mfderiv Iₛ Iₛ c s (Z s))) s := by
  let a : X := mvfderiv Iₛ (c : S → X) s (U s)
  let b : X := mvfderiv Iₛ (c : S → X) s (Y s)
  let w : X := mvfderiv Iₛ (c : S → X) s (Z s)
  let y := c s
  let T := AtlasChart.connectionSymbol (Module.finBasis ℝ X) c C s
  let B := bilinearInChart c K
  let P := fun t => AtlasConnection.coordinateVelocity c Y (c.symm t)
  let Q := fun t => AtlasConnection.coordinateVelocity c Z (c.symm t)
  have ct : y ∈ c.target := c.map_source hs
  have dy : DifferentiableAt ℝ P y := by
    have hh := AtlasConnection.coordinateVelocity_mdifferentiable c hc hs Y hy
    have hh' : MDifferentiableAt Iₛ Iₛ (AtlasConnection.coordinateVelocity c Y) (c.symm y) := by
      change MDifferentiableAt Iₛ Iₛ _ (c.symm (c s))
      rw [c.left_inv hs]
      exact hh
    exact (hh'.comp y ((contMDiffAt_symm_of_mem_maximalAtlas hc ct).mdifferentiableAt (by simp))).differentiableAt
  have dz : DifferentiableAt ℝ Q y := by
    have hh := AtlasConnection.coordinateVelocity_mdifferentiable c hc hs Z hz
    have hh' : MDifferentiableAt Iₛ Iₛ (AtlasConnection.coordinateVelocity c Z) (c.symm y) := by
      change MDifferentiableAt Iₛ Iₛ _ (c.symm (c s))
      rw [c.left_inv hs]
      exact hh
    exact (hh'.comp y ((contMDiffAt_symm_of_mem_maximalAtlas hc ct).mdifferentiableAt (by simp))).differentiableAt
  have db := (bilinearInChart_smooth c hc K smoothK).contDiffAt (c.open_target.mem_nhds ct)
  have py : P y = b := by change mvfderiv Iₛ c (c.symm (c s)) (Y (c.symm (c s))) = _; rw [c.left_inv hs]
  have qy : Q y = w := by change mvfderiv Iₛ c (c.symm (c s)) (Z (c.symm (c s))) = _; rw [c.left_inv hs]
  have et (t : X) (ht : t ∈ c.target) (v w : TangentSpace Iₛ (c.symm t)) :
      B t (mfderiv Iₛ Iₛ c (c.symm t) v) (mfderiv Iₛ Iₛ c (c.symm t) w) =
        K (c.symm t) v w := by
    change K (c.symm t)
      ((mfderiv Iₛ Iₛ c (c.symm t)).inverse (mfderiv Iₛ Iₛ c (c.symm t) v))
      ((mfderiv Iₛ Iₛ c (c.symm t)).inverse (mfderiv Iₛ Iₛ c (c.symm t) w)) = _
    rw [(AtlasChart.deriv_invertible c hc (c.map_target ht)).inverse_apply_self,
      (AtlasChart.deriv_invertible c hc (c.map_target ht)).inverse_apply_self]
  have es (v w : TangentSpace Iₛ s) :
      B y (mfderiv Iₛ Iₛ c s v) (mfderiv Iₛ Iₛ c s w) = K s v w := by
    have he := et y ct
    change _ = _
    have eq : c.symm y = s := c.left_inv hs
    have hh : B y (mfderiv Iₛ Iₛ c (c.symm y) v) (mfderiv Iₛ Iₛ c (c.symm y) w) =
      K (c.symm y) v w := he v w
    rw [eq] at hh
    exact hh
  have ev : (fun t => K (c.symm t) (Y (c.symm t)) (Z (c.symm t))) =ᶠ[𝓝 y]
      (fun t => B t (P t) (Q t)) := by
    filter_upwards [c.open_target.mem_nhds ct] with t ht
    exact (et t ht _ _).symm
  have deriv : fderiv ℝ (fun t => B t (P t) (Q t)) y a =
      fderiv ℝ B y a b w + B y (fderiv ℝ P y a) w + B y b (fderiv ℝ Q y a) := by
    have f := ((db.differentiableAt (by simp)).hasFDerivAt.clm_apply dy.hasFDerivAt).clm_apply dz.hasFDerivAt
    rw [f.fderiv]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,py,qy]
    dsimp [B]
    ring
  have ue : AtlasChart.field c a s = U s :=
    (AtlasChart.deriv_invertible c hc hs).injective (AtlasChart.push_field c hc a hs)
  have rateY : mvfderiv Iₛ c s (C Y s (U s)) = fderiv ℝ P y a + T b a := by
    rw [AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ X) c hc C hs Y hy]
    have dr : mvfderiv Iₛ (AtlasConnection.coordinateVelocity c Y) s (U s) =
        fderiv ℝ P y a := by
      rw [← ue]
      exact AtlasChart.rate c hc hs (AtlasConnection.coordinateVelocity c Y) a
    rw [dr]
    rfl
  have rateZ : mvfderiv Iₛ c s (C Z s (U s)) = fderiv ℝ Q y a + T w a := by
    rw [AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ X) c hc C hs Z hz]
    have dr : mvfderiv Iₛ (AtlasConnection.coordinateVelocity c Z) s (U s) =
        fderiv ℝ Q y a := by
      rw [← ue]
      exact AtlasChart.rate c hc hs (AtlasConnection.coordinateVelocity c Z) a
    rw [dr]
    rfl
  have rateK : mvfderiv Iₛ (fun q => K q (Y q) (Z q)) s (U s) =
      fderiv ℝ B y a b w + B y (fderiv ℝ P y a) w + B y b (fderiv ℝ Q y a) := by
    calc
      _ = fderiv ℝ (fun t => K (c.symm t) (Y (c.symm t)) (Z (c.symm t))) y a := by
        rw [← ue]
        exact AtlasChart.rate c hc hs _ a
      _ = fderiv ℝ (fun t => B t (P t) (Q t)) y a :=
        congrArg (fun T : X →L[ℝ] ℝ => T a) ev.fderiv_eq
      _ = _ := deriv
  change mvfderiv Iₛ (fun q => K q (Y q) (Z q)) s (U s) -
      K s (C Y s (U s)) (Z s) - K s (Y s) (C Z s (U s)) =
    covariantSecondFormAlong C K (AtlasChart.field c a) (AtlasChart.field c b) (AtlasChart.field c w) s
  rw [rateK,covariantSecondForm_chart c hc K C s hs,← es (C Y s (U s)) (Z s),← es (Y s) (C Z s (U s))]
  change _ - B y (mvfderiv Iₛ c s (C Y s (U s))) w -
    B y b (mvfderiv Iₛ c s (C Z s (U s))) = _
  rw [rateY,rateZ]
  -- For both connection terms the core derivative has the same actual
  -- coordinate values; the derivatives of the chosen fields cancel.
  have dB : fderiv ℝ B y a b w = fderiv ℝ (fun t => AtlasChart.formInChart c K t b w) y a := by
    have hb : HasFDerivAt (fun _ : X => b) (0 : X →L[ℝ] X) y := hasFDerivAt_const _ _
    have hw : HasFDerivAt (fun _ : X => w) (0 : X →L[ℝ] X) y := hasFDerivAt_const _ _
    have h := (((db.differentiableAt (by simp)).hasFDerivAt.clm_apply hb).clm_apply hw)
    change _ = fderiv ℝ (fun t => B t b w) y a
    rw [h.fderiv]
    simp [B]
  have evB (v w : X) : B y v w = K s (AtlasChart.field c v s) (AtlasChart.field c w s) := by
    change AtlasChart.formInChart c K y v w = _
    unfold AtlasChart.formInChart
    change K (c.symm (c s)) _ _ = _
    rw [c.left_inv hs]
  rw [dB]
  simp only [map_add,add_apply]
  rw [evB (T b a) w,evB b (T w a)]
  ring

/-- The actual tensorial derivative on tangent vectors agrees with the
ordinary derivative on any chosen differentiable field extensions. -/
theorem covariantSecondForm_eqAt (c : OpenPartialHomeomorph S X)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ) (C : ConnS)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ c.source) (U Y Z : FieldS)
    (hy : MDiffAt (T% Y) s) (hz : MDiffAt (T% Z) s) :
    covariantSecondFormAlong C K U Y Z s = covariantSecondFormAt C K s (U s) (Y s) (Z s) := by
  rw [covariantSecondForm_tensorial c hc K C smoothK s hs U Y Z hy hz]
  unfold covariantSecondFormAt
  rw [covariantSecondForm_tensorial c hc K C smoothK s hs _ _ _
    (FiberBundle.mdifferentiableAt_extend Iₛ X (Y s))
    (FiberBundle.mdifferentiableAt_extend Iₛ X (Z s)),FiberBundle.extend_apply_self,
    FiberBundle.extend_apply_self,FiberBundle.extend_apply_self]

namespace GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D)
  (K : ∀ s : S, TangentSpace 𝓘(ℝ,X) s →L[ℝ] TangentSpace 𝓘(ℝ,X) s →L[ℝ] ℝ)
  (C : CovariantDerivative 𝓘(ℝ,X) X (TangentSpace 𝓘(ℝ,X) : S → Type _))

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- The actual tensorial derivative on tangent vectors agrees with the
ordinary derivative on any chosen differentiable field extensions. -/
theorem covariantSecondForm_eqAt
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ A.domain) (U Y Z : FieldS)
    (hy : MDiffAt (T% Y) s) (hz : MDiffAt (T% Z) s) :
    covariantSecondFormAlong C K U Y Z s = covariantSecondFormAt C K s (U s) (Y s) (Z s) :=
  SpacelikeMarking.covariantSecondForm_eqAt A.u A.u_atlas K C smoothK s hs.1 U Y Z hy hz

/-- The full intrinsic Codazzi-Mainardi curvature identity on arbitrary
tangent vectors, with the extension-independent induced derivative. -/
theorem nativeCodazzi (L : (ℝ × X) ≃L[ℝ] V)
    (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (smet : m.inducedMetric.Compatible C) (stor : C.torsion = 0)
    (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
    (hK : m.HasSecondForm K)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ A.domain)
    (eqK : K s = m.normalDerivativeForm D (A.adaptedField L (1,0)) s)
    (u v w : TangentSpace Iₛ s) :
    G.form (m.map s) (CurvatureOperator.curvatureTensor D hreg htor (m.map s)
      (mfderiv Iₛ Iₘ m.map s u) (mfderiv Iₛ Iₘ m.map s v) (mfderiv Iₛ Iₘ m.map s w))
      (m.normal s) =
      covariantSecondFormAt C K s u v w - covariantSecondFormAt C K s v u w := by
  let a := mfderiv Iₛ Iₛ A.u s u
  let b := mfderiv Iₛ Iₛ A.u s v
  let d := mfderiv Iₛ Iₛ A.u s w
  have ea : AtlasChart.field A.u a s = u :=
    (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective (AtlasChart.push_field A.u A.u_atlas a hs.1)
  have eb : AtlasChart.field A.u b s = v :=
    (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective (AtlasChart.push_field A.u A.u_atlas b hs.1)
  have ed : AtlasChart.field A.u d s = w :=
    (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective (AtlasChart.push_field A.u A.u_atlas d hs.1)
  have eq := A.nativeCodazzi_frame L K C hmet htor hreg smet stor sreg hK smoothK s hs eqK a b d
  rw [A.covariantSecondForm_eqAt K C smoothK s hs _ _ _
    (AtlasChart.field_mdifferentiable A.u A.u_atlas b hs.1)
    (AtlasChart.field_mdifferentiable A.u A.u_atlas d hs.1),
    A.covariantSecondForm_eqAt K C smoothK s hs _ _ _
    (AtlasChart.field_mdifferentiable A.u A.u_atlas a hs.1)
    (AtlasChart.field_mdifferentiable A.u A.u_atlas d hs.1),ea,eb,ed] at eq
  exact eq


end GaussianPatch
end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian
