module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ConnectionSplit
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Curvature along the actual Gaussian initial hypersurface

The derivatives of the ambient connection symbol in the spatial
directions are exactly the derivatives of its tangential and normal
components on the hypersurface. This supplies the differential step
in the Gauss and Codazzi equations without independent coordinate jets.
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

namespace AtlasChart

/-- The true chart coefficients of a covariant two-tensor. -/
def formInChart (c : OpenPartialHomeomorph S X)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ) (y : X) (v w : X) : ℝ :=
  K (c.symm y) (AtlasChart.field c v (c.symm y)) (AtlasChart.field c w (c.symm y))

theorem formInChart_smooth (c : OpenPartialHomeomorph S X)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (v w : X) :
    ContDiffOn ℝ ∞ (fun y => formInChart c K y v w) c.target := by
  intro y hy
  let s := c.symm y
  have hs := c.map_target hy
  have hh : ContMDiffAt Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial S ℝ) q
        (K q (AtlasChart.field c v q) (AtlasChart.field c w q))) s :=
    (smoothK s).clm_bundle_apply₂ (AtlasChart.field_smooth c hc v hs)
      (AtlasChart.field_smooth c hc w hs)
  exact (((Bundle.contMDiffAt_section s).mp hh).comp y
    (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt.contDiffWithinAt

end AtlasChart

namespace SpacelikeMarking.GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D) (L : (ℝ × X) ≃L[ℝ] V)
  (K : ∀ s : S, TangentSpace 𝓘(ℝ,X) s →L[ℝ] TangentSpace 𝓘(ℝ,X) s →L[ℝ] ℝ)
  (C : CovariantDerivative 𝓘(ℝ,X) X (TangentSpace 𝓘(ℝ,X) : S → Type _))

/-- The true chart coefficients of the signed second fundamental form. -/
def formInChart (y : X) (v w : X) : ℝ := AtlasChart.formInChart A.u K y v w

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem formInChart_smooth
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (v w : X) :
    ContDiffOn ℝ ∞ (fun y => A.formInChart K y v w) A.u.target :=
  AtlasChart.formInChart_smooth A.u A.u_atlas K smoothK v w

/-- Restriction to the actual slice gives the full ambient symbol's spatial
directional derivative, including its normal component. -/
theorem spatial_symbol_rate
    (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (smet : m.inducedMetric.Compatible C) (stor : C.torsion = 0)
    (hK : m.HasSecondForm K)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ A.domain) (a v w : X) :
    fderiv ℝ (fun z => A.productSymbol L ((A.ambientChart L).symm z) (0,v) (0,w))
        (A.ambientChart L (m.map s)) (L (0,a)) =
      (-fderiv ℝ (fun y => A.formInChart K y w v) (A.u s) a,
        fderiv ℝ (fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C (A.u.symm y) v w)
          (A.u s) a) := by
  let c := A.ambientChart L
  let y := A.u s
  let j : X →L[ℝ] V := L.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ X)
  let Q : V → ℝ × X := fun z => A.productSymbol L (c.symm z) (0,v) (0,w)
  let R : X → X := fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C (A.u.symm y) v w
  let k : X → ℝ := fun y => A.formInChart K y w v
  have ap := A.ambientChart_point L s hs
  have cj : c (m.map s) = j y := A.ambientChart_slice L s hs
  have qt : j y ∈ c.target := cj ▸ c.map_source ap
  have ss : y ∈ A.u.target := A.u.map_source hs.1
  have symSm := (AtlasChart.metricSymbol_smooth G.toPseudoRiemannianMetric D hmet htor c
    (A.ambientChart_atlas L)).contDiffAt (c.open_target.mem_nhds qt)
  have qsm : ContDiffAt ℝ ∞ Q (j y) :=
    L.symm.contDiff.contDiffAt.comp (j y)
      ((symSm.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have ch := (qsm.differentiableAt (by simp)).hasFDerivAt.comp y j.hasFDerivAt
  have dQ : fderiv ℝ (Q ∘ j) y a = fderiv ℝ Q (j y) (j a) :=
    congrArg (fun T : X →L[ℝ] ℝ × X => T a) ch.fderiv
  have eq : Q ∘ j =ᶠ[𝓝 y] (fun z => (-k z,R z)) := by
    filter_upwards [A.adapted.spatial.mem_nhds hs.2] with z hz
    have zt := (A.adapted.slice z hz).1
    have sd : A.u.symm z ∈ A.domain := ⟨A.u.map_target zt,show A.u (A.u.symm z) ∈ A.W from (A.u.right_inv zt).symm ▸ hz⟩
    have zz : c (m.map (A.u.symm z)) = j z := by
      rw [A.ambientChart_slice L _ sd,A.u.right_inv zt]
      rfl
    have zz' : c.symm (j z) = m.map (A.u.symm z) := by
      rw [← zz,c.left_inv (A.ambientChart_point L _ sd)]
    change A.productSymbol L (c.symm (j z)) (0,v) (0,w) = _
    rw [zz',A.spatial_symbol_split L K C hmet htor smet stor hK _ sd]
    rfl
  have kd := ((A.formInChart_smooth K smoothK w v).contDiffAt (A.u.open_target.mem_nhds ss)).differentiableAt (by simp)
  have rs := (AtlasChart.metricSymbol_smooth m.inducedMetric C smet stor A.u A.u_atlas).contDiffAt
    (A.u.open_target.mem_nhds ss)
  have rd : DifferentiableAt ℝ R y := ((rs.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
  have der : fderiv ℝ (Q ∘ j) y a = (-fderiv ℝ k y a,fderiv ℝ R y a) := by
    rw [eq.fderiv_eq]
    have hk : DifferentiableAt ℝ k y := kd
    have hr : DifferentiableAt ℝ R y := rd
    have hh : HasFDerivAt (fun z => (-k z,R z)) _ y := hk.hasFDerivAt.neg.prodMk hr.hasFDerivAt
    change fderiv ℝ (fun z => (-k z,R z)) y a = _
    rw [hh.fderiv]
    rfl
  change fderiv ℝ Q (c (m.map s)) (j a) = _
  rw [cj]
  exact dQ.symm.trans der

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] in
/-- Restricting the ambient product symbol to two tangent input vectors
and then combining the normal and tangential parts of a third vector. -/
theorem productSymbol_add_normal (p : M) (a : ℝ × X) (w : X) :
    A.productSymbol L p a (0,w) =
      a.1 • A.productSymbol L p (1,0) (0,w) + A.productSymbol L p (0,a.2) (0,w) := by
  have eq : a = a.1 • ((1:ℝ),(0:X)) + (0,a.2) := by ext <;> simp
  conv_lhs => rw [eq]
  unfold productSymbol
  simp only [map_add,map_smul,add_apply,smul_apply]

/-- The complete spatial-input ambient curvature in the adapted model,
including both its spatial Gauss component and its normal Codazzi
component. Every curvature appearing here is the native curvature of the
corresponding Levi-Civita connection. -/
theorem productCurvature_split
    (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (smet : m.inducedMetric.Compatible C) (stor : C.torsion = 0)
    (sreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn X ∞ C.toFun U)
    (hK : m.HasSecondForm K)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) (hs : s ∈ A.domain)
    (eqK : K s = m.normalDerivativeForm D (A.adaptedField L (1,0)) s)
    (a b w : X) :
    L.symm (mvfderiv Iₘ (A.ambientChart L) (m.map s)
      (CurvatureOperator.curvatureTensor D hreg htor (m.map s)
        (A.adaptedField L (0,a) (m.map s)) (A.adaptedField L (0,b) (m.map s))
        (A.adaptedField L (0,w) (m.map s)))) =
      (-fderiv ℝ (fun y => A.formInChart K y b w) (A.u s) a +
        fderiv ℝ (fun y => A.formInChart K y a w) (A.u s) b -
        K s (AtlasChart.field A.u a s)
          (AtlasChart.field A.u (AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s w b) s) +
        K s (AtlasChart.field A.u b s)
          (AtlasChart.field A.u (AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s w a) s),
        mvfderiv Iₛ A.u s (CurvatureOperator.curvatureTensor C sreg stor s
          (AtlasChart.field A.u a s) (AtlasChart.field A.u b s) (AtlasChart.field A.u w s)) +
        K s (AtlasChart.field A.u b s) (AtlasChart.field A.u w s) •
          mvfderiv Iₛ (A.u : S → X) s (m.shape K s (AtlasChart.field A.u a s)) -
        K s (AtlasChart.field A.u a s) (AtlasChart.field A.u w s) •
          mvfderiv Iₛ (A.u : S → X) s (m.shape K s (AtlasChart.field A.u b s))) := by
  let c := A.ambientChart L
  let p := m.map s
  let Γ := AtlasChart.connectionSymbol (Module.finBasis ℝ V) c D
  let T := AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C
  have ap : p ∈ c.source := A.ambientChart_point L s hs
  have sm := (AtlasChart.metricSymbol_smooth G.toPseudoRiemannianMetric D hmet htor c
    (A.ambientChart_atlas L)).contDiffAt (c.open_target.mem_nhds (c.map_source ap))
  have der (u v : ℝ × X) (a : V) :
      L.symm (fderiv ℝ (fun y => Γ (c.symm y) (L u) (L v)) (c p) a) =
        fderiv ℝ (fun y => A.productSymbol L (c.symm y) u v) (c p) a := by
    have ff : ContDiffAt ℝ ∞ (fun y => Γ (c.symm y) (L u) (L v)) (c p) :=
      (sm.clm_apply (contDiffAt_const (c := L u))).clm_apply (contDiffAt_const (c := L v))
    have f := ff.differentiableAt (by simp)
    have ch := L.symm.toContinuousLinearMap.hasFDerivAt.comp (c p) f.hasFDerivAt
    exact (congrArg (fun T : V →L[ℝ] ℝ × X => T a) ch.fderiv).symm
  have raw := congrArg L.symm (AtlasChart.curvatureTensor_chart (Module.finBasis ℝ V) c
    (A.ambientChart_atlas L) D hreg htor ap (L (0,a)) (L (0,b)) (L (0,w)))
  have eq : L.symm (mvfderiv Iₘ c p (CurvatureOperator.curvatureTensor D hreg htor p
      (A.adaptedField L (0,a) p) (A.adaptedField L (0,b) p) (A.adaptedField L (0,w) p))) =
      fderiv ℝ (fun y => A.productSymbol L (c.symm y) (0,w) (0,b)) (c p) (L (0,a)) -
      fderiv ℝ (fun y => A.productSymbol L (c.symm y) (0,w) (0,a)) (c p) (L (0,b)) +
      A.productSymbol L p (A.productSymbol L p (0,w) (0,b)) (0,a) -
      A.productSymbol L p (A.productSymbol L p (0,w) (0,a)) (0,b) := by
    simp only [map_add,map_sub] at raw
    change _ = L.symm (fderiv ℝ (fun y => Γ (c.symm y) (L (0,w)) (L (0,b))) (c p) (L (0,a))) -
      L.symm (fderiv ℝ (fun y => Γ (c.symm y) (L (0,w)) (L (0,a))) (c p) (L (0,b))) +
      L.symm (Γ p (Γ p (L (0,w)) (L (0,b))) (L (0,a))) -
      L.symm (Γ p (Γ p (L (0,w)) (L (0,a))) (L (0,b))) at raw
    rw [der,der] at raw
    have rr : L.symm (mvfderiv Iₘ c p (CurvatureOperator.curvatureTensor D hreg htor p
        (A.adaptedField L (0,a) p) (A.adaptedField L (0,b) p) (A.adaptedField L (0,w) p))) = _ := raw
    rw [rr]
    unfold productSymbol
    change _ = _ - _ + L.symm (Γ p (L (L.symm (Γ p (L (0,w)) (L (0,b))))) (L (0,a))) -
      L.symm (Γ p (L (L.symm (Γ p (L (0,w)) (L (0,a))))) (L (0,b)))
    rw [L.apply_symm_apply,L.apply_symm_apply]
  have split := A.spatial_symbol_split L K C hmet htor smet stor hK s hs
  rw [eq,A.spatial_symbol_rate L K C hmet htor smet stor hK smoothK s hs a w b,
    A.spatial_symbol_rate L K C hmet htor smet stor hK smoothK s hs b w a,split w b,split w a]
  rw [A.productSymbol_add_normal L p (-K s (AtlasChart.field A.u b s) (AtlasChart.field A.u w s),T s w b) a,
    A.productSymbol_add_normal L p (-K s (AtlasChart.field A.u a s) (AtlasChart.field A.u w s),T s w a) b]
  change _ - _ + ((-K s (AtlasChart.field A.u b s) (AtlasChart.field A.u w s)) •
      A.productSymbol L p (1,0) (0,a) + A.productSymbol L p (0,T s w b) (0,a)) -
    ((-K s (AtlasChart.field A.u a s) (AtlasChart.field A.u w s)) •
      A.productSymbol L p (1,0) (0,b) + A.productSymbol L p (0,T s w a) (0,b)) = _
  rw [split (T s w b) a,split (T s w a) b,
    A.normal_symbol_split L K hmet s hs eqK a,A.normal_symbol_split L K hmet s hs eqK b]
  have sr := AtlasChart.curvatureTensor_chart (Module.finBasis ℝ X) A.u A.u_atlas
    C sreg stor hs.1 a b w
  rw [sr]
  apply Prod.ext
  · change -fderiv ℝ (fun y => A.formInChart K y b w) (A.u s) a -
      (-fderiv ℝ (fun y => A.formInChart K y a w) (A.u s) b) +
      ((-K s (AtlasChart.field A.u b s) (AtlasChart.field A.u w s)) * 0 -
        K s (AtlasChart.field A.u a s) (AtlasChart.field A.u (T s w b) s)) -
      ((-K s (AtlasChart.field A.u a s) (AtlasChart.field A.u w s)) * 0 -
        K s (AtlasChart.field A.u b s) (AtlasChart.field A.u (T s w a) s)) = _
    dsimp [T]
    ring
  · change (fderiv ℝ (fun y => T (A.u.symm y) w b) (A.u s) a -
      fderiv ℝ (fun y => T (A.u.symm y) w a) (A.u s) b) +
      ((-K s (AtlasChart.field A.u b s) (AtlasChart.field A.u w s)) •
        (-mvfderiv Iₛ (A.u : S → X) s (m.shape K s (AtlasChart.field A.u a s))) + T s (T s w b) a) -
      ((-K s (AtlasChart.field A.u a s) (AtlasChart.field A.u w s)) •
        (-mvfderiv Iₛ (A.u : S → X) s (m.shape K s (AtlasChart.field A.u b s))) + T s (T s w a) b) = _
    simp only [neg_smul,smul_neg,neg_neg]
    dsimp [T]
    abel


end SpacelikeMarking.GaussianPatch
end TruthMines.Core.Geometry.Lorentzian
