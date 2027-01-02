/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryAtlas
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticTiltConservation
import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InducedMetric
import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Tactic.Linarith

/-! # The actual induced positive metric and Levi-Civita connection

The native boundary has its genuine pullback metric. Smoothness follows
by applying the ambient metric to the true tangent map of the inclusion.
The genuine Levi-Civita connection is constructed by metric adjustment,
then its smoothness follows from its metric-compatible torsion-free
chart coefficients. The image tangent plane is the orthogonal complement
of the actual nonzero lapse gradient, through the horizon.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M

def staticBoundaryForm (S : CompactOrientedStaticDeSitterTriple M) (p : H) :
    TangentSpace I2 p →L[ℝ] TangentSpace I2 p →L[ℝ] ℝ :=
  (S.g.form p.1).bilinearComp (staticBoundaryDifferential p) (staticBoundaryDifferential p)

theorem staticBoundaryForm_pair (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u v : TangentSpace I2 p) :
    staticBoundaryForm S p u v =
      S.g.form p.1 (staticBoundaryDifferential p u) (staticBoundaryDifferential p v) := rfl

theorem staticBoundaryForm_positive (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u : TangentSpace I2 p) (hu : u ≠ 0) :
    0 < staticBoundaryForm S p u u := by
  rw [staticBoundaryForm_pair]
  apply S.riemannian
  intro h
  apply hu
  exact (staticBoundaryDifferential_injective p) (h.trans (map_zero _).symm)

theorem staticBoundaryForm_smooth (S : CompactOrientedStaticDeSitterTriple M) :
    ContMDiff I2 (ModelWithCorners.prod I2 𝓘(ℝ,Euc2 →L[ℝ] Euc2 →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (Euc2 →L[ℝ] Euc2 →L[ℝ] ℝ) p (staticBoundaryForm S p)) := by
  apply AtlasChart.bilinearSection_smooth_of_fields
  intro c hc p hp u v
  have hi := staticBoundaryInclusion_smooth p
  have pushed (w : Euc2) : ContMDiffAt I2 I3.tangent ∞
      (fun q => TotalSpace.mk' Euc3 q.1 (staticBoundaryDifferential q (AtlasChart.field c w q))) p := by
    have hm : ContMDiffAt StaticBoundaryModel.tangent I3.tangent ∞
        (tangentMap I2 I3 staticBoundaryInclusion) ⟨p,AtlasChart.field c w p⟩ :=
      hi.contMDiffAt_tangentMap (by simp)
    exact hm.comp p (AtlasChart.field_smooth c hc w hp)
  have hf : ContMDiffAt I2 (ModelWithCorners.prod I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ)
         (E := fun x : M => TangentSpace I3 x →L[ℝ] TangentSpace I3 x →L[ℝ] ℝ)
         q.1 (S.g.form q.1)) p :=
    (S.g.smooth_form p.1).comp p hi
  have h : ContMDiffAt I2 (ModelWithCorners.prod I3 𝓘(ℝ,ℝ)) ∞
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.1
        (staticBoundaryForm S q (AtlasChart.field c u q) (AtlasChart.field c v q))) p :=
    hf.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (pushed u) (pushed v)
  have hcoord := (Bundle.contMDiffAt_totalSpace.mp h).2
  simpa only [Trivial.fiberBundle_trivializationAt',Trivial.trivialization_apply] using hcoord

/-- Genuine induced metric on the actual native horizon. -/
def staticBoundaryMetric (S : CompactOrientedStaticDeSitterTriple M) :
    PseudoRiemannianMetric I2 H where
  form := staticBoundaryForm S
  smooth_form := staticBoundaryForm_smooth S
  symmetric p u v := S.g.symmetric p.1 _ _
  nondegenerate p := by
    intro u v e
    by_contra h
    have hh := staticBoundaryForm_positive S p (u-v) (sub_ne_zero.mpr h)
    have hz : staticBoundaryForm S p (u-v) = 0 := by rw [map_sub,e,sub_self]
    rw [hz,zero_apply] at hh
    exact (lt_irrefl 0) hh

theorem staticBoundaryMetric_pair (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u v : TangentSpace I2 p) :
    (staticBoundaryMetric S).form p u v =
      S.g.form p.1 (staticBoundaryDifferential p u) (staticBoundaryDifferential p v) := rfl

theorem staticBoundaryMetric_positive (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u : TangentSpace I2 p) (hu : u ≠ 0) :
    0 < (staticBoundaryMetric S).form p u u := staticBoundaryForm_positive S p u hu

/-- Actual metric adjustment of the torsion-free reference connection. -/
def staticBoundaryCov (S : CompactOrientedStaticDeSitterTriple M) :
    CovariantDerivative I2 Euc2 (TangentSpace I2 : H → Type _) :=
  (staticBoundaryMetric S).adjusted AtlasConnection.chosenFlat

theorem staticBoundaryCov_compatible (S : CompactOrientedStaticDeSitterTriple M) :
    (staticBoundaryMetric S).Compatible (staticBoundaryCov S) :=
  (staticBoundaryMetric S).adjusted_compatible AtlasConnection.chosenFlat

theorem staticBoundaryCov_torsionFree (S : CompactOrientedStaticDeSitterTriple M) :
    (staticBoundaryCov S).torsion = 0 :=
  (staticBoundaryMetric S).adjusted_torsion_free AtlasConnection.chosenFlat AtlasConnection.chosenFlat_torsion

theorem staticBoundaryCov_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (U : Set H) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn Euc2 ∞ (staticBoundaryCov S).toFun U :=
  PseudoRiemannianMetric.compatible_torsionFree_smooth (staticBoundaryMetric S) (staticBoundaryCov S)
    (staticBoundaryCov_compatible S) (staticBoundaryCov_torsionFree S) U hU

/-- The genuine tangential derivative of the lapse is zero. -/
theorem staticBoundaryDifferential_lapse_zero (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u : TangentSpace I2 p) :
    mvfderiv I3 S.V p.1 (staticBoundaryDifferential p u) = 0 := by
  have hV := (S.V_smooth (staticBoundaryInclusion p)).mdifferentiableAt (by simp)
  have hi := (staticBoundaryInclusion_smooth p).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply p hV hi u
  have he : S.V ∘ (staticBoundaryInclusion : H → M) = fun _ => 0 :=
    funext fun q => S.V_zero_boundary q.1 q.2
  rw [he,mvfderiv_const,zero_apply] at h
  exact h.symm

theorem staticBoundaryDifferential_normal_orthogonal (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u : TangentSpace I2 p) :
    S.g.form p.1 (riemannianGrad S.g S.V p.1) (staticBoundaryDifferential p u) = 0 :=
  (staticGrad_pair S p.1 (staticBoundaryDifferential p u)).trans (staticBoundaryDifferential_lapse_zero S p u)

/-- The actual tangent image is precisely the orthogonal complement
of the nonzero physical lapse gradient, by a genuine dimension argument. -/
theorem staticBoundaryDifferential_range_normal (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (w : TangentSpace I3 p.1) :
    w ∈ range (staticBoundaryDifferential p) ↔ S.g.form p.1 (riemannianGrad S.g S.V p.1) w = 0 := by
  let B := riemannianGrad S.g S.V p.1
  let L := staticBoundaryDifferential p
  let N := (S.g.form p.1 B).toLinearMap
  have hB : B ≠ 0 := S.gradV_nonvanishing_boundary p.1 p.2
  have hn : 0 < N B := S.riemannian p.1 B hB
  have hr : LinearMap.range N = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨(x/N B) • B,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne']
  have hd : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj (staticBoundaryDifferential_injective p)]
    change Module.finrank ℝ Euc2 = 2
    simp [StaticBoundaryEuc]
  have hk : Module.finrank ℝ (LinearMap.ker N) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker N
    rw [hr,finrank_top,Module.finrank_self] at h
    change 1 + Module.finrank ℝ (LinearMap.ker N) = Module.finrank ℝ Euc3 at h
    simp [Euc3] at h
    omega
  have hle : LinearMap.range L.toLinearMap ≤ LinearMap.ker N := by
    rintro _ ⟨u,rfl⟩
    exact staticBoundaryDifferential_normal_orthogonal S p u
  have hEq := Submodule.eq_of_le_of_finrank_eq hle (hd.trans hk.symm)
  change w ∈ LinearMap.range L.toLinearMap ↔ w ∈ LinearMap.ker N
  rw [hEq]

/-- The actual boundary tangent plane is perpendicular to every unit
section of the simple greatest Weyl eigenline. -/
theorem staticBoundaryDifferential_eigen_orthogonal (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) (nu : TangentSpace I3 p.1)
    (hn : S.g.form p.1 nu nu=1)
    (he : ∀ u, staticWeyl3 S p.1 nu u=staticWeylLargest S hgap p.1*S.g.form p.1 nu u)
    (v : TangentSpace I2 p) : S.g.form p.1 nu (staticBoundaryDifferential p v) = 0 := by
  have hB := staticBoundary_grad_eq_normal_projection S hgap p.2 nu
    (staticWeylLargest_pos S hgap p.1) hn he
  have h := staticBoundaryDifferential_normal_orthogonal S p v
  rw [hB,map_smul,smul_apply,smul_eq_mul] at h
  have hc : S.g.form p.1 (riemannianGrad S.g S.V p.1) nu ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hB
    exact S.gradV_nonvanishing_boundary p.1 p.2 hB
  exact (mul_eq_zero.mp h).resolve_left hc

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
