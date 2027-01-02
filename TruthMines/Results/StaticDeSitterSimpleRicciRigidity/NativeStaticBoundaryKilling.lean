/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryRotationSmooth
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryCritical
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation

/-! # The actual rotational Killing field

In the two-dimensional positive metric, the nonzero vector and its
quarter-turn span the tangent plane. Differentiating the true metric
pairings proves the rotation is parallel, then the reciprocal Hessian
gives the genuine Killing field and its covariant derivative.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M
local notation "BF" => PseudoRiemannianMetric.TangentField I2 H

theorem staticBoundaryRotation_orthogonal (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (v : TangentSpace I2 p) :
    (staticBoundaryMetric S).form p (staticBoundaryRotation S p v) v=0 := by
  have h := staticBoundaryRotation_antisymmetric S p v v
  rw [(staticBoundaryMetric S).symmetric p v] at h
  linarith

private theorem staticBoundaryRotation_pair_span (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (v w : TangentSpace I2 p) (hv : v≠0)
    (h₀ : (staticBoundaryMetric S).form p w v=0)
    (h₁ : (staticBoundaryMetric S).form p w (staticBoundaryRotation S p v)=0) :
    w=0 := by
  let g := staticBoundaryMetric S
  let J := staticBoundaryRotation S p
  let e : Fin 2 → TangentSpace I2 p := ![v,J v]
  have hvp : 0<g.form p v v := staticBoundaryMetric_positive S p v hv
  have hos : g.form p (J v) v=0 := staticBoundaryRotation_orthogonal S p v
  have hso : g.form p v (J v)=0 := (g.symmetric p v (J v)).trans hos
  have hii : g.form p (J v) (J v)=g.form p v v := staticBoundaryRotation_isometry S p v v
  have hli : LinearIndependent ℝ e := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    fin_cases i
    · have h := congrArg (fun z => g.form p z v) ha
      simp only [Fin.sum_univ_two,e,Matrix.cons_val_zero,Matrix.cons_val_one,map_add,add_apply,map_smul,smul_apply,
        smul_eq_mul,hos,mul_zero,add_zero,map_zero,zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right hvp.ne'
    · have h := congrArg (fun z => g.form p z (J v)) ha
      simp only [Fin.sum_univ_two,e,Matrix.cons_val_zero,Matrix.cons_val_one,map_add,add_apply,map_smul,smul_apply,
        smul_eq_mul,hso,hii,mul_zero,zero_add,map_zero,zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right hvp.ne'
  have hd : Fintype.card (Fin 2)=Module.finrank ℝ (TangentSpace I2 p) := by
    change Fintype.card (Fin 2)=Module.finrank ℝ Euc2
    simp [StaticBoundaryEuc]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hd
  have hb (i : Fin 2) : b i=e i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  change g.form p w v=0 at h₀
  change g.form p w (J v)=0 at h₁
  have hz : g.form p w w=0 := by
    calc
      _ = g.form p w (∑ i,b.repr w i • b i) := by rw [b.sum_repr]
      _ = _ := by
        simp only [Fin.sum_univ_two,hb,e,Matrix.cons_val_zero,Matrix.cons_val_one,map_add,map_smul,
          smul_eq_mul,h₀,h₁,mul_zero,add_zero]
  by_contra hn
  exact (staticBoundaryMetric_positive S p w hn).ne' hz

private theorem staticBoundaryRotation_parallel_nonzero (S : CompactOrientedStaticDeSitterTriple M)
    (X : BF) {p : H} (hX : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% X) p)
    (hn : X p≠0) (v : TangentSpace I2 p) :
    staticBoundaryCov S (fun q => staticBoundaryRotation S q (X q)) p v =
      staticBoundaryRotation S p (staticBoundaryCov S X p v) := by
  let g := staticBoundaryMetric S
  let D := staticBoundaryCov S
  let J := staticBoundaryRotation S
  let Y := fun q => J q (X q)
  have hY := staticBoundaryRotation_smoothAt S X hX
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have ho : g.pairField Y X=fun _=>0 := funext fun q=>staticBoundaryRotation_orthogonal S q (X q)
  have hi : g.pairField Y Y=g.pairField X X := funext fun q=>staticBoundaryRotation_isometry S q (X q) (X q)
  have ho' := staticBoundaryCov_compatible S p Y X hy hx v
  change mvfderiv I2 (g.pairField Y X) p v =
    g.form p (D Y p v) (X p)+g.form p (D X p v) (Y p) at ho'
  rw [ho,mvfderiv_const,zero_apply,g.symmetric p (D X p v) (Y p)] at ho'
  have hiY := staticBoundaryCov_compatible S p Y Y hy hy v
  have hiX := staticBoundaryCov_compatible S p X X hx hx v
  change mvfderiv I2 (g.pairField Y Y) p v =
    g.form p (D Y p v) (Y p)+g.form p (D Y p v) (Y p) at hiY
  change mvfderiv I2 (g.pairField X X) p v =
    g.form p (D X p v) (X p)+g.form p (D X p v) (X p) at hiX
  rw [hi,hiX] at hiY
  let d := D Y p v-J p (D X p v)
  have h₀ : g.form p d (X p)=0 := by
    change g.form p (D Y p v-J p (D X p v)) (X p)=0
    simp only [map_sub,sub_apply]
    rw [show g.form p (J p (D X p v)) (X p)= -g.form p (D X p v) (Y p) from
      staticBoundaryRotation_antisymmetric S p (D X p v) (X p),
      g.symmetric p (D X p v) (Y p)]
    linarith
  have h₁ : g.form p d (J p (X p))=0 := by
    change g.form p (D Y p v-J p (D X p v)) (Y p)=0
    simp only [map_sub,sub_apply]
    rw [show g.form p (J p (D X p v)) (Y p)=g.form p (D X p v) (X p) from
      staticBoundaryRotation_isometry S p (D X p v) (X p)]
    linarith
  exact sub_eq_zero.mp (staticBoundaryRotation_pair_span S p (X p) d hn h₀ h₁)

/-- Actual covariant differentiation commutes with the globally
constructed orientation rotation, including at zeros of the field. -/
theorem staticBoundaryRotation_parallel (S : CompactOrientedStaticDeSitterTriple M)
    (X : BF) {p : H} (hX : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% X) p)
    (v : TangentSpace I2 p) :
    staticBoundaryCov S (fun q => staticBoundaryRotation S q (X q)) p v =
      staticBoundaryRotation S p (staticBoundaryCov S X p v) := by
  by_cases hn : X p≠0
  · exact staticBoundaryRotation_parallel_nonzero S X hX hn v
  have hz : X p=0 := not_ne_iff.mp hn
  let D := staticBoundaryCov S
  let J := staticBoundaryRotation S
  let F := staticBoundaryFrame p (EuclideanSpace.single 0 1)
  let c := staticBoundaryChart p
  have hp : p∈c.source := staticBoundaryChart_mem p
  have hc : c∈IsManifold.maximalAtlas I2 ∞ H := IsManifold.chart_mem_maximalAtlas p
  have hF := staticBoundaryFrame_smooth p (EuclideanSpace.single 0 1) hp
  have hFn : F p≠0 := by
    have h := AtlasChart.push_field c hc (EuclideanSpace.single 0 1) hp
    change mfderiv I2 I2 c p (F p)=(EuclideanSpace.single (0:Fin 2) (1:ℝ)) at h
    intro h0
    rw [h0,map_zero] at h
    have ht := congrArg (fun z : Euc2 => z 0) h
    simp at ht
  have hXF : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% (X+F)) p := hX.add_section hF
  have hXFn : (X+F) p≠0 := by change X p+F p≠0; rw [hz,zero_add]; exact hFn
  have hFder := staticBoundaryRotation_parallel_nonzero S F hF hFn v
  have hXFder := staticBoundaryRotation_parallel_nonzero S (X+F) hXF hXFn v
  let Y := fun q => J q (X q)
  let Z := fun q => J q (F q)
  have hY := (staticBoundaryRotation_smoothAt S X hX).mdifferentiableAt (by simp)
  have hZ := (staticBoundaryRotation_smoothAt S F hF).mdifferentiableAt (by simp)
  have he : (fun q=>staticBoundaryRotation S q ((X+F) q))=Y+Z := by
    funext q
    exact map_add (J q) (X q) (F q)
  rw [he,D.isCovariantDerivativeOnUniv.add hY hZ,
    D.isCovariantDerivativeOnUniv.add (hX.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))] at hXFder
  change D Y p v+D Z p v=J p (D X p v+D F p v) at hXFder
  rw [map_add,show D Z p v=J p (D F p v) from hFder] at hXFder
  exact add_right_cancel hXFder

/-- The actual orientation-rotated gradient of the reciprocal. -/
def staticBoundaryRotationalField (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : BF :=
  fun p => staticBoundaryRotation S p (staticBoundaryGrad (staticBoundaryMetric S)
    (staticBoundaryReciprocal S hgap) p)

theorem staticBoundaryRotationalField_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I2 StaticBoundaryModel.tangent ∞ (T% (staticBoundaryRotationalField S hgap)) :=
  fun p => staticBoundaryRotation_smoothAt S _
    (staticBoundaryGrad_smoothAt _ _ (staticBoundaryReciprocal_smooth S hgap p))

section Covariance
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem staticBoundaryRotationalField_cov (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) (v : TangentSpace I2 p) :
    staticBoundaryCov S (staticBoundaryRotationalField S hgap) p v =
      staticBoundaryReciprocalHalfLap S hgap p • staticBoundaryRotation S p v := by
  let G := staticBoundaryGrad (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap)
  rw [show staticBoundaryRotationalField S hgap=(fun q=>staticBoundaryRotation S q (G q)) from rfl,
    staticBoundaryRotation_parallel S G (staticBoundaryGrad_smoothAt _ _
      (staticBoundaryReciprocal_smooth S hgap p)) v,
    show staticBoundaryCov S G p v=staticBoundaryReciprocalHalfLap S hgap p • v from
      staticBoundaryReciprocal_hessian_operator S hgap p v,map_smul]

theorem staticBoundaryRotationalField_killing (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    (staticBoundaryMetric S).IsIntrinsicKillingOn (staticBoundaryRotationalField S hgap) univ := by
  let g := staticBoundaryMetric S
  let X := staticBoundaryRotationalField S hgap
  apply (g.isIntrinsicKillingOn_iff_deformation (staticBoundaryCov S)
    (staticBoundaryCov_compatible S) (staticBoundaryCov_torsionFree S) X univ
    (fun p _ => (staticBoundaryRotationalField_smooth S hgap p).mdifferentiableAt (by simp))).2
  intro p _
  ext u v
  change g.form p (staticBoundaryCov S X p u) v +
    g.form p (staticBoundaryCov S X p v) u=0
  rw [staticBoundaryRotationalField_cov,staticBoundaryRotationalField_cov]
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [show g.form p (staticBoundaryRotation S p u) v = -g.form p u (staticBoundaryRotation S p v)
    from staticBoundaryRotation_antisymmetric S p u v,
    g.symmetric p u (staticBoundaryRotation S p v)]
  ring

end Covariance

theorem staticBoundaryRotationalField_zero_iff (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    staticBoundaryRotationalField S hgap p=0 ↔ staticBoundaryReciprocalEnergy S hgap p=0 := by
  rw [staticBoundaryReciprocalEnergy_eq_zero]
  let G := staticBoundaryGrad (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap) p
  change staticBoundaryRotation S p G=0 ↔ G=0
  constructor
  · intro h
    have hh := staticBoundaryRotation_square S p G
    rw [h,map_zero] at hh
    exact neg_eq_zero.mp hh.symm
  · intro h
    rw [h,map_zero]

theorem staticBoundaryRotationalField_reciprocal_rate_zero (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    mvfderiv I2 (staticBoundaryReciprocal S hgap) p (staticBoundaryRotationalField S hgap p)=0 := by
  let g := staticBoundaryMetric S
  let G := staticBoundaryGrad g (staticBoundaryReciprocal S hgap) p
  rw [← staticBoundaryGrad_pair g (staticBoundaryReciprocal S hgap),
    show staticBoundaryRotationalField S hgap p=staticBoundaryRotation S p G from rfl,
    g.symmetric p G]
  exact staticBoundaryRotation_orthogonal S p G

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
