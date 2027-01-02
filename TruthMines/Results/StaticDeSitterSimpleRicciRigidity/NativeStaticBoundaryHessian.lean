/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryGauss
import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticGradientTraceSmooth
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import TruthMines.Core.Analysis.MatrixSmoothness.Manifold
import Mathlib.Tactic.Ring

/-! # Intrinsic horizon reciprocal-scale equation

Smooth intrinsic gradient and Hessian on the genuine boundary. The
actual restriction Hessian agrees with the ambient Hessian on tangent
vectors because the actual boundary connection is totally geodesic.
The ambient pure trace identity therefore becomes the actual
two-dimensional umbilic-potential equation of BY3 §3.1 Step 4.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M
local notation "AF" => PseudoRiemannianMetric.TangentField I3 M
local notation "BF" => PseudoRiemannianMetric.TangentField I2 H

/-- The genuine gradient on the native two-dimensional horizon. -/
def staticBoundaryGrad (g : PseudoRiemannianMetric I2 H) (f : H → ℝ) : BF :=
  fun p => (g.musical p).symm (mfderiv I2 𝓘(ℝ,ℝ) f p).toLinearMap

theorem staticBoundaryGrad_pair (g : PseudoRiemannianMetric I2 H) (f : H → ℝ)
    (p : H) (u : TangentSpace I2 p) :
    g.form p (staticBoundaryGrad g f p) u = mvfderiv I2 f p u :=
  congrArg (fun L : Module.Dual ℝ (TangentSpace I2 p) => L u)
    ((g.musical p).apply_symm_apply (mfderiv I2 𝓘(ℝ,ℝ) f p).toLinearMap)

theorem staticBoundaryScalarRate_smoothAt (f : H → ℝ) (X : BF) {p : H}
    (hf : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ f p)
    (hX : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% X) p) :
    ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (fun q => mvfderiv I2 f q (X q)) p := by
  have htm := hf.contMDiffAt_tangentMap (X := ⟨p,X p⟩)
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hc := htm.comp p hX
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).contMDiffAt.comp p hc

private theorem staticBoundary_chartField_basis (e : OpenPartialHomeomorph H Euc2)
    (he : e ∈ IsManifold.maximalAtlas I2 ∞ H) {p : H} (hp : p ∈ e.source) (i : Fin 2) :
    AtlasChart.field e (EuclideanSpace.single i 1) p = chartBasis he hp i := by
  apply (chartCoordEquiv he hp).injective
  change mfderiv I2 I2 e p (AtlasChart.field e (EuclideanSpace.single i 1) p) =
    (chartCoordEquiv he hp) ((chartCoordEquiv he hp).symm ((EuclideanSpace.basisFun (Fin 2) ℝ) i))
  rw [AtlasChart.push_field e he _ hp,ContinuousLinearEquiv.apply_symm_apply,EuclideanSpace.basisFun_apply]

private theorem staticBoundaryGrad_chart_sum (g : PseudoRiemannianMetric I2 H) (f : H → ℝ)
    (e : OpenPartialHomeomorph H Euc2)
    (he : e ∈ IsManifold.maximalAtlas I2 ∞ H) {p : H} (hp : p ∈ e.source) :
    let X := fun i : Fin 2 => AtlasChart.field e (EuclideanSpace.single i 1)
    let G : Matrix (Fin 2) (Fin 2) ℝ := fun i j => g.form p (X i p) (X j p)
    staticBoundaryGrad g f p = ∑ i, (∑ j, G⁻¹ i j * mvfderiv I2 f p (X j p)) • X i p := by
  let b := chartBasis he hp
  let X := fun i : Fin 2 => AtlasChart.field e (EuclideanSpace.single i 1)
  let G : Matrix (Fin 2) (Fin 2) ℝ := fun i j => g.form p (X i p) (X j p)
  let w := staticBoundaryGrad g f p
  change w = ∑ i, (∑ j, G⁻¹ i j * mvfderiv I2 f p (X j p)) • X i p
  have hX (i : Fin 2) : X i p = b i := staticBoundary_chartField_basis e he hp i
  have hG : G = ChartMetricGram.gram g p b := by
    ext i j
    change g.form p (X i p) (X j p) = g.form p (b i) (b j)
    rw [hX,hX]
  have hc (i : Fin 2) : ∑ j, G⁻¹ i j * mvfderiv I2 f p (X j p) = b.repr w i := by
    have h := congrFun (ChartMetricGram.raise_components g p b w) i
    change ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j *
      g.form p (staticBoundaryGrad g f p) (b j) = b.repr w i at h
    simpa only [hG,hX,staticBoundaryGrad_pair] using h
  calc
    _ = ∑ i, b.repr w i • b i := (b.sum_repr w).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => by rw [hc,hX])

theorem staticBoundaryGrad_smoothAt (g : PseudoRiemannianMetric I2 H) (f : H → ℝ)
    {p : H} (hf : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ f p) :
    ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% (staticBoundaryGrad g f)) p := by
  let e := chartAt Euc2 p
  have he : e ∈ IsManifold.maximalAtlas I2 ∞ H := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source Euc2 p
  let X := fun i : Fin 2 => AtlasChart.field e (EuclideanSpace.single i 1)
  let G (q : H) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => g.form q (X i q) (X j q)
  let a (i : Fin 2) (q : H) := ∑ j, (G q)⁻¹ i j * mvfderiv I2 f q (X j q)
  have hx (i : Fin 2) := AtlasChart.field_smooth e he (EuclideanSpace.single i 1) hp
  have hg (i j : Fin 2) : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (fun q => G q i j) p :=
    (Bundle.contMDiffAt_section p).mp ((g.smooth_form p).clm_bundle_apply₂ (hx i) (hx j))
  have hd : (G p).det ≠ 0 := by
    have heq : G p = ChartMetricGram.gram g p (chartBasis he hp) := by
      ext i j
      change g.form p (X i p) (X j p) = _
      rw [show X i p = chartBasis he hp i from staticBoundary_chartField_basis e he hp i,
        show X j p = chartBasis he hp j from staticBoundary_chartField_basis e he hp j]
      rfl
    rw [heq]
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartMetricGram.gram_unit g p (chartBasis he hp))))
  have ha (i : Fin 2) : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (a i) p := by
    refine ContMDiffAt.sum fun j _ => ?_
    change ContMDiffAt I2 𝓘(ℝ,ℝ) ∞
      ((fun q => (G q)⁻¹ i j) • (fun q => mvfderiv I2 f q (X j q))) p
    exact (TruthMines.Core.Analysis.MatrixSmoothness.contMDiffAt_inv_entry hg hd i j).smul
      (staticBoundaryScalarRate_smoothAt f (X j) hf (hx j))
  have hs : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% (fun q => ∑ i, a i q • X i q)) p :=
    ContMDiffAt.sum_section (s := Finset.univ) (t := fun i => a i • X i)
      (fun i _ => (ha i).smul_section (hx i))
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  have h := staticBoundaryGrad_chart_sum g f e he hq
  change (⟨q,staticBoundaryGrad g f q⟩ : TangentBundle I2 H) = ⟨q,∑ i, a i q • X i q⟩
  rw [h]

/-- The actual projected ambient gradient is a genuine smooth ambient
germ near any horizon point, since its physical lapse gradient is nonzero. -/
def staticBoundaryProjectedGrad (S : CompactOrientedStaticDeSitterTriple M) (f : M → ℝ) : AF :=
  fun q =>
    let B := riemannianGrad S.g S.V q
    let G := riemannianGrad S.g f q
    G - (S.g.form q B G / S.g.form q B B) • B

theorem staticBoundaryGrad_projection (S : CompactOrientedStaticDeSitterTriple M) (f : M → ℝ)
    (p : H) (hf : MDifferentiableAt I3 𝓘(ℝ,ℝ) f p.1) :
    staticBoundaryDifferential p (staticBoundaryGrad (staticBoundaryMetric S)
      (f ∘ staticBoundaryInclusion) p) = staticBoundaryProjectedGrad S f p.1 := by
  let B := riemannianGrad S.g S.V p.1
  let G := riemannianGrad S.g f p.1
  let A := staticBoundaryProjectedGrad S f p.1
  have hn : 0 < S.g.form p.1 B B := S.riemannian p.1 B (S.gradV_nonvanishing_boundary p.1 p.2)
  have hA : S.g.form p.1 B A=0 := by
    unfold A staticBoundaryProjectedGrad
    change S.g.form p.1 B (G - (S.g.form p.1 B G/S.g.form p.1 B B) • B)=0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne',sub_self]
  obtain ⟨v,hv⟩ := (staticBoundaryDifferential_range_normal S p A).mpr hA
  change staticBoundaryDifferential p (staticBoundaryGrad (staticBoundaryMetric S)
    (f ∘ staticBoundaryInclusion) p) = A
  rw [← hv]
  congr 1
  apply (staticBoundaryMetric S).eq_of_form_eq
  intro u
  rw [staticBoundaryGrad_pair,staticBoundaryScalarRate_composition f p u hf,
    staticBoundaryMetric_pair,hv,← riemannianGrad_pair]
  change S.g.form p.1 G (staticBoundaryDifferential p u) =
    S.g.form p.1 (G - (S.g.form p.1 B G/S.g.form p.1 B B) • B) (staticBoundaryDifferential p u)
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
  rw [show S.g.form p.1 B (staticBoundaryDifferential p u)=0 from
    staticBoundaryDifferential_normal_orthogonal S p u,mul_zero,sub_zero]

/-- Intrinsic Hessian agrees with the ambient Hessian on the tangent
plane of the totally-geodesic horizon. -/
theorem staticBoundaryHessian_restrict (S : CompactOrientedStaticDeSitterTriple M)
    (f : M → ℝ) (hf : ContMDiff I3 𝓘(ℝ,ℝ) ∞ f) (p : H) (u v : TangentSpace I2 p) :
    (staticBoundaryMetric S).form p (staticBoundaryCov S
      (staticBoundaryGrad (staticBoundaryMetric S) (f ∘ staticBoundaryInclusion)) p u) v =
    S.g.form p.1 (S.cov (riemannianGrad S.g f) p.1 (staticBoundaryDifferential p u))
      (staticBoundaryDifferential p v) := by
  let B := riemannianGrad S.g S.V
  let G := riemannianGrad S.g f
  let k := fun q => S.g.form q (B q) (G q)/S.g.form q (B q) (B q)
  let A := staticBoundaryProjectedGrad S f
  let Y := staticBoundaryGrad (staticBoundaryMetric S) (f ∘ staticBoundaryInclusion)
  have hB := S.gradV_smooth p.1
  have hG := staticGrad_smoothAt S.g f (hf p.1)
  have hpair (X Z : AF) (hX : ContMDiffAt I3 I3.tangent ∞ (T% X) p.1)
      (hZ : ContMDiffAt I3 I3.tangent ∞ (T% Z) p.1) :
      ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (S.g.pairField X Z) p.1 :=
    (Bundle.contMDiffAt_section p.1).mp ((S.g.smooth_form p.1).clm_bundle_apply₂ hX hZ)
  have hne : S.g.form p.1 (B p.1) (B p.1) ≠ 0 :=
    (S.riemannian p.1 (B p.1) (S.gradV_nonvanishing_boundary p.1 p.2)).ne'
  have hk : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ k p.1 := by
    have h := (hpair B G hB hG).mul ((hpair B B hB hB).inv₀ hne)
    have heq : k = S.g.pairField B G * (fun q => (S.g.pairField B B q)⁻¹) := by
      funext q
      exact div_eq_mul_inv _ _
    rw [heq]
    exact h
  have hkB := hk.smul_section hB
  have hA : ContMDiffAt I3 I3.tangent ∞ (T% A) p.1 := hG.sub_section hkB
  have hY := staticBoundaryGrad_smoothAt (staticBoundaryMetric S) (f ∘ staticBoundaryInclusion)
    ((hf.comp staticBoundaryInclusion_smooth) p)
  have hrel : ∀ᶠ q in 𝓝 p, staticBoundaryDifferential q (Y q) = A q.1 :=
    Filter.Eventually.of_forall fun q => staticBoundaryGrad_projection S f q
      ((hf q.1).mdifferentiableAt (by simp))
  have hconn := staticBoundaryCov_related S p A Y (hA.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp)) hrel u
  change (staticBoundaryMetric S).form p (staticBoundaryCov S Y p u) v = _
  rw [staticBoundaryMetric_pair,hconn]
  have hadd := S.cov.isCovariantDerivativeOnUniv.add (hA.mdifferentiableAt (by simp))
    (hkB.mdifferentiableAt (by simp))
  have heq : A+k • B=G := by
    funext q
    change G q-k q • B q+k q • B q=G q
    abel
  rw [heq] at hadd
  have h := congrArg (fun L => S.g.form p.1 (L (staticBoundaryDifferential p u))
    (staticBoundaryDifferential p v)) hadd
  rw [add_apply,S.cov.isCovariantDerivativeOnUniv.leibniz (hB.mdifferentiableAt (by simp))
    (hk.mdifferentiableAt (by simp))] at h
  change S.g.form p.1 (S.cov G p.1 (staticBoundaryDifferential p u)) (staticBoundaryDifferential p v) =
    S.g.form p.1 (S.cov A p.1 (staticBoundaryDifferential p u) +
      (k p.1 • S.cov B p.1 (staticBoundaryDifferential p u) +
      mvfderiv I3 k p.1 (staticBoundaryDifferential p u) • B p.1)) (staticBoundaryDifferential p v) at h
  rw [show S.cov B p.1 (staticBoundaryDifferential p u)=0 from
    staticBoundary_grad_cov_zero S p.2 (staticBoundaryDifferential p u)] at h
  simp only [smul_zero,zero_add,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
    show S.g.form p.1 (B p.1) (staticBoundaryDifferential p v)=0 from
      staticBoundaryDifferential_normal_orthogonal S p v,mul_zero,add_zero] at h
  exact h.symm

/-- The actual positive reciprocal scale restricted to the native horizon. -/
def staticBoundaryReciprocal (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : H → ℝ :=
  staticReciprocalScale S hgap ∘ staticBoundaryInclusion

theorem staticBoundaryReciprocal_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I2 𝓘(ℝ,ℝ) ∞ (staticBoundaryReciprocal S hgap) :=
  (staticReciprocalScale_smooth S hgap).comp staticBoundaryInclusion_smooth

theorem staticBoundaryReciprocal_positive (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    0 < staticBoundaryReciprocal S hgap p := inv_pos.mpr (staticWeylScale_pos S hgap p.1)

theorem staticBoundaryGaussScale_reciprocal (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    staticBoundaryGaussScale S hgap p = S.Λ/3+((staticBoundaryReciprocal S hgap p)^3)⁻¹ := by
  change S.Λ/3+(staticWeylScale S hgap p.1)^3 =
    S.Λ/3+(((staticWeylScale S hgap p.1)⁻¹)^3)⁻¹
  rw [inv_pow,inv_inv]

section Repeated
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The actual two-dimensional umbilic-potential equation, at every
point of the genuine closed native horizon. -/
theorem staticBoundaryReciprocal_hessian_pureTrace (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    ∃ c : ℝ, ∀ u v : TangentSpace I2 p,
      (staticBoundaryMetric S).form p (staticBoundaryCov S (staticBoundaryGrad
        (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap)) p u) v =
      c*(staticBoundaryMetric S).form p u v := by
  obtain ⟨U,nu,hU,hp,hn,he⟩ := staticWeyl_exists_local_unit_eigenline S hgap p.1
  obtain ⟨c,hc⟩ := staticRepeated_transverse_hessian_pureTrace S hgap hU nu hn he hp
  refine ⟨c,fun u v => ?_⟩
  change (staticBoundaryMetric S).form p (staticBoundaryCov S (staticBoundaryGrad
    (staticBoundaryMetric S) (staticReciprocalScale S hgap ∘ staticBoundaryInclusion)) p u) v = _
  rw [staticBoundaryHessian_restrict S _ (staticReciprocalScale_smooth S hgap),
    staticBoundaryMetric_pair]
  exact hc _ _ (staticBoundaryDifferential_eigen_orthogonal S hgap p (nu p.1)
    (he p.1 hp).1 (he p.1 hp).2 u) (staticBoundaryDifferential_eigen_orthogonal S hgap p (nu p.1)
    (he p.1 hp).1 (he p.1 hp).2 v)

/-- Half the true intrinsic Laplacian, with no arbitrary selected
pointwise scalar. -/
def staticBoundaryReciprocalHalfLap (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I2 p) (staticBoundaryCov S (staticBoundaryGrad
    (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap)) p).toLinearMap/2

theorem staticBoundaryReciprocal_hessian_operator (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) (u : TangentSpace I2 p) :
    staticBoundaryCov S (staticBoundaryGrad (staticBoundaryMetric S)
      (staticBoundaryReciprocal S hgap)) p u =
      staticBoundaryReciprocalHalfLap S hgap p • u := by
  let g := staticBoundaryMetric S
  let D := staticBoundaryCov S
  let Y := staticBoundaryGrad g (staticBoundaryReciprocal S hgap)
  obtain ⟨c,hc⟩ := staticBoundaryReciprocal_hessian_pureTrace S hgap p
  have h (v : TangentSpace I2 p) : D Y p v = c • v := by
    apply g.eq_of_form_eq
    intro w
    have hh := hc v w
    change g.form p (D Y p v) w = c*g.form p v w at hh
    rw [map_smul,smul_apply,smul_eq_mul]
    exact hh
  have hD : (D Y p).toLinearMap = c • LinearMap.id := by
    ext v
    exact h v
  have htrace : staticBoundaryReciprocalHalfLap S hgap p = c := by
    change LinearMap.trace ℝ (TangentSpace I2 p) (D Y p).toLinearMap/2=c
    rw [hD,map_smul,LinearMap.trace_id]
    have hd : Module.finrank ℝ (TangentSpace I2 p) = 2 := by change Module.finrank ℝ Euc2=2; simp [StaticBoundaryEuc]
    rw [hd]
    simp only [smul_eq_mul,Nat.cast_ofNat]
    ring
  rw [htrace]
  exact h u

/-- The actual half-Laplacian of the reciprocal scale is smooth;
the pure trace coefficient is identified with its genuine trace. -/
theorem staticBoundaryReciprocalHalfLap_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I2 𝓘(ℝ,ℝ) ∞ (staticBoundaryReciprocalHalfLap S hgap) := by
  intro p
  let a : Euc2 := EuclideanSpace.single 0 1
  let X := staticBoundaryFrame p a
  let g := staticBoundaryMetric S
  let Y := staticBoundaryGrad g (staticBoundaryReciprocal S hgap)
  let C := along (staticBoundaryCov S) X Y
  let U := (staticBoundaryChart p).source
  have hU : IsOpen U := (staticBoundaryChart p).open_source
  have hp : p ∈ U := staticBoundaryChart_mem p
  have hX : ContMDiffOn I2 StaticBoundaryModel.tangent ∞ (T% X) U :=
    fun q hq => (staticBoundaryFrame_smooth p a hq).contMDiffWithinAt
  have hY : ContMDiffOn I2 StaticBoundaryModel.tangent ∞ (T% Y) U :=
    fun q _ => (staticBoundaryGrad_smoothAt g _ (staticBoundaryReciprocal_smooth S hgap q)).contMDiffWithinAt
  have hC := CurvatureHessian.along_contMDiffOn (staticBoundaryCov S) (staticBoundaryCov_smooth S)
    hU X Y hX hY
  have hpair (Z W : BF) (hZ : ContMDiffOn I2 StaticBoundaryModel.tangent ∞ (T% Z) U)
      (hW : ContMDiffOn I2 StaticBoundaryModel.tangent ∞ (T% W) U) :
      ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (g.pairField Z W) p :=
    (Bundle.contMDiffAt_section p).mp ((g.smooth_form p).clm_bundle_apply₂
      ((hZ p hp).contMDiffAt (hU.mem_nhds hp)) ((hW p hp).contMDiffAt (hU.mem_nhds hp)))
  have ha : a ≠ 0 := by
    intro h
    have hh := congrArg (fun z : Euc2 => z 0) h
    simp [a,EuclideanSpace.single] at hh
  have hXne (q : H) (hq : q ∈ U) : X q ≠ 0 := by
    intro h
    have hh := AtlasChart.push_field (staticBoundaryChart p)
      (IsManifold.chart_mem_maximalAtlas p) a hq
    change mfderiv I2 I2 (staticBoundaryChart p) q (X q)=a at hh
    rw [h,map_zero] at hh
    exact ha hh.symm
  have hN (q : H) (hq : q ∈ U) : g.pairField X X q ≠ 0 :=
    (staticBoundaryMetric_positive S q (X q) (hXne q hq)).ne'
  have hs := (hpair C X hC hX).mul ((hpair X X hX hX).inv₀ (hN p hp))
  have hev : staticBoundaryReciprocalHalfLap S hgap =ᶠ[𝓝 p]
      g.pairField C X * (fun q => (g.pairField X X q)⁻¹) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hv : C q = staticBoundaryReciprocalHalfLap S hgap q • X q :=
      staticBoundaryReciprocal_hessian_operator S hgap q (X q)
    change _ = g.form q (C q) (X q) * (g.form q (X q) (X q))⁻¹
    have hn : g.form q (X q) (X q) ≠ 0 := hN q hq
    rw [hv,map_smul,smul_apply,smul_eq_mul,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  exact hs.congr_of_eventuallyEq hev

end Repeated
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
