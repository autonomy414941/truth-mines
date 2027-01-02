/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryHessian
import TruthMines.Core.Geometry.Frobenius.IntegralManifold
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! # The actual concircular horizon first integrals

BY3 §3.1 Step 4: commute the true equation D grad u = ψ Id with
the actual intrinsic curvature K and differentiate the gradient norm.
The resulting first integrals hold on each genuine connected component
of the original horizon, before any polar representation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M
local notation "BF" => PseudoRiemannianMetric.TangentField I2 H

private theorem staticBoundaryReciprocal_curvature_rate
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    (p : H) (v w : TangentSpace I2 p) :
    let G := staticBoundaryGrad (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap)
    let ψ := staticBoundaryReciprocalHalfLap S hgap
    staticBoundaryCurvature S p v w (G p) =
      mvfderiv I2 ψ p v • w - mvfderiv I2 ψ p w • v := by
  have hp := staticBoundaryChart_mem p
  obtain ⟨a,rfl⟩ := staticBoundaryFrame_spans p hp v
  obtain ⟨b,rfl⟩ := staticBoundaryFrame_spans p hp w
  let X := staticBoundaryFrame p a
  let Y := staticBoundaryFrame p b
  let G := staticBoundaryGrad (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap)
  let ψ := staticBoundaryReciprocalHalfLap S hgap
  let D := staticBoundaryCov S
  let U := (staticBoundaryChart p).source
  have hU : IsOpen U := (staticBoundaryChart p).open_source
  have hX : ContMDiffOn I2 StaticBoundaryModel.tangent ∞ (T% X) U :=
    fun q hq => (staticBoundaryFrame_smooth p a hq).contMDiffWithinAt
  have hY : ContMDiffOn I2 StaticBoundaryModel.tangent ∞ (T% Y) U :=
    fun q hq => (staticBoundaryFrame_smooth p b hq).contMDiffWithinAt
  have hG : ContMDiffOn I2 StaticBoundaryModel.tangent ∞ (T% G) U :=
    fun q _ => (staticBoundaryGrad_smoothAt _ _ (staticBoundaryReciprocal_smooth S hgap q)).contMDiffWithinAt
  have hXm := ((hX p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hYm := ((hY p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hψ := (staticBoundaryReciprocalHalfLap_smooth S hgap p).mdifferentiableAt (by simp)
  have hbr : VectorField.mlieBracket I2 X Y p = 0 :=
    AtlasChart.field_bracket (staticBoundaryChart p) (IsManifold.chart_mem_maximalAtlas p) a b hp
  have htor := D.torsion_eq_zero_iff.mp (staticBoundaryCov_torsionFree S) hXm hYm
  rw [hbr] at htor
  have heX : along D X G = ψ • X :=
    funext fun q => staticBoundaryReciprocal_hessian_operator S hgap q (X q)
  have heY : along D Y G = ψ • Y :=
    funext fun q => staticBoundaryReciprocal_hessian_operator S hgap q (Y q)
  change curvatureTensor D (staticBoundaryCov_smooth S) (staticBoundaryCov_torsionFree S) p
    (X p) (Y p) (G p) = _
  rw [curvatureTensor_apply D (staticBoundaryCov_smooth S) (staticBoundaryCov_torsionFree S)
    hU hp X Y G hX hY hG]
  change D (along D Y G) p (X p) - D (along D X G) p (Y p) -
    D G p (VectorField.mlieBracket I2 X Y p) = _
  rw [heX,heY,hbr,map_zero,sub_zero,
    D.isCovariantDerivativeOnUniv.leibniz hYm hψ,
    D.isCovariantDerivativeOnUniv.leibniz hXm hψ]
  have htt := sub_eq_zero.mp htor
  change D Y p (X p)=D X p (Y p) at htt
  change (ψ p • D Y p (X p)+mvfderiv I2 ψ p (X p) • Y p) -
    (ψ p • D X p (Y p)+mvfderiv I2 ψ p (Y p) • X p) = _
  rw [htt]
  abel

/-- The genuine differential equation dψ = −K du obtained by
commuting the actual intrinsic pure-trace Hessian. -/
theorem staticBoundaryHalfLap_differential (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) (v : TangentSpace I2 p) :
    mvfderiv I2 (staticBoundaryReciprocalHalfLap S hgap) p v =
      -staticBoundaryGaussScale S hgap p * mvfderiv I2 (staticBoundaryReciprocal S hgap) p v := by
  let g := staticBoundaryMetric S
  let u := staticBoundaryReciprocal S hgap
  let G := staticBoundaryGrad g u
  let ψ := staticBoundaryReciprocalHalfLap S hgap
  let K := staticBoundaryGaussScale S hgap p
  let F : TangentSpace I2 p →L[ℝ] ℝ := mvfderiv I2 ψ p + K • mvfderiv I2 u p
  have h (v w : TangentSpace I2 p) : F v • w = F w • v := by
    have hr : staticBoundaryCurvature S p v w (G p) =
        (K*mvfderiv I2 u p w) • v - (K*mvfderiv I2 u p v) • w := by
      apply g.eq_of_form_eq
      intro t
      have hh := staticBoundaryCurvature_pair S hgap p v w (G p) t
      change g.form p (staticBoundaryCurvature S p v w (G p)) t =
        K*(g.form p w (G p)*g.form p v t - g.form p v (G p)*g.form p w t) at hh
      simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
      rw [g.symmetric p w (G p),g.symmetric p v (G p),
        show g.form p (G p) w=mvfderiv I2 u p w from staticBoundaryGrad_pair g u p w,
        show g.form p (G p) v=mvfderiv I2 u p v from staticBoundaryGrad_pair g u p v] at hh
      rw [hh]
      ring
    have hh := staticBoundaryReciprocal_curvature_rate S hgap p v w
    change staticBoundaryCurvature S p v w (G p) =
      mvfderiv I2 ψ p v • w - mvfderiv I2 ψ p w • v at hh
    rw [hr] at hh
    change (mvfderiv I2 ψ p v + K*mvfderiv I2 u p v) • w =
      (mvfderiv I2 ψ p w + K*mvfderiv I2 u p w) • v
    rw [add_smul,add_smul]
    calc
      _ = (mvfderiv I2 ψ p v • w - mvfderiv I2 ψ p w • v) +
          (K*mvfderiv I2 u p v) • w + mvfderiv I2 ψ p w • v := by abel
      _ = _ := by rw [← hh]; abel
  let b : Module.Basis (Fin 2) ℝ (TangentSpace I2 p) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (staticBoundarySurfaceCoordinates p).symm.toLinearEquiv
  have hb0 : F (b 0)=0 := by
    have hh := congrArg (fun x => b.repr x 1) (h (b 0) (b 1))
    simp at hh
    exact hh
  have hb1 : F (b 1)=0 := by
    have hh := congrArg (fun x => b.repr x 0) (h (b 0) (b 1))
    simp at hh
    exact hh.symm
  have hf : F v=0 := by
    rw [← b.sum_repr v,map_sum]
    simp only [map_smul,smul_eq_mul,Fin.sum_univ_two,hb0,hb1,mul_zero,add_zero]
  change mvfderiv I2 ψ p v+K*mvfderiv I2 u p v=0 at hf
  change mvfderiv I2 ψ p v = -K*mvfderiv I2 u p v
  linarith

/-- Actual squared gradient norm. -/
def staticBoundaryReciprocalEnergy (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : H → ℝ :=
  let g := staticBoundaryMetric S
  let G := staticBoundaryGrad g (staticBoundaryReciprocal S hgap)
  g.pairField G G

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticBoundaryReciprocalEnergy_nonneg (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    0 ≤ staticBoundaryReciprocalEnergy S hgap p := by
  let G := staticBoundaryGrad (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap) p
  change 0 ≤ (staticBoundaryMetric S).form p G G
  by_cases h : G=0
  · simp [h]
  · exact (staticBoundaryMetric_positive S p G h).le

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticBoundaryReciprocalEnergy_eq_zero (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    staticBoundaryReciprocalEnergy S hgap p=0 ↔
      staticBoundaryGrad (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap) p=0 := by
  let G := staticBoundaryGrad (staticBoundaryMetric S) (staticBoundaryReciprocal S hgap) p
  change (staticBoundaryMetric S).form p G G=0 ↔ G=0
  constructor
  · intro h
    by_contra hn
    exact (staticBoundaryMetric_positive S p G hn).ne' h
  · intro h
    simp [h]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticBoundaryReciprocalEnergy_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I2 𝓘(ℝ,ℝ) ∞ (staticBoundaryReciprocalEnergy S hgap) := by
  intro p
  let g := staticBoundaryMetric S
  let G := staticBoundaryGrad g (staticBoundaryReciprocal S hgap)
  have hG := staticBoundaryGrad_smoothAt g _ (staticBoundaryReciprocal_smooth S hgap p)
  exact (Bundle.contMDiffAt_section p).mp ((g.smooth_form p).clm_bundle_apply₂ hG hG)

theorem staticBoundaryReciprocalEnergy_differential (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) (v : TangentSpace I2 p) :
    mvfderiv I2 (staticBoundaryReciprocalEnergy S hgap) p v =
      2*staticBoundaryReciprocalHalfLap S hgap p * mvfderiv I2 (staticBoundaryReciprocal S hgap) p v := by
  let g := staticBoundaryMetric S
  let u := staticBoundaryReciprocal S hgap
  let G := staticBoundaryGrad g u
  let ψ := staticBoundaryReciprocalHalfLap S hgap
  have hG := (staticBoundaryGrad_smoothAt g u (staticBoundaryReciprocal_smooth S hgap p)).mdifferentiableAt (by simp)
  have h := staticBoundaryCov_compatible S p G G hG hG v
  change mvfderiv I2 (staticBoundaryReciprocalEnergy S hgap) p v =
    g.form p (staticBoundaryCov S G p v) (G p)+g.form p (staticBoundaryCov S G p v) (G p) at h
  rw [h,show staticBoundaryCov S G p v=ψ p • v from staticBoundaryReciprocal_hessian_operator S hgap p v]
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [g.symmetric p v (G p),show g.form p (G p) v=mvfderiv I2 u p v from staticBoundaryGrad_pair g u p v]
  ring

private theorem horizonCorrection_derivative (Λ x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => Λ/3*t-1/(2*t^2)) (Λ/3+(x^3)⁻¹) x := by
  have hd := ((hasDerivAt_id x).const_mul (Λ/3)).sub
    ((hasDerivAt_const x (1:ℝ)).div (((hasDerivAt_id x).pow 2).const_mul 2)
      (by change 2*x^2≠0; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))
  convert hd using 1
  · rfl
  · simp only [Pi.pow_apply,id]
    field_simp [hx]
    ring

/-- First integral of the half-Laplacian. Its scalar value is determined
by the real fields on the chosen connected component. -/
def staticBoundaryReciprocalFirst (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) : ℝ :=
  let u := staticBoundaryReciprocal S hgap p
  staticBoundaryReciprocalHalfLap S hgap p + S.Λ/3*u - 1/(2*u^2)

theorem staticBoundaryReciprocalFirst_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I2 𝓘(ℝ,ℝ) ∞ (staticBoundaryReciprocalFirst S hgap) := by
  intro p
  let u := staticBoundaryReciprocal S hgap
  let ψ := staticBoundaryReciprocalHalfLap S hgap
  have hu := staticBoundaryReciprocal_smooth S hgap p
  have hψ := staticBoundaryReciprocalHalfLap_smooth S hgap p
  have hne : 2*(u p)^2≠0 := mul_ne_zero (by norm_num)
    (pow_ne_zero _ (staticBoundaryReciprocal_positive S hgap p).ne')
  have htwo : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (fun _ : H => (2:ℝ)) p := contMDiffAt_const
  have hΛ : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (fun _ : H => S.Λ/3) p := contMDiffAt_const
  have hd := ((htwo.mul (hu.pow 2)).inv₀ hne)
  have h := (hψ.add (hΛ.mul hu)).sub hd
  apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  change ψ q + S.Λ/3*u q - 1/(2*(u q)^2) = ψ q+S.Λ/3*u q-(2*(u q)^2)⁻¹
  rw [one_div]

theorem staticBoundaryReciprocalFirst_differential (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    mfderiv I2 𝓘(ℝ,ℝ) (staticBoundaryReciprocalFirst S hgap) p = 0 := by
  let u := staticBoundaryReciprocal S hgap
  let ψ := staticBoundaryReciprocalHalfLap S hgap
  let k := fun t : ℝ => S.Λ/3*t-1/(2*t^2)
  have hu := (staticBoundaryReciprocal_smooth S hgap p).mdifferentiableAt (by simp)
  have hψ := (staticBoundaryReciprocalHalfLap_smooth S hgap p).mdifferentiableAt (by simp)
  have hd := horizonCorrection_derivative S.Λ (u p) (staticBoundaryReciprocal_positive S hgap p).ne'
  have hk : DifferentiableAt ℝ k (u p) := hd.differentiableAt
  have heq : staticBoundaryReciprocalFirst S hgap = ψ+k∘u := by
    funext q
    change ψ q+S.Λ/3*u q-1/(2*(u q)^2)=ψ q+(S.Λ/3*u q-1/(2*(u q)^2))
    ring
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv I2 (staticBoundaryReciprocalFirst S hgap) p v = 0
  rw [heq,mvfderiv_add hψ (hk.mdifferentiableAt.comp p hu),add_apply]
  change mvfderiv I2 ψ p v + mvfderiv I2 (k ∘ u) p v=0
  rw [mvfderiv_comp_apply p hk.mdifferentiableAt hu,mvfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
  have hc := staticBoundaryHalfLap_differential S hgap p v
  change mvfderiv I2 ψ p v = -staticBoundaryGaussScale S hgap p*mvfderiv I2 u p v at hc
  rw [hc,staticBoundaryGaussScale_reciprocal]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  change -(S.Λ/3+(u p ^ 3)⁻¹)*mvfderiv I2 u p v +
    mvfderiv I2 u p v*(S.Λ/3+(u p ^ 3)⁻¹)=0
  ring

/-- The second first integral, with the actual globally defined first
integral in its coefficients. -/
def staticBoundaryReciprocalSecond (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) : ℝ :=
  let u := staticBoundaryReciprocal S hgap p
  staticBoundaryReciprocalEnergy S hgap p - 2*staticBoundaryReciprocalFirst S hgap p*u +
    S.Λ/3*u^2 + u⁻¹

theorem staticBoundaryReciprocalSecond_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I2 𝓘(ℝ,ℝ) ∞ (staticBoundaryReciprocalSecond S hgap) := by
  intro p
  have hu := staticBoundaryReciprocal_smooth S hgap p
  have hA := staticBoundaryReciprocalFirst_smooth S hgap p
  have hE := staticBoundaryReciprocalEnergy_smooth S hgap p
  have htwo : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (fun _ : H => (2:ℝ)) p := contMDiffAt_const
  have hΛ : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (fun _ : H => S.Λ/3) p := contMDiffAt_const
  exact ((hE.sub ((htwo.mul hA).mul hu)).add (hΛ.mul (hu.pow 2))).add
    (hu.inv₀ (staticBoundaryReciprocal_positive S hgap p).ne')

private theorem horizonEnergyCorrection_derivative (Λ x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => Λ/3*t^2+t⁻¹) (2*Λ/3*x-1/x^2) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (Λ/3)).add ((hasDerivAt_id x).inv hx)
  convert h using 1
  · rfl
  · simp only [id]
    ring

theorem staticBoundaryReciprocalSecond_differential (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    mfderiv I2 𝓘(ℝ,ℝ) (staticBoundaryReciprocalSecond S hgap) p = 0 := by
  let u := staticBoundaryReciprocal S hgap
  let A := staticBoundaryReciprocalFirst S hgap
  let E := staticBoundaryReciprocalEnergy S hgap
  let k := fun t : ℝ => S.Λ/3*t^2+t⁻¹
  let c := fun _ : H => (2:ℝ)
  have hu := (staticBoundaryReciprocal_smooth S hgap p).mdifferentiableAt (by simp)
  have hA := (staticBoundaryReciprocalFirst_smooth S hgap p).mdifferentiableAt (by simp)
  have hE := (staticBoundaryReciprocalEnergy_smooth S hgap p).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I2 𝓘(ℝ,ℝ) c p := mdifferentiableAt_const
  have hd := horizonEnergyCorrection_derivative S.Λ (u p) (staticBoundaryReciprocal_positive S hgap p).ne'
  have hk : DifferentiableAt ℝ k (u p) := hd.differentiableAt
  have heq : staticBoundaryReciprocalSecond S hgap = E-c*A*u+k∘u := by
    funext q
    change E q-2*A q*u q+S.Λ/3*u q^2+(u q)⁻¹ = E q-2*A q*u q+(S.Λ/3*u q^2+(u q)⁻¹)
    ring
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv I2 (staticBoundaryReciprocalSecond S hgap) p v = 0
  rw [heq,mvfderiv_add (hE.sub ((hc.mul hA).mul hu)) (hk.mdifferentiableAt.comp p hu),
    mvfderiv_sub hE ((hc.mul hA).mul hu),mvfderiv_mul (hc.mul hA) hu,mvfderiv_mul hc hA,
    mvfderiv_const]
  have hAz : mvfderiv I2 A p=0 := by
    unfold mvfderiv
    rw [staticBoundaryReciprocalFirst_differential]
    simp
  rw [hAz]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,zero_apply,mul_zero,add_zero]
  change mvfderiv I2 E p v - c p*A p*mvfderiv I2 u p v +
    mvfderiv I2 (k ∘ u) p v=0
  rw [mvfderiv_comp_apply p hk.mdifferentiableAt hu,mvfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
  have hEr := staticBoundaryReciprocalEnergy_differential S hgap p v
  change mvfderiv I2 E p v = 2*staticBoundaryReciprocalHalfLap S hgap p*mvfderiv I2 u p v at hEr
  rw [hEr]
  unfold A staticBoundaryReciprocalFirst
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  change 2*staticBoundaryReciprocalHalfLap S hgap p*mvfderiv I2 u p v -
    2*(staticBoundaryReciprocalHalfLap S hgap p+S.Λ/3*u p-1/(2*(u p)^2))*mvfderiv I2 u p v +
    mvfderiv I2 u p v*(2*S.Λ/3*u p-1/(u p)^2)=0
  have hun : u p ≠ 0 := (staticBoundaryReciprocal_positive S hgap p).ne'
  field_simp [hun]
  ring

/-- The true two integrals are constant on any actual connected open
part of the boundary. -/
theorem staticBoundaryReciprocal_integrals_on (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set H} (hU : IsOpen U)
    (hc : IsPreconnected U) {p₀ : H} (hp₀ : p₀ ∈ U) :
    ∀ p ∈ U, staticBoundaryReciprocalFirst S hgap p = staticBoundaryReciprocalFirst S hgap p₀ ∧
      staticBoundaryReciprocalSecond S hgap p = staticBoundaryReciprocalSecond S hgap p₀ := by
  intro p hp
  exact ⟨TruthMines.Core.Geometry.Frobenius.const_of_mfderiv_eq_zero hU hc
    (fun q _ => (staticBoundaryReciprocalFirst_smooth S hgap q).mdifferentiableAt (by simp))
    (fun q _ => staticBoundaryReciprocalFirst_differential S hgap q) p hp p₀ hp₀,
    TruthMines.Core.Geometry.Frobenius.const_of_mfderiv_eq_zero hU hc
    (fun q _ => (staticBoundaryReciprocalSecond_smooth S hgap q).mdifferentiableAt (by simp))
    (fun q _ => staticBoundaryReciprocalSecond_differential S hgap q) p hp p₀ hp₀⟩

/-- The actual native connected component (open in the genuine boundary
atlas) has the two first integrals, with constants evaluated at p₀. -/
theorem staticBoundaryReciprocal_component_integrals (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p₀ : H) :
    ∀ p ∈ connectedComponent p₀,
      staticBoundaryReciprocalFirst S hgap p = staticBoundaryReciprocalFirst S hgap p₀ ∧
      staticBoundaryReciprocalSecond S hgap p = staticBoundaryReciprocalSecond S hgap p₀ := by
  let : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace Euc2 H
  exact staticBoundaryReciprocal_integrals_on S hgap isOpen_connectedComponent
    isConnected_connectedComponent.isPreconnected mem_connectedComponent

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
