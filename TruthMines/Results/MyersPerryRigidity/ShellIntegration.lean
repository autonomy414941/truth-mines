module
public import TruthMines.Results.MyersPerryRigidity.TransportMultiplier
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingChart4Geometry5
import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.LocalDivergence
import TruthMines.Core.Analysis.CompactTests

/-! Integrate a density-weighted divergence over the whole stationary
section. Work with the zero extension of the spatial current. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier
open TruthMines.Core.Geometry.Lorentzian UnadaptedReslicing Filter Topology MeasureTheory

/-- Spatial components at time zero, extended by zero from the given shell. -/
def extension (U : Set Vec5) (J : Current) : Vec4 → Vec4 :=
  (embed04CLM ⁻¹' U).indicator fun X =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i => J (embed04CLM X) i.succ)

def spatialDiv (G : Vec4 → Vec4) (X : Vec4) :=
  ∑ i : Fin 4, fderiv ℝ (fun z => G z i) X (basisVec4 i)

theorem time_deriv {f : Scalar} {x : Vec5} (hf : DifferentiableAt ℝ f x)
    (ht : ∀ t : ℝ, f (x + t • basisVec5 0) = f x) :
    pderiv5 0 f x = 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • basisVec5 0) (basisVec5 0) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec5 0)).const_add x)
  have hd := hf.hasFDerivAt
  have hh : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • basisVec5 0) := by simpa using hd
  have he := hh.comp_hasDerivAt (0 : ℝ) hl
  have hw : f ∘ (fun t : ℝ => x + t • basisVec5 0) = fun _ => f x := funext ht
  rw [hw] at he
  exact he.unique (hasDerivAt_const _ _)

theorem spatialDiv_eq {U : Set Vec5} (ho : IsOpen U) {J : Current}
    (hJ : ∀ i, ContDiffOn ℝ ∞ (fun z => J z i) U)
    (ht : ∀ x ∈ U, ∀ t : ℝ, J (x + t • basisVec5 0) 0 = J x 0)
    {X : Vec4} (hx : embed04CLM X ∈ U) :
    spatialDiv (extension U J) X = div J (embed04CLM X) := by
  have hd (i : I) := ((hJ i).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  unfold div
  rw [Fin.sum_univ_succ, time_deriv (hd 0) (ht _ hx), zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun z => extension U J z i) =ᶠ[𝓝 X] (fun z => J z i.succ) ∘ embed04CLM := by
    filter_upwards [(ho.preimage embed04CLM.continuous).mem_nhds hx] with z hz
    rw [extension, indicator_of_mem hz]
    rfl
  rw [he.fderiv_eq, fderiv_comp _ (hd i.succ) embed04CLM.differentiableAt,
    embed04CLM.fderiv, ContinuousLinearMap.comp_apply, embed04_basis]
  rfl

theorem integrable_spatialDiv {G : Vec4 → Vec4} (hc : ContDiff ℝ 1 G) (hk : HasCompactSupport G) :
    Integrable (spatialDiv G) := by
  have hφ (i : Fin 4) : TruthMines.Core.Analysis.IsC1TestOn univ (fun z => G z i) :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hc,
      hk.comp_left (g := fun v : Vec4 => v i) rfl, Set.subset_univ _⟩
  exact integrable_finsetSum _ fun i _ => (hφ i).integrable_fderiv (basisVec4 i)

/-- On a regular open section a C¹ zero extension has zero derivative
everywhere outside, including its inner face. -/
theorem zero_outside {U : Set Vec5} {J : Current}
    (hc : ContDiff ℝ 1 (extension U J))
    (hr : (embed04CLM ⁻¹' U)ᶜ ⊆ closure (interior (embed04CLM ⁻¹' U)ᶜ)) :
    ∀ X ∉ embed04CLM ⁻¹' U, fderiv ℝ (extension U J) X = 0 := by
  let V := embed04CLM ⁻¹' U
  have he : interior Vᶜ ⊆ {X | fderiv ℝ (extension U J) X = 0} := by
    intro X hX
    have hs : extension U J =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [isOpen_interior.mem_nhds hX] with z hz
      exact indicator_of_notMem (show z ∉ V from interior_subset hz) _
    change fderiv ℝ (extension U J) X = 0
    rw [hs.fderiv_eq]
    simp
  exact fun X hx => (closure_minimal he (isClosed_eq
    (hc.continuous_fderiv (by simp)) continuous_const)) (hr hx)

theorem integrate {U : Set Vec5} (ho : IsOpen U) {J : Current}
    (hJ : ∀ i, ContDiffOn ℝ ∞ (fun z => J z i) U)
    (ht : ∀ x ∈ U, ∀ t : ℝ, J (x + t • basisVec5 0) 0 = J x 0)
    (hc : ContDiff ℝ 1 (extension U J)) (hk : HasCompactSupport (extension U J))
    (hz : ∀ X ∉ embed04CLM ⁻¹' U, fderiv ℝ (extension U J) X = 0)
    (F : Scalar) (he : ∀ x ∈ U, F x = div J x) :
    IntegrableOn (F ∘ embed04CLM) (embed04CLM ⁻¹' U) ∧
    (∫ X in embed04CLM ⁻¹' U, F (embed04CLM X)) = 0 := by
  have hv := (ho.preimage embed04CLM.continuous).measurableSet
  have eq : (embed04CLM ⁻¹' U).indicator (F ∘ embed04CLM) = spatialDiv (extension U J) := by
    funext X
    by_cases hx : X ∈ embed04CLM ⁻¹' U
    · rw [indicator_of_mem hx, Function.comp_apply, he _ hx, spatialDiv_eq ho hJ ht hx]
    rw [indicator_of_notMem hx, spatialDiv]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hd := (hc.differentiable one_ne_zero X).hasFDerivAt
    have hh := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp X hd
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ extension U J) X _ = 0
    rw [hh.fderiv, ContinuousLinearMap.comp_apply, hz X hx]
    simp
  constructor
  · rw [← integrable_indicator_iff hv, eq]
    exact integrable_spatialDiv hc hk
  · change (∫ X in embed04CLM ⁻¹' U, (F ∘ embed04CLM) X) = 0
    rw [← integral_indicator hv, eq]
    exact ManifoldDivergence.integral_divergence_eq_zero_of_hasCompactSupport _ hc hk

variable {m : Sym2Field5} {U : Set Vec5} {R σ μ ψ M w u : Scalar}

def balance (m : Sym2Field5) (U : Set Vec5) (F : Scalar) : Prop :=
  IntegrableOn (fun X => nativeMetricDensity5 m (embed04CLM X) * F (embed04CLM X))
    (embed04CLM ⁻¹' U) ∧
  (∫ X in embed04CLM ⁻¹' U, nativeMetricDensity5 m (embed04CLM X) * F (embed04CLM X)) = 0

/-- Exact integral of the difference, with integrability. Compact support
is imposed on the extended current, so the positive-side support may
accumulate at the horizon. -/
theorem integrated_wave (h : Patch m U)
    (hr : ContDiffOn ℝ ∞ R U) (hs : ContDiffOn ℝ ∞ σ U) (hp : ContDiffOn ℝ ∞ ψ U)
    (hm : ContDiffOn ℝ ∞ M U) (hw : ContDiffOn ℝ ∞ w U) (hu : ContDiffOn ℝ ∞ u U)
    (he : weightLaw U w σ R)
    (hμ : ∀ x ∈ U, μ x = ψ x + divY m R σ x)
    (hM : ∀ x ∈ U, M x = (σ x)^2 * pair m R R x + μ x)
    (hreg : (embed04CLM ⁻¹' U)ᶜ ⊆ closure (interior (embed04CLM ⁻¹' U)ᶜ)) :
    let J := current m R σ ψ M (fun y => w y * u y)
    (∀ x ∈ U, ∀ t : ℝ, J (x + t • basisVec5 0) 0 = J x 0) →
    ContDiff ℝ 1 (extension U J) → HasCompactSupport (extension U J) →
    balance m U (defect m R σ μ ψ M w u) := by
  intro J ht hc hk
  exact integrate h.ho (cd_current h hr hs hp hm (hw.mul hu)) ht hc hk
    (zero_outside hc hreg) (fun y => nativeMetricDensity5 m y * defect m R σ μ ψ M w u y)
    (fun x hx => wave_identity h hx hr hs hp hm hw hu he μ (hμ x hx) (hM x hx))

theorem integrated_transport (h : Patch m U) {L : VecField5} (hl : ContDiffOn ℝ ∞ L U)
    (hr : ContDiffOn ℝ ∞ R U) (hs : ContDiffOn ℝ ∞ σ U) (hw : ContDiffOn ℝ ∞ w U)
    (hu : ContDiffOn ℝ ∞ u U) (he : weightLaw U w σ R)
    (hreg : (embed04CLM ⁻¹' U)ᶜ ⊆ closure (interior (embed04CLM ⁻¹' U)ᶜ)) :
    let J := transportCurrent m L R σ (fun y => w y * u y)
    (∀ x ∈ U, ∀ t : ℝ, J (x + t • basisVec5 0) 0 = J x 0) →
    ContDiff ℝ 1 (extension U J) → HasCompactSupport (extension U J) →
    balance m U (transportDefect m L R σ w u) := by
  intro J ht hc hk
  have hJ (i : I) : ContDiffOn ℝ ∞ (fun x => J x i) U :=
    ((hw.mul hu).mul (hw.mul hu)).mul (cd_driftFlux h hl hr hs i)
  exact integrate h.ho hJ ht hc hk (zero_outside hc hreg)
    (fun y => nativeMetricDensity5 m y * transportDefect m L R σ w u y)
    (fun _ hx => transport_identity h hx hl hr hs hw hu he)

end Multiplier

end TruthMines.Results.MyersPerryRigidity
