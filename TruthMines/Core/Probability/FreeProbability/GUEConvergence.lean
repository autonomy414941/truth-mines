/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUETwoTrace
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarConjugationConvergence
public import TruthMines.Core.Probability.FreeProbability.SemicircularFamily

/-! # Almost sure asymptotic freeness of independent Gaussian unitary ensembles

The actual pushed Gaussian matrix laws, with arbitrary dependence across dimensions, satisfy simultaneous almost sure convergence of all finite colored words to the free semicircular joint moments. The proof transfers the exact inverse-square variance and uses the canonical summable mean-square convergence theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory MvPolynomial
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick
open Equiv Matrix Filter Topology MeasureTheory
open scoped Topology ENNReal GaussianWick
open TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev GUEFamily (ι : Type*) (N : ℕ) := ι→Matrix (Fin N) (Fin N) ℂ

theorem gueMatrix_continuous (N : ℕ) :
    Continuous (fun z : GUECoordinates ι N→ℂ => gueMatrix N z) := by
  unfold gueMatrix
  fun_prop

def gueLaw (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Measure (GUEFamily ι N) :=
  Measure.map (fun z=>gueMatrix N z) (iidComplexGaussian (GUECoordinates ι N))

theorem gueMatrix_measurePreserving (N : ℕ) :
    MeasurePreserving (fun z : GUECoordinates ι N→ℂ=>gueMatrix N z)
      (iidComplexGaussian (GUECoordinates ι N)) (gueLaw ι N) :=
  ⟨(gueMatrix_continuous N).measurable,rfl⟩

instance (N : ℕ) : IsProbabilityMeasure (gueLaw ι N) :=
  (Measure.isProbabilityMeasure_map_iff (gueMatrix_continuous (ι:=ι) N).measurable.aemeasurable).2 inferInstance

def matrixWordTrace {n : ℕ} (N : ℕ) (c : Fin n→ι) (A : GUEFamily ι N) : ℂ :=
  (N:ℂ)⁻¹*(List.ofFn (fun i=>A (c i))).prod.trace

theorem matrixWordTrace_continuous {n : ℕ} (N : ℕ) (c : Fin n→ι) :
    Continuous (matrixWordTrace N c) := by
  cases n with
  | zero =>
    have h : matrixWordTrace N c=fun _ => (N:ℂ)⁻¹*(N:ℂ) := by
      funext A; simp [matrixWordTrace,Matrix.trace_one]
    rw [h]
    exact continuous_const
  | succ n =>
    have h : matrixWordTrace N c=fun A=>(N:ℂ)⁻¹*permTrace (fun i=>A (c i)) (finRotate (n+1)) := by
      funext A; rw [matrixWordTrace,permTrace_finRotate]
    rw [h]
    unfold permTrace
    fun_prop

theorem matrixWordTrace_gueMatrix {n : ℕ} (N : ℕ) (c : Fin n→ι) (z : GUECoordinates ι N→ℂ) :
    matrixWordTrace N c (gueMatrix N z)=gueWordTrace N c z := rfl

theorem gueLaw_expected_limit {n : ℕ} (c : Fin n→ι) :
    Tendsto (fun N : ℕ=>∫ A,matrixWordTrace (N+1) c A ∂gueLaw ι (N+1))
      atTop (𝓝 (semicircularMoment deltaCovariance univ c)) := by
  have he (N : ℕ) : (∫ A,matrixWordTrace (N+1) c A ∂gueLaw ι (N+1))=
      ∫ z,gueWordTrace (N+1) c z ∂iidComplexGaussian (GUECoordinates ι (N+1)) := by
    unfold gueLaw
    rw [integral_map (gueMatrix_continuous (ι:=ι) (N+1)).measurable.aemeasurable
      (matrixWordTrace_continuous (N+1) c).aestronglyMeasurable]
    rfl
  simp_rw [he]
  exact gueWordTrace_expected_limit c

theorem gueLaw_variance {n : ℕ} (N : ℕ) [NeZero N] (c : Fin n→ι) :
    let μ := gueLaw ι N
    let f := matrixWordTrace N c
    let m := ∫ A,f A ∂μ
    Integrable (fun A=>‖f A-m‖^2) μ ∧
    (∫ A,‖f A-m‖^2 ∂μ) ≤ (Fintype.card (FullPairing (Fin n⊕Fin n)):ℝ)/(N:ℝ)^2 := by
  dsimp
  let μ := gueLaw ι N
  let f := matrixWordTrace N c
  let m := ∫ A,f A ∂μ
  let μ₀ := iidComplexGaussian (GUECoordinates ι N)
  let f₀ := gueWordTrace N c
  let m₀ := ∫ z,f₀ z ∂μ₀
  have hm : m=m₀ := by
    unfold m μ m₀ gueLaw f f₀
    rw [integral_map (gueMatrix_continuous (ι:=ι) N).measurable.aemeasurable
      (matrixWordTrace_continuous N c).aestronglyMeasurable]
    rfl
  have hme : Continuous (fun A=>‖f A-m‖^2) := ((matrixWordTrace_continuous N c).sub continuous_const).norm.pow 2
  have htrans : Integrable (fun A=>‖f A-m‖^2) μ ↔ Integrable (fun z=>‖f₀ z-m₀‖^2) μ₀ := by
    rw [← (gueMatrix_measurePreserving (ι:=ι) N).integrable_comp hme.measurable.aestronglyMeasurable,hm]
    rfl
  have hie : (∫ A,‖f A-m‖^2 ∂μ) = ∫ z,‖f₀ z-m₀‖^2 ∂μ₀ := by
    unfold μ gueLaw
    rw [integral_map (gueMatrix_continuous (ι:=ι) N).measurable.aemeasurable hme.aestronglyMeasurable,hm]
    rfl
  rw [htrans,hie]
  cases n with
  | zero =>
    have hf : f₀=fun _=>1 := by
      funext z
      have hz : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
      simp [f₀,gueWordTrace,Matrix.trace_one,hz]
    have hm₀ : m₀=1 := by simp [m₀,hf]
    simp [hf,hm₀]
    positivity
  | succ n =>
    have hf : f₀=normalizedPermTrace N (finRotate (n+1)) c := by
      funext z
      exact gueWordTrace_nonempty (Nat.zero_lt_succ n) N c z
    have hγ : ∀ i j : Fin (n+1),(finRotate (n+1)).SameCycle i j := by
      cases n with
      | zero =>
        intro i j
        have h : i=j := Fin.ext (by have hi:=i.isLt; have hj:=j.isLt; omega)
        rw [h]
      | succ n =>
        intro i j
        exact isCycle_finRotate.sameCycle (by simp) (by simp)
    simpa [f₀,hf,m₀,μ₀] using ⟨(centered_trace_square N (finRotate (n+1)) c).1,
      normalized_trace_variance_bound N (finRotate (n+1)) hγ c⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def GUEMarginals (μ : Measure Ω) (A : ∀ N : ℕ, Ω→GUEFamily ι (N+1)) : Prop :=
  ∀ N,MeasurePreserving (A N) μ (gueLaw ι (N+1))

theorem gue_asymptotic_freeness_almostSure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ∀ N : ℕ, Ω→GUEFamily ι (N+1)) (hA : GUEMarginals μ A) :
    ∀ᵐ ω ∂μ,∀ n : ℕ,∀ c : Fin n→ι,
      Tendsto (fun N : ℕ=>matrixWordTrace (N+1) c (A N ω)) atTop
        (𝓝 (semicircularMoment deltaCovariance univ c)) := by
  classical
  apply ae_all_iff.2
  intro n
  apply ae_all_iff.2
  intro c
  let m (N : ℕ) := ∫ z,matrixWordTrace (N+1) c z ∂gueLaw ι (N+1)
  let f (N : ℕ) (ω : Ω) := matrixWordTrace (N+1) c (A N ω)-m N
  let D : ℝ := Fintype.card (FullPairing (Fin n⊕Fin n))
  have hI (N : ℕ) : Integrable (fun ω=>‖f N ω‖^2) μ :=
    (hA N).integrable_comp_of_integrable (gueLaw_variance (N+1) c).1
  have hB : ∀ᶠ N : ℕ in atTop, (∫ ω,‖f N ω‖^2 ∂μ)≤D/((N:ℝ)+1)^2 := by
    apply Eventually.of_forall
    intro N
    have hme : Measurable (fun z : GUEFamily ι (N+1)=>‖matrixWordTrace (N+1) c z-m N‖^2) :=
      (((matrixWordTrace_continuous (N+1) c).sub continuous_const).norm.pow 2).measurable
    change (∫ ω,‖matrixWordTrace (N+1) c (A N ω)-m N‖^2 ∂μ)≤_
    have he : (∫ z,‖matrixWordTrace (N+1) c z-m N‖^2 ∂gueLaw ι (N+1))=
        ∫ ω,‖matrixWordTrace (N+1) c (A N ω)-m N‖^2 ∂μ := by
      rw [← (hA N).map_eq,integral_map (hA N).measurable.aemeasurable hme.aestronglyMeasurable]
    rw [← he]
    simpa [D,m,Nat.cast_add,Nat.cast_one] using (gueLaw_variance (N+1) c).2
  filter_upwards [TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.ae_tendsto_zero_of_sq_bound μ f hI D (by positivity) hB] with ω hw
  have hm := gueLaw_expected_limit c
  have hsum := hw.add hm
  simpa [f,m] using hsum

/-- The same joint limits, stated directly against any actual standard
semicircular family in the adopted free-probability interface. -/
theorem gue_joint_limit_in_semicircular_family {B : Type*}
    [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (ψ : B →ₗ[ℂ] ℂ) (Y : ι→B) (hY : IsSemicircularFamily ψ Y deltaCovariance)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ∀ N : ℕ, Ω→GUEFamily ι (N+1)) (hA : GUEMarginals μ A) :
    (∀ (n : ℕ) (c : Fin n→ι),
      Tendsto (fun N : ℕ=>∫ z,matrixWordTrace (N+1) c z ∂gueLaw ι (N+1))
        atTop (𝓝 (ψ (wordProd univ (Y∘c))))) ∧
    (∀ᵐ ω ∂μ,∀ (n : ℕ) (c : Fin n→ι),
      Tendsto (fun N : ℕ=>matrixWordTrace (N+1) c (A N ω)) atTop
        (𝓝 (ψ (wordProd univ (Y∘c))))) := by
  constructor
  · intro n c
    rw [hY.2 n c]
    exact gueLaw_expected_limit c
  · filter_upwards [gue_asymptotic_freeness_almostSure μ A hA] with ω hω
    intro n c
    rw [hY.2 n c]
    exact hω n c

end TruthMines.Core.Probability.GaussianWick
