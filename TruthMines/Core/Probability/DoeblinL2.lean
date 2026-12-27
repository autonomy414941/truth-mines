module

public import TruthMines.Core.Probability.Doeblin

/-!
# Stationary minorization: a spectral-gap estimate and correlations

A whole-space minorization by the invariant probability yields a
strict contraction on centered square-integrable functions. This is the
invariant-minorizing-measure case of the Doeblin spectral-gap mechanism
(Ferré, Hervé and Ledoux, Ann. IHP 48 (2012), §2.2).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Probability

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The averaging operator of a native Markov kernel. -/
def kernelAverage (P : Kernel X X) (f : X → ℝ) : X → ℝ :=
  fun x => ∫ y, f y ∂P x

private theorem integrable_kernelAverage (P : Kernel X X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    {f : X → ℝ} (hf : Integrable f π) :
    Integrable (kernelAverage P f) π ∧
      (∫ x, kernelAverage P f x ∂π) = ∫ x, f x ∂π := by
  let K : Kernel Unit X := Kernel.const Unit π
  have hk : (P ∘ₖ K) () = π := by rw [Kernel.comp_const, Kernel.const_apply, hπ]
  have hi : Integrable f ((P ∘ₖ K) ()) := hk ▸ hf
  exact ⟨by
    change Integrable (fun x => ∫ y, f y ∂P x) π
    simpa only [K, Kernel.const_apply] using hi.integral_comp, by
    have h := Kernel.integral_comp hi
    rw [hk] at h
    simpa [K, kernelAverage] using h.symm⟩

/-- The n-fold averaging operator is the expectation against the native
n-step transition kernel, almost everywhere for an integrable function of
a stationary Markov chain. -/
theorem kernelAverage_pow_ae [MeasurableSingletonClass X]
    (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hπ : P ∘ₘ π = π) {f : X → ℝ} (hf : Integrable f π) (n : ℕ) :
    kernelAverage (P^n) f =ᵐ[π] (kernelAverage P)^[n] f := by
  induction n with
  | zero =>
    apply Eventually.of_forall
    intro x
    change (∫ y, f y ∂Kernel.id x) = f x
    rw [Kernel.id_apply, integral_dirac]
  | succ n ih =>
    have hm : (P^(n+1)) = (P^n) ∘ₖ P := by
      rw [Kernel.pow_add, pow_one]
    have hinv := kernel_pow_stationary P π hπ (n+1)
    have hfi : Integrable f (((P^(n+1) : Kernel X X)) ∘ₘ π) := hinv.symm ▸ hf
    have hx : ∀ᵐ x ∂π, Integrable f ((P^(n+1)) x) :=
      Measure.ae_integrable_of_integrable_comp (κ := P^(n+1)) hfi
    have h : ∀ᵐ x ∂π, kernelAverage (P^n) f =ᵐ[P x] (kernelAverage P)^[n] f := by
      have h2 : kernelAverage (P^n) f =ᵐ[(P ∘ₘ π)] (kernelAverage P)^[n] f := hπ.symm ▸ ih
      exact Measure.ae_ae_of_ae_comp h2
    filter_upwards [hx,h] with x hfx hx'
    rw [hm] at hfx
    rw [hm, Function.iterate_succ_apply']
    change (∫ y, f y ∂((P^n) ∘ₖ P) x) = ∫ y, ((kernelAverage P)^[n] f) y ∂P x
    rw [Kernel.integral_comp hfx]
    exact integral_congr_ae hx'

/-- Uniform minorization by the invariant measure yields a strict centered
square-norm contraction on the actual averaging operator. No regularity
of the state space or of the square-integrable observable is imposed. -/
theorem doeblin_centered_sq_le (P : Kernel X X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    {ε : ℝ} (hε : 0 ≤ ε) (_hε1 : ε ≤ 1)
    (hminor : ∀ x, ENNReal.ofReal ε • π ≤ P x)
    {f : X → ℝ} (hf : MemLp f 2 π) (hmean : ∫ x, f x ∂π = 0) :
    MemLp (kernelAverage P f) 2 π ∧
      (∫ x, kernelAverage P f x ∂π) = 0 ∧
      (∫ x, (kernelAverage P f x)^2 ∂π) ≤
        (1-ε) * ∫ x, f x^2 ∂π := by
  let g := kernelAverage P f
  let v := ∫ x, f x^2 ∂π
  let f₂ : X → ℝ := fun x => f x^2
  have hi : Integrable f π := hf.integrable (by norm_num)
  have hi₂ : Integrable f₂ π := hf.integrable_sq
  have hgi := integrable_kernelAverage P π hπ hi
  have hgi₂ := integrable_kernelAverage P π hπ hi₂
  have hx : ∀ᵐ x ∂π, Integrable f (P x) := by
    have h : Integrable f (P ∘ₘ π) := hπ.symm ▸ hi
    exact Measure.ae_integrable_of_integrable_comp h
  have hx₂ : ∀ᵐ x ∂π, Integrable f₂ (P x) := by
    have h : Integrable f₂ (P ∘ₘ π) := hπ.symm ▸ hi₂
    exact Measure.ae_integrable_of_integrable_comp h
  have hd : ∀ᵐ x ∂π, (g x)^2 ≤ kernelAverage P f₂ x - ε*v := by
    filter_upwards [hx,hx₂] with x hfx hfx₂
    let c := g x
    let F : X → ℝ := fun y => (f y - c)^2
    have he : F = fun y => (f₂ y - (2*c)*f y) + c^2 := by
      funext y; dsimp [F,f₂]; ring
    have hF : ∀ (m : Measure X) [IsFiniteMeasure m],
        Integrable f m → Integrable f₂ m → Integrable F m := by
      intro m _ h1 h2
      rw [he]
      exact (h2.sub (h1.const_mul _)).add (integrable_const _)
    have hM := integral_mono_measure (hminor x) (Eventually.of_forall fun y => sq_nonneg (f y-c))
      (hF (P x) hfx hfx₂)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hε, smul_eq_mul] at hM
    have hA : (∫ y, F y ∂π) = v+c^2 := by
      rw [he]
      change (∫ y, (f₂ - (fun y => (2*c)*f y)) y + c^2 ∂π) = _
      rw [integral_add (hi₂.sub (hi.const_mul _)) (integrable_const _)]
      simp only [Pi.sub_apply]
      rw [integral_sub hi₂ (hi.const_mul _), integral_const_mul, hmean]
      simp [v,f₂,measureReal_def]
    have hB : (∫ y, F y ∂P x) = kernelAverage P f₂ x - c^2 := by
      rw [he]
      change (∫ y, (f₂ - (fun y => (2*c)*f y)) y + c^2 ∂P x) = _
      rw [integral_add (hfx₂.sub (hfx.const_mul _)) (integrable_const _)]
      simp only [Pi.sub_apply]
      rw [integral_sub hfx₂ (hfx.const_mul _), integral_const_mul]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      change kernelAverage P f₂ x - (2*c)*c + c^2 = _
      ring
    rw [hA,hB] at hM
    have hn : 0 ≤ ε*c^2 := mul_nonneg hε (sq_nonneg _)
    change c^2 ≤ _
    linarith
  have hv : 0 ≤ v := integral_nonneg fun x => sq_nonneg (f x)
  have hig2 : Integrable (fun x => (g x)^2) π := by
    refine hgi₂.1.mono' (hgi.1.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hd] with x hdx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [mul_nonneg hε hv]
  have hI := integral_mono_ae hig2 (hgi₂.1.sub (integrable_const (ε*v))) hd
  change (∫ x, g x ^ 2 ∂π) ≤ ∫ x, kernelAverage P f₂ x - ε*v ∂π at hI
  rw [integral_sub hgi₂.1 (integrable_const _), hgi₂.2] at hI
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hI
  refine ⟨(memLp_two_iff_integrable_sq hgi.1.aestronglyMeasurable).2 hig2,
    hgi.2.trans hmean, ?_⟩
  change _ ≤ (1-ε)*v
  change _ ≤ v-ε*v at hI
  linarith

/-- The spectral-gap estimate iterates on the centered L² space. -/
theorem doeblin_iterate_centered_sq_le (P : Kernel X X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hminor : ∀ x, ENNReal.ofReal ε • π ≤ P x)
    {f : X → ℝ} (hf : MemLp f 2 π) (hmean : ∫ x, f x ∂π = 0) (n : ℕ) :
    MemLp ((kernelAverage P)^[n] f) 2 π ∧
      (∫ x, ((kernelAverage P)^[n] f) x ∂π) = 0 ∧
      (∫ x, (((kernelAverage P)^[n] f) x)^2 ∂π) ≤
        (1-ε)^n * ∫ x, f x^2 ∂π := by
  induction n with
  | zero => simpa using And.intro hf (And.intro hmean (le_refl (∫ x, f x^2 ∂π)))
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := doeblin_centered_sq_le P π hπ hε hε1 hminor ih.1 ih.2.1
    refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2.2 (sub_nonneg.mpr hε1)

/-- Elementary `L²(μ)` Cauchy–Schwarz inequality for integrable functions on any measure space. -/
private theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ}
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hfmeas : AEStronglyMeasurable (fun x => |f x|) μ := by
    simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hf2.aestronglyMeasurable
  have hgmeas : AEStronglyMeasurable (fun x => |g x|) μ := by
    simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hg2.aestronglyMeasurable
  have hfL : MemLp (fun x => |f x|) 2 μ :=
    (memLp_two_iff_integrable_sq hfmeas).2 (by simpa only [sq_abs] using hf2)
  have hgL : MemLp (fun x => |g x|) 2 μ :=
    (memLp_two_iff_integrable_sq hgmeas).2 (by simpa only [sq_abs] using hg2)
  have hfL' : MemLp (fun x => |f x|) (ENNReal.ofReal (2:ℝ)) μ := by simpa using hfL
  have hgL' : MemLp (fun x => |g x|) (ENNReal.ofReal (2:ℝ)) μ := by simpa using hgL
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hfL' hgL'
  simp only [Real.norm_eq_abs, abs_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hh
  exact (abs_integral_le_integral_abs (μ := μ) (f := fun x => f x * g x)).trans
    (by simpa only [abs_mul] using hh)

/-- The covariance estimate of a stationary chain under a Doeblin
minorization, for arbitrary centered square-integrable observables. -/
theorem doeblin_iterate_covariance_le (P : Kernel X X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hminor : ∀ x, ENNReal.ofReal ε • π ≤ P x)
    {f g : X → ℝ} (hf : MemLp f 2 π) (hg : MemLp g 2 π)
    (hgmean : ∫ x, g x ∂π = 0) (n : ℕ) :
    |∫ x, f x * ((kernelAverage P)^[n] g) x ∂π| ≤
      Real.sqrt ((1-ε)^n) * Real.sqrt (∫ x, f x^2 ∂π) *
        Real.sqrt (∫ x, g x^2 ∂π) := by
  have h := doeblin_iterate_centered_sq_le P π hπ hε hε1 hminor hg hgmean n
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt π hf.integrable_sq h.1.integrable_sq
  calc
    _ ≤ Real.sqrt (∫ x, f x^2 ∂π) *
        Real.sqrt (∫ x, (((kernelAverage P)^[n] g) x)^2 ∂π) := hcs
    _ ≤ Real.sqrt (∫ x, f x^2 ∂π) *
        Real.sqrt ((1-ε)^n * ∫ x, g x^2 ∂π) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.2.2) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (pow_nonneg (sub_nonneg.mpr hε1) _)]
      ring

/-- The same covariance estimate expressed directly through the n-step
transition kernel, not through an auxiliary iterate. -/
theorem doeblin_covariance_le [MeasurableSingletonClass X]
    (P : Kernel X X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hminor : ∀ x, ENNReal.ofReal ε • π ≤ P x)
    {f g : X → ℝ} (hf : MemLp f 2 π) (hg : MemLp g 2 π)
    (hgmean : ∫ x, g x ∂π = 0) (n : ℕ) :
    |∫ x, f x * (∫ y, g y ∂(P^n) x) ∂π| ≤
      Real.sqrt ((1-ε)^n) * Real.sqrt (∫ x, f x^2 ∂π) *
        Real.sqrt (∫ x, g x^2 ∂π) := by
  have h := doeblin_iterate_covariance_le P π hπ hε hε1 hminor hf hg hgmean n
  have he := kernelAverage_pow_ae P π hπ (hg.integrable (by norm_num)) n
  have hi : (∫ x, f x * (∫ y, g y ∂(P^n) x) ∂π) =
      ∫ x, f x * ((kernelAverage P)^[n] g) x ∂π := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    exact congrArg (f x * ·) hx
  rw [hi]
  exact h

end TruthMines.Core.Probability
