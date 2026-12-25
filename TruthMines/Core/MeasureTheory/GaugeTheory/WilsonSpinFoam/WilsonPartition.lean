module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.PlaquetteContraction
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.EnergyTransport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exact spin-foam dual of the four-dimensional SU(2) Wilson partition function

This is the pure-gauge partition-function duality of Oeckl and Pfeiffer,
*Nuclear Physics B* **598** (2001), 400–426, §3.1, equation (3.8)
(https://arxiv.org/abs/hep-th/0008095), specialized to the periodic 4D
Wilson action. We contract invariant projectors rather than choosing bases
of intertwiners. The subsequent site-factorized expression (3.12) is not
asserted in this module; it is proved in `WilsonSpinFoam.SiteLocal`.
The four magnetic indices per face and genuine unitary
spin representatives are supplied by the preceding modules.

There is no continuum limit or assertion of a physical mass gap.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam

open CompactGraph SU2WilsonBessel WilsonGradient

private theorem count_pi_nat {F : Type*} [Fintype F] :
    Measure.pi (fun _ : F => (Measure.count : Measure ℕ)) = Measure.count := by
  apply Measure.ext_of_singleton
  intro j
  simp

/-- Absolute series on a finite product of countable label spaces. -/
private theorem faceProduct_hasSum {F : Type*} [Fintype F] (f : F → ℕ → ℝ) (b : F → ℝ)
    (h : ∀ p, HasSum (f p) (b p)) :
    HasSum (fun j : F → ℕ => ∏ p : F, f p (j p)) (∏ p, b p) := by
  have hi (p : F) : Integrable (f p) Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_eq_abs] using (h p).summable.abs)
  have hpi := Integrable.fintype_prod (μ := fun _ : F => (Measure.count : Measure ℕ)) hi
  have hc := hpi
  rw [count_pi_nat] at hc
  have hs := (integrable_count_iff.mp hc).of_norm.hasSum
  have hi' (p : F) : (∫ n, f p n ∂Measure.count) = b p := by
    rw [integral_countable (hi p)]
    simpa [measureReal_def] using (h p).tsum_eq
  have e := integral_fintype_prod_eq_prod (μ := fun _ : F => (Measure.count : Measure ℕ)) f
  simp_rw [hi'] at e
  rw [count_pi_nat, integral_countable hc] at e
  simpa only [show (∑' j : F → ℕ, ∏ p, f p (j p)) = ∏ p, b p by
    simpa [measureReal_def] using e] using hs

private theorem raw_kernel {β : ℝ} (hβ : 0 < β) (g : SUN 2) :
    HasSum (fun n => wilsonCharacterCoeff n β * spinCharacter n g) (wilsonPlaquetteKernel β g) := by
  have hc := (wilsonCharacterCoeff_pos 0 hβ).ne'
  have h := (hasSum_wilsonNormalizedCharacterExpansion hβ.le g).mul_left (wilsonCharacterCoeff 0 β)
  rw [show wilsonCharacterCoeff 0 β * (wilsonPlaquetteKernel β g / wilsonCharacterCoeff 0 β) =
    wilsonPlaquetteKernel β g by field_simp] at h
  convert h using 1
  funext n
  have hn : (((n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  unfold wilsonNormalizedCoeff
  field_simp

theorem genuine_spin_trace (n : ℕ) (g : SUN 2) :
    ((spinDualEquiv n).representative.matrices g).1.trace = (spinCharacter n g : ℂ) := by
  rw [← spinDualEquiv_character]
  change _ = LinearMap.trace ℂ _ ((spinDualEquiv n).representative.matrices g).1.toLin'
  simp

private theorem char_identity (n : ℕ) : spinCharacter n 1 = ((n+1 : ℕ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [← genuine_spin_trace, map_one]
  simp [spinDualEquiv_dimension]

/-- Raw coefficient of a face of spin `n/2` in the Wilson Boltzmann kernel. -/
def faceWeight (β : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-β) * (2 * ((n+1 : ℕ) : ℝ) * modifiedBesselI (n+1) β / β)

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- A basis-coordinate contraction from the lattice incidence data, spin labels and finite
orthogonal projections. In particular there is no gauge-field integral here. -/
def foamTerm (β : ℝ) (j : Plaquette4D L → ℕ) : ℂ :=
  ((∏ p, faceWeight β (j p) : ℝ) : ℂ) *
    contraction (fun p => spinDualEquiv (j p))
      (fun p => plaquetteEdge p 0) (fun p => plaquetteEdge p 1)
      (fun p => plaquetteEdge p 2) (fun p => plaquetteEdge p 3)

def coloringValue (β : ℝ) (j : Plaquette4D L → ℕ) (U : GaugeConfig 2 L) : ℝ :=
  ∏ p, wilsonCharacterCoeff (j p) β * spinCharacter (j p) (plaquetteHolonomy U p)

private theorem term_integral (β : ℝ) (hβ : 0 < β) (j : Plaquette4D L → ℕ) :
    ((∫ U, coloringValue β j U ∂configHaar 2 L : ℝ) : ℂ) = foamTerm β j := by
  let A := fun p => spinDualEquiv (j p)
  have h := integral_faceTraces_eq_contraction A (fun p => plaquetteEdge p 0)
    (fun p => plaquetteEdge p 1) (fun p => plaquetteEdge p 2) (fun p => plaquetteEdge p 3)
    (sunHaar 2)
  change (∫ U : GaugeConfig 2 L, ∏ p, ((spinDualEquiv (j p)).representative.matrices
    (plaquetteHolonomy U p)).1.trace ∂configHaar 2 L) = _ at h
  simp_rw [genuine_spin_trace, ← Complex.ofReal_prod, integral_complex_ofReal] at h
  rw [foamTerm, ← h, ← Complex.ofReal_mul]
  congr 1
  simp_rw [coloringValue, Finset.prod_mul_distrib, integral_const_mul,
    wilsonCharacterCoeff_eq_bessel _ hβ]
  rfl

/-- The Wilson character series is dominated in the Haar integral of the absolute
value. This common estimate also permits insertion of any bounded observable. -/
theorem coloring_integrable_series (β : ℝ) (hβ : 0 < β) :
    (∀ j : Plaquette4D L → ℕ, Integrable (coloringValue β j) (configHaar 2 L)) ∧
    Summable (fun j : Plaquette4D L → ℕ => ∫ U, ‖coloringValue β j U‖ ∂configHaar 2 L) := by
  let M (n : ℕ) := wilsonCharacterCoeff n β * ((n+1 : ℕ) : ℝ)
  have hM : HasSum M (wilsonPlaquetteKernel β 1) := by
    simpa only [M, char_identity] using raw_kernel hβ 1
  have hprod := (faceProduct_hasSum (fun _ : Plaquette4D L => M) _ fun _ => hM).summable
  have bound (j : Plaquette4D L → ℕ) (U : GaugeConfig 2 L) :
      ‖coloringValue β j U‖ ≤ ∏ p, M (j p) := by
    rw [coloringValue, Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro p _
    rw [abs_mul, abs_of_pos (wilsonCharacterCoeff_pos _ hβ)]
    exact mul_le_mul_of_nonneg_left (abs_spinCharacter_le _ _) (wilsonCharacterCoeff_pos _ hβ).le
  have hint (j : Plaquette4D L → ℕ) : Integrable (coloringValue β j) (configHaar 2 L) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply continuous_finsetProd _ fun p _ => continuous_const.mul ?_
    exact ((Polynomial.Chebyshev.U ℝ (j p : ℤ)).continuous.comp
      continuous_halfTrace).comp (continuous_plaquetteHolonomy p)
  have hb : Summable fun j : Plaquette4D L → ℕ => ∫ U, ‖coloringValue β j U‖ ∂configHaar 2 L :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg (fun U => norm_nonneg _)) (fun j => by
      simpa using (integral_mono (hint j).norm (integrable_const (∏ p, M (j p)))
        (bound j))) hprod
  exact ⟨hint, hb⟩

/-- The untruncated Wilson expansion at each individual gauge configuration. -/
theorem hasSum_coloringValue (β : ℝ) (hβ : 0 < β) (U : GaugeConfig 2 L) :
    HasSum (fun j : Plaquette4D L → ℕ => coloringValue β j U) (boltzmannWeight β U) := by
  rw [boltzmannWeight_eq_prod_wilsonPlaquetteKernel]
  unfold coloringValue
  exact faceProduct_hasSum (fun p n => wilsonCharacterCoeff n β * spinCharacter n (plaquetteHolonomy U p))
    (fun p => wilsonPlaquetteKernel β (plaquetteHolonomy U p)) (fun p => raw_kernel hβ (plaquetteHolonomy U p))

/-- The full-projector form of Oeckl–Pfeiffer duality on the native periodic lattice
for every positive coupling: every genuine spin appears, and all integrations
have been evaluated as finite-dimensional link intertwiner projectors. The
series is absolutely summable, without an admissibility truncation. -/
theorem wilson_spin_foam_duality (β : ℝ) (hβ : 0 < β) :
    HasSum (foamTerm (L := L) β) ((partitionFunction 2 L β : ℝ) : ℂ) ∧
      Summable (fun j : Plaquette4D L → ℕ => ‖foamTerm β j‖) := by
  obtain ⟨hint, hb⟩ := coloring_integrable_series (L := L) β hβ
  have hsum := hasSum_integral_of_summable_integral_norm hint hb
  have e (U : GaugeConfig 2 L) := (hasSum_coloringValue β hβ U).tsum_eq
  simp_rw [e] at hsum
  have hc := Complex.ofRealCLM.hasSum hsum
  change HasSum (fun j => ((∫ U, coloringValue β j U ∂configHaar 2 L : ℝ) : ℂ)) _ at hc
  simp_rw [term_integral β hβ] at hc
  refine ⟨hc, ?_⟩
  simp_rw [← term_integral β hβ, Complex.norm_real, Real.norm_eq_abs]
  exact hsum.summable.abs

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam
