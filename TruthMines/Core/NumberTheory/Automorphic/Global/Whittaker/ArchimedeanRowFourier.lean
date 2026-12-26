/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Fourier synthesis in a Banach representation

Vector-valued Fourier inversion recovers the correct row-character evaluation.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped FourierTransform ComplexInnerProductSpace SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {V E Y : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable (ρ : V→(E→L[ℂ] E))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E] in
/-- Strongly continuous operators act continuously on a continuous vector
family when their norms are locally uniformly bounded. -/
theorem continuous_bounded_evaluation
    (hρ : ∀ x : E, Continuous fun u=>ρ u x)
    (P : V→ℝ) (hP : Continuous P)
    (hnorm : ∀ u x, ‖ρ u x‖≤P u*‖x‖)
    {f : V→E} (hf : Continuous f) :
    Continuous fun u=>ρ u (f u) := by
  apply continuous_iff_continuousAt.mpr
  intro u₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := max 1 (P u₀+1)
  have hC : 0<C := (zero_lt_one : (0:ℝ)<1).trans_le (le_max_left ..)
  have hPev : ∀ᶠ u in 𝓝 u₀,P u≤C := by
    have hlt : P u₀<C := lt_of_lt_of_le (by linarith : P u₀<P u₀+1) (le_max_right ..)
    exact (hP.continuousAt.eventually (eventually_lt_nhds hlt)).mono fun _ h=>h.le
  filter_upwards [hPev,Metric.tendsto_nhds.mp (hf.continuousAt (x:=u₀))
    (ε/(2*C)) (by positivity),
    Metric.tendsto_nhds.mp ((hρ (f u₀)).continuousAt (x:=u₀)) (ε/2) (by positivity)]
    with u hPu h₁ h₂
  have hd : dist (ρ u (f u)) (ρ u (f u₀))≤C*dist (f u) (f u₀) := by
    rw [dist_eq_norm,←map_sub,dist_eq_norm]
    exact (hnorm u _).trans (mul_le_mul_of_nonneg_right hPu (norm_nonneg _))
  have h₃ : C*dist (f u) (f u₀)<ε/2 := by
    calc
      _ < C*(ε/(2*C)) := mul_lt_mul_of_pos_left h₁ hC
      _ = ε/2 := by field_simp
  exact (dist_triangle _ (ρ u (f u₀)) _).trans_lt (by linarith)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E] in
theorem continuous_isometric_evaluation
    (hρ : ∀ x : E, Continuous fun u=>ρ u x)
    (hnorm : ∀ u x, ‖ρ u x‖=‖x‖)
    {f : V→E} (hf : Continuous f) :
    Continuous fun u=>ρ u (f u) :=
  continuous_bounded_evaluation ρ hρ (fun _=>1) continuous_const
    (fun u x=>by rw [hnorm,one_mul]) hf

/-- Fourier synthesis by genuine column translations of a Schwartz family. -/
def rowFourierSynthesis (w : 𝓢(V,E)) : E :=
  ∫ u, ρ u ((𝓕 w) u)

omit [CompleteSpace E] in
theorem integrable_rowFourierSynthesis
    (hρ : ∀ x : E, Continuous fun u=>ρ u x)
    (hnorm : ∀ u x, ‖ρ u x‖=‖x‖) (w : 𝓢(V,E)) :
    Integrable (fun u=>ρ u ((𝓕 w) u)) := by
  exact (𝓕 w).integrable.mono
    (continuous_isometric_evaluation ρ hρ hnorm (𝓕 w).continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u=>(hnorm u _).le)

/-- Inverse Euclidean Fourier transformation recovers every covariant vector-valued row evaluation. -/
theorem rowFourierSynthesis_evaluate_of_integrable
    (w : 𝓢(V,E)) (hi : Integrable (fun u=>ρ u ((𝓕 w) u)))
    (L : E→L[ℂ] Y) (y : V)
    (hL : ∀ u x, L (ρ u x) =
      Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • L x)
    : L (rowFourierSynthesis ρ w) = L (w y) := by
  have hi₁ : Integrable (fun u=>Complex.exp (↑(2 * Real.pi * inner ℝ u y) *
      Complex.I) • (𝓕 w) u) := by
    have hnorm' (u : V) :
        ‖Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I)‖=1 := by
      rw [Complex.norm_exp]
      simp
    have hFw : Integrable (fun u : V=>(𝓕 w : 𝓢(V,E)) u) := (𝓕 w).integrable
    apply hFw.mono
    · have hp : Continuous (fun u : V=>Complex.exp
          (↑(2 * Real.pi * inner ℝ u y) * Complex.I)) := by
        fun_prop
      exact (hp.smul (𝓕 w).continuous).aestronglyMeasurable
    · exact Eventually.of_forall fun u=>by rw [norm_smul,hnorm',one_mul]
  calc
    _ = ∫ u, L (ρ u ((𝓕 w) u)) := (L.integral_comp_comm hi).symm
    _ = ∫ u, L (Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • (𝓕 w) u) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun u=>by
        change L (ρ u ((𝓕 w) u)) = L (Complex.exp
          (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • (𝓕 w) u)
        rw [hL,map_smul]
    _ = L (∫ u, Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • (𝓕 w) u) :=
      L.integral_comp_comm hi₁
    _ = L ((𝓕⁻ (𝓕 w)) y) := by rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
    _ = L (w y) := by rw [FourierTransform.fourierInv_fourier_eq]

/-- The isometric case needs no separate integrability hypothesis. -/
theorem rowFourierSynthesis_evaluate
    (hρ : ∀ x : E, Continuous fun u=>ρ u x)
    (hnorm : ∀ u x, ‖ρ u x‖=‖x‖)
    (L : E→L[ℂ]Y) (y : V)
    (hL : ∀ u x,L (ρ u x)=
      Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • L x)
    (w : 𝓢(V,E)) : L (rowFourierSynthesis ρ w)=L (w y) :=
  rowFourierSynthesis_evaluate_of_integrable ρ w
    (integrable_rowFourierSynthesis ρ hρ hnorm w) L y hL

/-- Fourier synthesis is natural under a continuous linear coefficient
map intertwining the actual column actions. -/
theorem rowFourierSynthesis_intertwines
    (τ : V→(Y→L[ℂ]Y)) (P : E→L[ℂ]Y)
    (hP : ∀ u x,P (ρ u x)=τ u (P x))
    (w : 𝓢(V,E)) (z : 𝓢(V,Y))
    (hz : ∀ u,P (w u)=z u)
    (hi : Integrable (fun u=>ρ u ((𝓕 w) u))) :
    P (rowFourierSynthesis ρ w)=rowFourierSynthesis τ z := by
  have hFourier (u : V) : P ((𝓕 w) u)=(𝓕 z) u := by
    rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq]
    rw [←P.integral_comp_comm ((Real.fourierIntegral_convergent_iff u).2 w.integrable)]
    apply integral_congr_ae
    exact .of_forall fun x=>by
      change P (Real.fourierChar (-inner ℝ x u) • w x)=Real.fourierChar (-inner ℝ x u) • z x
      simp only [Circle.smul_def,map_smul,hz]
  rw [rowFourierSynthesis,rowFourierSynthesis,←P.integral_comp_comm hi]
  apply integral_congr_ae
  exact .of_forall fun u=>by
    change P (ρ u ((𝓕 w) u))=τ u ((𝓕 z) u)
    rw [hP,hFourier]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
