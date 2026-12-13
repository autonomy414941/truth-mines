module

public import TruthMines.PhaseOverlap.Cancellation

/-!
# Testing projected overlap

Several statements below are in quadratic dual form. A density of
squared L² norm at most B contributes at most B + ∫ F² to a test 2F.
This version accommodates unbounded tests and infinite energies.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

lemma young (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add
    (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
  nlinarith [sq_nonneg (a.toReal - b.toReal)]

private lemma test {ρ σ : Measure ℝ} {F H : ℝ → ℝ≥0∞} (hf : Measurable F) (hh : Measurable H)
    (hd : ρ ≤ σ + volume.withDensity H) :
    2 * (∫⁻ t, F t ∂ρ) ≤ 2 * (∫⁻ t, F t ∂σ) + (∫⁻ t, F t ^ 2) + ∫⁻ t, H t ^ 2 := by
  refine (mul_le_mul_right (lintegral_mono' hd (le_refl F)) 2).trans ?_
  rw [lintegral_add_measure, mul_add, add_assoc,
    lintegral_withDensity_eq_lintegral_mul _ hh hf, ← lintegral_const_mul 2 (hh.mul hf),
    ← lintegral_add_left (hf.pow_const (2 : ℕ))]
  exact add_le_add_right (lintegral_mono fun t => by
    rw [Pi.mul_apply, mul_comm (H t)]
    exact young _ _) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1
local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

variable (μ ν : Measure (sphere (0 : E) 1)) (l r : Label (sphere (0 : E) 1))

def common (p : E × E) := μ.map (phase p.1 p.2) ⊓ ν.map (phase p.1 p.2)

def paid (p : E × E) := charge μ ν l r (phase p.1 p.2) (phase p.1 p.2)

def observe (ρ : E × E → Measure ℝ) (F : (E × E) × ℝ → ℝ≥0∞) (p : E × E) :=
  ∫⁻ t, F (p,t) ∂ρ p

def cost (F : (E × E) × ℝ → ℝ≥0∞) (p : E × E) := ∫⁻ t, F (p,t) ^ 2

def chartKernel (h : E) (p : S × S) := kernel (chart h p.1, chart h p.2)

def averageEnergy :=
  ∫⁻ h, energy μ ν l r (chartKernel h) ∂stdGaussian E

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : (E × E) × ℝ → ℝ≥0∞}

lemma measurable_observe (hf : Measurable F) :
    Measurable (observe (common μ ν) F) :=
  measurable_common (views μ joint_phase) (views ν joint_phase) hf

lemma measurable_payment (hf : Measurable F) :
    Measurable (observe (paid μ ν l r) F) := by
  let κ := views (μ.withDensity l) joint_phase + views (ν.withDensity r) joint_phase
  exact hf.lintegral_kernel_prod_right' (κ := κ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_cost (hf : Measurable F) : Measurable (cost F) :=
  (hf.pow_const (2 : ℕ)).lintegral_prod_right'

private lemma fixed_chart (hf : Measurable F) (h : E) :
    2 * (∫⁻ g, observe (common μ ν) F (h,g) ∂stdGaussian E) ≤
    2 * (∫⁻ g, observe (paid μ ν l r) F (h,g) ∂stdGaussian E) +
      (∫⁻ g, cost F (h,g) ∂stdGaussian E) + energy μ ν l r (chartKernel h) := by
  rcases eq_or_lt_of_le (le_top : energy μ ν l r (chartKernel h) ≤ ∞) with ht|ht
  · rw [ht, add_top]; exact le_top
  let P (p : E × (sphere (0 : E) 1)) := phase h p.1 p.2
  have hp : Measurable P := by unfold P phase; fun_prop
  have hc : ∀ᵐ p ∂μ.prod ν, Transverse (stdGaussian E) (gap P P p) (chartKernel h p) := by
    refine ae_of_all _ fun p => ?_
    have he : gap P P p = gap linear linear (chart h p.1, chart h p.2) := by
      ext g
      simp only [gap, P, phase, linear, chart, real_inner_smul_left, div_eq_mul_inv, mul_comm]
    rw [he]
    exact linear_transverse _
  obtain ⟨H, hm, hb, hH⟩ := overlap l r hp hp hc ht
  refine le_trans ?_ (add_le_add_right hb _)
  have hc' : Measurable fun g => observe (paid μ ν l r) F (h,g) :=
    (measurable_payment μ ν l r hf).comp measurable_prodMk_left
  have hu : Measurable fun g => cost F (h,g) := (measurable_cost hf).comp measurable_prodMk_left
  rw [← lintegral_const_mul' 2 _ (by norm_num), ← lintegral_const_mul' 2 _ (by norm_num)]
  have hw : Measurable fun g => 2 * observe (paid μ ν l r) F (h,g) :=
    measurable_const.mul hc'
  rw [← lintegral_add_left hw]
  have hw' : Measurable fun g => 2 * observe (paid μ ν l r) F (h,g) + cost F (h,g) :=
    hw.add hu
  rw [← lintegral_add_left hw']
  apply lintegral_mono_ae
  filter_upwards [hH] with g hg
  exact test (F := fun t => F ((h,g),t)) (H := fun t => H (g,t))
    (hf.comp measurable_prodMk_left) (hm.comp measurable_prodMk_left) hg

theorem gaussian_tests (hf : Measurable F) :
    2 * (∫⁻ p, observe (common μ ν) F p ∂G) ≤
      2 * (∫⁻ p, observe (paid μ ν l r) F p ∂G) +
        (∫⁻ p, cost F p ∂G) + averageEnergy μ ν l r := by
  have h₁ := measurable_observe μ ν hf
  have h₂ := measurable_payment μ ν l r hf
  have h₃ := measurable_cost hf
  rw [lintegral_prod _ h₁.aemeasurable, lintegral_prod _ h₂.aemeasurable,
    lintegral_prod _ h₃.aemeasurable, ← lintegral_const_mul' 2 _ (by norm_num),
    ← lintegral_const_mul' 2 _ (by norm_num), averageEnergy]
  have hm : Measurable fun h => 2 * (∫⁻ g, observe (paid μ ν l r) F (h,g) ∂stdGaussian E) :=
    measurable_const.mul h₂.lintegral_prod_right'
  rw [← lintegral_add_left hm]
  have hm' : Measurable fun h => 2 * (∫⁻ g, observe (paid μ ν l r) F (h,g) ∂stdGaussian E) +
      (∫⁻ g, cost F (h,g) ∂stdGaussian E) := hm.add h₃.lintegral_prod_right'
  rw [← lintegral_add_left hm']
  exact lintegral_mono (fixed_chart μ ν l r hf)

end TruthMines.PhaseOverlap
