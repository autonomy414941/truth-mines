module

public import TruthMines.NegativeSimplex.Expansion

/-!
# Measurable labels, agreement and conditional moments
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable {ι : Type*} [Fintype ι]

structure Cell (f : E → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1

/-- Includes randomized labels, with no constraint on the label frequencies. -/
structure Partition (A : ι → E → ℝ) : Prop where
  cell : ∀ i, Cell (A i)
  total : ∀ᵐ x ∂γ, ∑ i, A i x = 1

/-- Same-label probability for two standard Gaussian observations with correlation r. -/
def agreement (r : ℝ) (A : ι → E → ℝ) := ∑ i, cross r (A i) (A i)

def mass (f : E → ℝ) := ∫ x, f x ∂γ
def moment (f : E → ℝ) := ∫ x, f x • x ∂γ
def center (f : E → ℝ) := (mass f)⁻¹ • moment f
def gain (f : E → ℝ) := mass f * ‖center f‖^2
def entry (f : E → ℝ) (a b : E) := ∫ x, f x * hess a b x ∂γ

namespace Cell

variable {f : E → ℝ} (hf : Cell f)
include hf

omit [BorelSpace E] in
theorem lp {p : ℝ≥0∞} : MemLp f p γ :=
  MemLp.of_bound hf.measurable.aestronglyMeasurable 1 <| ae_of_all _ fun x => by
    rw [norm_eq_abs, abs_of_nonneg (hf.nonneg x)]
    exact hf.le _

omit [BorelSpace E] in
theorem int : Integrable f γ := hf.lp.integrable (le_refl 1)

theorem weighted_int : Integrable (fun x => f x • x) γ :=
  IsGaussian.integrable_id.smul_of_top_right hf.lp

omit [BorelSpace E] in
theorem mass_nonneg : 0 ≤ mass f := integral_nonneg hf.nonneg
omit [BorelSpace E] in
theorem moment_eq : moment f = mass f • center f := by
  by_cases h : mass f = 0
  · rw [h, zero_smul]
    have he := (integral_eq_zero_iff_of_nonneg hf.nonneg hf.int).mp h
    unfold moment
    rw [← integral_zero E E (μ := γ)]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, Pi.zero_apply, zero_smul]
  rw [center, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem first_mean (a : E) : (∫ x, f x * ⟪a,x⟫ ∂γ) = ⟪a,moment f⟫ := by
  rw [moment, ← integral_inner hf.weighted_int]
  simp_rw [real_inner_smul_right]

omit [BorelSpace E] in
theorem weighted {g : E → ℝ} (hg : Integrable g γ) :
    Integrable (fun x => f x * g x) γ := hg.smul_of_top_right hf.lp

theorem entry_eq (a b : E) :
    entry f a b = (∫ x, f x * (⟪a,x⟫ * ⟪b,x⟫) ∂γ) - mass f * ⟪a,b⟫ := by
  unfold entry hess
  simp_rw [mul_sub]
  rw [integral_sub (hf.weighted (pair_int a b)) (hf.int.mul_const _), integral_mul_const, mass]

theorem noise_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ E) :
    let δ := cross (-t) f f - (mass f ^ 2 - t * ‖moment f‖^2 +
      t^2/2 * ∑ i, ∑ j, entry f (b i) (b j) ^ 2);
    δ ≤ t^4 * mass f := by
  have hr : (-t)^2 ≤ 1 := by nlinarith
  let g : Space E := (hf.lp (p := 2)).toLp f
  have hg : (g : E → ℝ) =ᵐ[γ] f := hf.lp.coeFn_toLp
  have hn : ‖g‖^2 ≤ mass f := by
    rw [← real_inner_self_eq_norm_sq, dot_eq g g hg hg]
    exact integral_mono (hf.lp (p := 2) |>.integrable_mul (hf.lp (p := 2))) hf.int
      (fun x => mul_le_of_le_one_right (hf.nonneg x) (hf.le x))
  have hz : ⟪g,zeroTest⟫ = mass f := by
    rw [dot_eq _ _ hg zeroTest_ae]
    simp [mass]
  have ho (a : E) : ⟪g,firstTest a⟫ = ⟪a,moment f⟫ :=
    (dot_eq _ _ hg (firstTest_ae a)).trans (hf.first_mean a)
  have he (a b : E) : ⟪g,secondTest a b⟫ = entry f a b :=
    dot_eq _ _ hg (secondTest_ae a b)
  have h := term_bounds ht ht' hr b g
  simp only [truncation, cross_eq hr g g hg hg, hz, ho, he, b.sum_sq_inner_right] at h
  exact le_trans h (mul_le_mul_of_nonneg_left hn (by positivity))

end Cell

omit [BorelSpace E] in
theorem Partition.mass_sum {A : ι → E → ℝ} (h : Partition A) :
    ∑ i, mass (A i) = 1 := by
  unfold mass
  rw [← integral_finsetSum _ (fun i _ => (h.cell i).int), integral_congr_ae h.total]
  simp
