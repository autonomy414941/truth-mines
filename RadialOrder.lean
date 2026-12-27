module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Monotone radial likelihoods and the two sides of a compact group cut

Real coefficients suffice for the central SU(2) harmonics. The radial
mixture is non-atomic in the application. No discretization is assumed.
-/

@[expose] public section
namespace RadialOrder
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : Ω → ℝ}

theorem reversed (hp : Antitone p) (hq : Monotone q)
    (ip : Integrable p μ) (iq : Integrable q μ)
    (ipq : Integrable (fun x => p x * q x) μ) :
    (∫ x, p x*q x ∂μ) ≤ (∫ x, p x ∂μ) * (∫ x, q x ∂μ) := by
  have h (y : Ω) :
      (∫ x, p x*q x ∂μ) + p y*q y ≤ (∫ x, p x ∂μ) * q y + p y*(∫ x, q x ∂μ) := by
    have a : (∫ x, p x*q x + p y*q y ∂μ) ≤ (∫ x, p x*q y + p y*q x ∂μ) := by
      refine integral_mono (ipq.add (integrable_const _))
        ((ip.mul_const _).add (iq.const_mul _)) (fun x => ?_)
      rcases le_total x y with h | h
      · linarith only [mul_nonneg (sub_nonneg.mpr (hp h)) (sub_nonneg.mpr (hq h))]
      · linarith only [mul_nonneg (sub_nonneg.mpr (hp h)) (sub_nonneg.mpr (hq h))]
    rw [integral_add ipq (integrable_const _),
      integral_add (ip.mul_const _) (iq.const_mul _),
      integral_mul_const (q y) p, integral_const_mul (p y) q] at a
    simpa only [integral_const, probReal_univ, one_smul] using a
  have b : (∫ y, (∫ x, p x*q x ∂μ) + p y*q y ∂μ) ≤
      ∫ y, (∫ x, p x ∂μ)*q y + p y*(∫ x, q x ∂μ) ∂μ :=
    integral_mono ((integrable_const _).add ipq) ((iq.const_mul _).add (ip.mul_const _)) h
  rw [integral_add (integrable_const _) ipq, integral_add (iq.const_mul _) (ip.mul_const _),
    integral_const_mul, integral_mul_const] at b
  simp only [integral_const, probReal_univ, one_smul] at b
  linarith only [b]

theorem pair {c d : Ω → ℝ} (hp : Antitone p) (hq : Monotone q)
    (ip : Integrable p μ) (iq : Integrable q μ)
    (ipq : Integrable (fun x => p x * q x) μ)
    (idc : Integrable (fun x => d x * c x) μ)
    (h : ∀ x, |d x * c x| ≤ p x * q x) :
    |∫ x, d x * c x ∂μ| ≤ (∫ x, p x ∂μ) * (∫ x, q x ∂μ) := by
  refine le_trans ?_ (reversed hp hq ip iq ipq)
  rw [abs_le]
  constructor
  · rw [← integral_neg]
    exact integral_mono ipq.neg idc fun x => (abs_le.mp (h x)).1
  · exact integral_mono idc ipq fun x => (abs_le.mp (h x)).2

variable {G E : Type*} [MeasurableSpace G] {ν : Measure G}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Use the two copies of an averaged orbit amplitude as vectors. For
the group integral this identity comes from Haar invariance and inversion. -/
theorem gram {I : Type*} [Fintype I] (A B : I → E)
    (p q : I → ℝ) (c : ℝ) (hm : ∀ i, |p i| ≤ c*q i) :
    2*(∑ i, p i * ⟪A i,B i⟫) ≤
      c*((∑ i, q i * ‖A i‖^2) + (∑ i, q i * ‖B i‖^2)) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh : 2*|⟪A i,B i⟫| ≤ ‖A i‖^2 + ‖B i‖^2 := by
    linarith only [abs_real_inner_le_norm (A i) (B i), sq_nonneg (‖A i‖-‖B i‖)]
  have hp := mul_le_mul_of_nonneg_right (hm i) (abs_nonneg ⟪A i,B i⟫)
  have hl : 0 ≤ c*q i := (abs_nonneg _).trans (hm i)
  have hb := mul_le_mul_of_nonneg_left hh hl
  rw [← abs_mul] at hp
  linarith only [hp, hb, le_abs_self (p i * ⟪A i,B i⟫)]


open MeasureTheory MeasureTheory.Measure
variable [CompleteSpace E] [Group G] [MeasurableMul G]
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem orbit (A B : G → E) (ia : Integrable A ν) (ib : Integrable B ν)
    (h : ∀ g x, ⟪A g,B (g*x)⟫ = ⟪A 1,B x⟫) :
    (∫ x, ⟪A 1,B x⟫ ∂ν) = ⟪∫ g, A g ∂ν, ∫ g, B g ∂ν⟫ := by
  have a (g : G) : ⟪∫ x, B x ∂ν,A g⟫ = ∫ x, ⟪A 1,B x⟫ ∂ν := by
    rw [real_inner_comm, ← integral_inner ib (A g)]
    rw [← integral_mul_left_eq_self (μ := ν) (fun x => ⟪A g,B x⟫) g]
    exact integral_congr_ae (Filter.Eventually.of_forall (h g))
  rw [real_inner_comm (∫ g, B g ∂ν), ← integral_inner ia]
  simp_rw [a]
  simp

theorem crossing {I : Type*} [Fintype I] (A B : I → G → E)
    (ia : ∀ i, Integrable (A i) ν) (ib : ∀ i, Integrable (B i) ν)
    (h : ∀ i g x, ⟪A i g,B i (g*x)⟫ = ⟪A i 1,B i x⟫)
    (ha : ∀ i g x, ⟪A i g,A i (g*x)⟫ = ⟪A i 1,A i x⟫)
    (hb : ∀ i g x, ⟪B i g,B i (g*x)⟫ = ⟪B i 1,B i x⟫)
    (p q : I → ℝ) (c : ℝ) (hm : ∀ i, |p i| ≤ c*q i) :
    2*(∑ i, p i * ∫ x, ⟪A i 1,B i x⟫ ∂ν) ≤
      c*((∑ i, q i * ∫ x, ⟪A i 1,A i x⟫ ∂ν) + (∑ i, q i * ∫ x, ⟪B i 1,B i x⟫ ∂ν)) := by
  simp_rw [fun i => orbit _ _ (ia i) (ib i) (h i),
    fun i => orbit _ _ (ia i) (ia i) (ha i), fun i => orbit _ _ (ib i) (ib i) (hb i),
    real_inner_self_eq_norm_sq]
  exact gram _ _ _ _ _ hm

end
end RadialOrder
