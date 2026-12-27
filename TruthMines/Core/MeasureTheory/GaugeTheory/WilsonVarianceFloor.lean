module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SparseTestVariance
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCornerDual
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.Duality

/-!
# Uniform covariance floor for every linear combination of SU(2) plaquettes

This is an unconditional finite-volume lower bound on the original
periodic Wilson probability. On bounded coupling sets the bulk action
variance is necessarily at least extensive. This does not imply a
lower bound on correlations across a time separation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner

open _root_.MeasureTheory SparseTestVariance

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def test (c : Plaquette4D L → ℝ) (a : ℝ) (U : GaugeConfig 2 L) :=
  (∑ p, c p * u p U) - a

theorem continuous_test (c : Plaquette4D L → ℝ) (a : ℝ) :
    Continuous (test c a) :=
  (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_u p)).sub continuous_const

variable (hL : ∀ i, 2 ≤ L i) (β : ℝ)

include hL

theorem pair (c : Plaquette4D L → ℝ) (a : ℝ) (p : Plaquette4D L) :
    ∫ U, dual β p U * test c a U ∂wilsonMeasure 2 L β =
      c p * ∫ U, dual β p U * u p U ∂wilsonMeasure 2 L β := by
  let μ := wilsonMeasure 2 L β
  have hh (q : Plaquette4D L) : Integrable (fun U => c q * (dual β p U * u q U)) μ :=
    int (continuous_const.mul ((continuous_dual β p).mul (continuous_u q)))
  have hk : Integrable (fun U => dual β p U * a) μ :=
    int ((continuous_dual β p).mul continuous_const)
  simp only [test, mul_sub, Finset.mul_sum, mul_left_comm (dual β p _) (c _)]
  rw [integral_sub (integrable_finsetSum _ fun q _ => hh q) hk, integral_mul_const,
    dual_zero hL β, zero_mul, sub_zero, integral_finsetSum _ (fun q _ => hh q)]
  rw [Finset.sum_eq_single p]
  · rw [integral_const_mul]
  · intro q _ hq
    rw [integral_const_mul,dual_off hL β hq,mul_zero]
  · simp

/-- The covariance matrix of the individual half traces dominates a
positive multiple of the identity, uniformly in the lattice sizes. -/
theorem lower (hβ : 0 ≤ β) (c : Plaquette4D L → ℝ) (a : ℝ) :
    Real.exp (-24*β) / 1152 * (∑ p, c p ^ 2) ≤
      ∫ U, (test c a U)^2 ∂wilsonMeasure 2 L β := by
  let μ := wilsonMeasure 2 L β
  let d := fun p => c p ^ 2 * ∫ U, dual β p U * u p U ∂μ
  let f := fun p U => c p * dual β p U
  have hf (p : Plaquette4D L) : Continuous (f p) :=
    continuous_const.mul (continuous_dual β p)
  have hz (p q : Plaquette4D L) (h : p ∉ neighbors q) :
      ∫ U, f p U * f q U ∂μ = 0 := by
    have he (U : GaugeConfig 2 L) : f p U * f q U =
        c p * c q * (dual β p U * dual β q U) := by unfold f; ring
    simp_rw [he]
    rw [integral_const_mul,dual_distant hL β h,mul_zero]
  have hv (p : Plaquette4D L) :
      ∫ U, f p U ^ 2 ∂μ ≤ Real.exp (24 * β) * d p := by
    simp only [f, d, mul_pow]
    rw [integral_const_mul, mul_left_comm (Real.exp _) (c p^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← integral_const_mul]
    exact integral_mono (int ((continuous_dual β p).pow 2))
      (int (continuous_const.mul ((continuous_dual β p).mul (continuous_u p))))
      (sq_dual hβ p)
  have ht (p : Plaquette4D L) : ∫ U, f p U * test c a U ∂μ = d p := by
    simp only [f, d, mul_assoc (c p)]
    rw [integral_const_mul,pair hL β]
    ring
  have hb := bound neighbors_card (by decide) hf hz
    (Real.exp_pos (24*β)) hv (continuous_test c a) ht
  have hx : 1/4 * ∑ p, c p ^ 2 ≤ ∑ p, d p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (dual_on hL β hβ p) (sq_nonneg _)
  have hh := hx.trans hb
  norm_num only [Nat.cast_ofNat] at hh
  rw [neg_mul,Real.exp_neg]
  change _ ≤ ∫ U, (test c a U)^2 ∂μ
  have he := Real.exp_pos (24*β)
  field_simp
  linarith only [hh]

/-- The full action at coefficient one has an extensive variance
for every bounded coupling interval. The estimate holds about every center. -/
theorem action (hβ : 0 ≤ β) (a : ℝ) :
    Real.exp (-24*β) / 192 * Fintype.card (Site4D L) ≤
      ∫ U, (wilsonAction 1 U - a)^2 ∂wilsonMeasure 2 L β := by
  let c := fun _ : Plaquette4D L => (-1:ℝ)
  let b := a - Fintype.card (Plaquette4D L)
  have he (U : GaugeConfig 2 L) : test c b U = wilsonAction 1 U - a := by
    simp only [test,c,b,wilsonAction,u,SU2WilsonBessel.halfTrace,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ, nsmul_eq_mul,Nat.cast_ofNat,neg_one_mul,
      Finset.sum_neg_distrib]
    ring
  have hu := lower hL β hβ c b
  simp_rw [he] at hu
  unfold c at hu
  norm_num [Wegner.card_plaquette4D] at hu ⊢
  linarith only [hu]

theorem uniform_action {B : ℝ} (hb : β ≤ B) (hβ : 0 ≤ β) (a : ℝ) :
    Real.exp (-24*B) / 192 * Fintype.card (Site4D L) ≤
      ∫ U, (wilsonAction 1 U - a)^2 ∂wilsonMeasure 2 L β :=
  le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [hb])) (by norm_num)) (by positivity))
    (action hL β hβ a)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner
