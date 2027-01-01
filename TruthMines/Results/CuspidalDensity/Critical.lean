module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.InverseMean
public import TruthMines.Results.CuspidalDensity.Approximate

/-! # First moment of the product inside a weighted integral -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line intBound intBound_nonneg sum_norm_vertical_le)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A R : ℝ} {M k : ℕ}
  {S : Finset (ι × ℂ)}


def allowance (T e δ t : ℝ) (M : ℕ) := T ^ (e/2*δ+δ) * (1+|t|)^M / δ

def pay (B : Family ι) (X t : ℝ) (z : ι × ℂ) :=
  B.order z * ‖criticalShort B X t z‖

theorem pay_nonneg (B : Family ι) (X t : ℝ) (z : ι × ℂ) :
    0 ≤ pay B X t z := mul_nonneg (B.order_nonneg z) (norm_nonneg _)

theorem polynomial_mean (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e)
    (hA : e ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hk : M + 3 ≤ k)
    (hX : 1 ≤ X) (hσ : 1/2 ≤ σ) (hs : Box S H σ) (t : ℝ)
    (hR : δ ≤ R) (V : ι × ℂ → ℂ → ℂ) (hv : ∀ z ∈ S, TestBound (V z) T e δ R t M) :
    (∑ z ∈ S, pay B X t z * ‖verticalIntegral
      (weighted (V z) (center z t) (initial B.q (B.u z.1) B.v (rootLength T e δ))) δ‖) ≤
    intBound * (allowance T e δ t M *
      Real.sqrt (invSize (massSum B S) (X*rootLength T e δ) T p A δ M k)) := by
  let N := rootLength T e δ
  let P (z : ι × ℂ) := initial B.q (B.u z.1) B.v N
  let C := invSize (massSum B S) (X*N) T p A δ M k
  let G (z : ι × ℂ) (w : ℂ) := (pay B X t z : ℂ) * weighted (V z) (center z t) (P z) w
  have hi (z : ι × ℂ) (hz : z ∈ S) : Integrable (fun y : ℝ => G z (line δ y)) :=
    ((hv z hz).poly_shift hT he hδ hR B.q (B.u z.1) B.v N (center z t)).1.const_mul _
  have hg (y : ℝ) :
      ∑ z ∈ S, ‖G z (line δ y)‖ ≤ allowance T e δ t M * Real.sqrt C / (1+|y|)^2 := by
    have hp := Real.le_sqrt_of_sq_le (critical_product h hT he hA hδ hδ' hk hX
      (rootLength_ge hT he hδ) hσ hs t (w := line δ y) (by simp [hδ.le]))
    have h0 : 0 ≤ allowance T e δ t M := by unfold allowance; positivity
    rw [mul_div_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun z hz => ?_
    unfold G
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pay_nonneg _ _ _ _), norm_mul]
    refine (mul_le_mul_of_nonneg_left ((hv z hz).poly_line hT hδ hR B.q
      (B.u z.1) B.v N (center z t) y) (pay_nonneg _ _ _ _)).trans ?_
    exact le_of_eq (by unfold pay allowance N; ring)
  refine le_trans (le_of_eq ?_) (sum_norm_vertical_le (H := G) (x := fun _ => δ) hi hg)
  refine sum_congr rfl fun z _ => ?_
  unfold G verticalIntegral
  rw [integral_const_mul,mul_left_comm (2 * _ : ℂ)⁻¹, norm_mul (pay B X t z : ℂ),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pay_nonneg _ _ _ _)]

theorem integral_mean (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e)
    (hA : e ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hk : M + 3 ≤ k)
    (hX : 1 ≤ X) (hσ : 1/2 ≤ σ) (hs : Box S H σ) (t : ℝ)
    (hR : 2 ≤ R) (hc : e/2 + 3*δ ≤ δ*R)
    (V : ι × ℂ → ℂ → ℂ) (hv : ∀ z ∈ S, TestBound (V z) T e δ R t M) :
    (∑ z ∈ S, pay B X t z * ‖verticalIntegral
      (weighted (V z) (center z t) (B.f z.1)) R‖) ≤
    3 * intBound * allowance T e δ t M *
      Real.sqrt (invSize (massSum B S) (X*rootLength T e δ) T p A δ M k) := by
  have hN := rootLength_ge hT he hδ
  have hXY : X ≤ X * rootLength T e δ := le_mul_of_one_le_right (by linarith) hN
  have hm := Real.le_sqrt_of_sq_le (critical_inverse h hT he hA hδ hδ' hk hX hXY hσ hs t)
  have hcost : (1+|t|)^M ≤ allowance T e δ t M := by
    unfold allowance
    exact (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hT (by positivity))).trans
      (le_div_self (by positivity) hδ (by linarith))
  have hi := intBound_nonneg
  refine le_trans (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    ((hv z hz).approx (h.rows z.1) h.column (h.entire z.1) (h.target z.1)
      (show (center z t).re = 1/2 by simp [center]) hT he hδ hδ' hR hc)
    (pay_nonneg B X t z)) ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  have hp := polynomial_mean h hT he hA hδ hδ' hk hX hσ hs t (by linarith : δ ≤ R) V hv
  refine (add_le_add hp (mul_le_mul hm (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)) hi)
    (by positivity) (by positivity))).trans (le_of_eq ?_)
  ring

end TruthMines.Results.CuspidalDensity
