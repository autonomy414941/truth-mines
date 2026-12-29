module

public import TruthMines.Results.Sandglass.Constants
public import TruthMines.Results.Sandglass.Aggregate
public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# Reducing the global cost to a sum of local contributions

The two differences measure the imbalance of the marginals exactly.
Their quadratic entropy deficits absorb the cost of replacing the
product of the marginals by an affine function of their sum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

private theorem diff_tangent {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy p ≤ 0.2169131 + 1.417843*p - (p-0.195)^2 := by
  have hh := binEntropy_tangent (y := 0.195) hp hp1 (by norm_num) (by norm_num)
  linarith only [hh,diff_intercept,mul_le_mul_of_nonneg_right diff_slope hp]

private theorem mask_tangent {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    binEntropy z ≤ 0.3667254 + 0.8141824*z := by
  have hh := binEntropy_tangent (y := 0.307) hz hz1 (by norm_num) (by norm_num)
  linarith only [hh,mask_intercept,mul_le_mul_of_nonneg_right mask_slope hz,sq_nonneg (z-0.307)]

theorem product_at (r : ℝ) {p q z u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : u-v = q-p) (hs : u+v = p+q+40/13*z) :
    1.049822 * (2/3*(p+q+40/13*z) - 4/9 - ((p-r)^2+(q-r)^2)/2) ≤
      log (1+odds) * (u*v) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right base_lower (mul_nonneg hu hv))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (u-v)^2 = (q-p)^2 := by rw [hd]
  linarith only [hs,he,sq_nonneg (u+v-4/3),sq_nonneg (p+q-2*r)]

theorem global_linear {p q z u v : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : u-v = q-p) (hs : u+v = p+q+40/13*z) :
    globalCost p q z u v ≤ 0.699890 + 0.090619*(p+q) + 0.578565*z := by
  unfold globalCost
  linarith only [hp,hq,hz,diff_tangent hp hp1,diff_tangent hq hq1,mask_tangent hz hz1,
    mul_le_mul_of_nonneg_left odds_upper hz,product_at 0.195 hu hv hd hs,
    sq_nonneg (p-0.195),sq_nonneg (q-0.195)]

namespace Scaled

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} (h : Scaled X Y)

theorem marginal_sum (i : I) :
    X.marginal i + Y.marginal i = h.diff i + h.flip.diff i + 40/13 * h.masked i := by
  rw [h.first_marginal,h.second_marginal,diff,diff,h.slice_flip,h.masked_eq,
    ← slice_mul,← slice_add,← slice_add,← slice_add]
  unfold slice odds
  apply h.mask.congr
  intro c _
  ring

end Scaled

end TruthMines.Sandglass
