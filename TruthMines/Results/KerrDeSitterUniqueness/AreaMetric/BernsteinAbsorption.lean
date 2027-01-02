module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact quartic barrier for the all-rotation area-metric Bernstein estimate
This scalar inequality absorbs the two Hessian errors pointwise on the
rescaled ball. It does not assume an inequality on a finite sample of jets. -/
@[expose] public noncomputable section
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

def bA (r : ℝ) := (31/5:ℝ) * (1-r^2) + (9/5:ℝ)*r
def bB (r : ℝ) := (9/100:ℝ) * (1-r^2) + (62/5:ℝ)*r
private def loss (r : ℝ) :=
  ((3/2:ℝ)*(bA r)^2 + (9/10:ℝ)*bA r*bB r+(bB r)^2)/(4*(519/400:ℝ))+
    (93/10:ℝ)*(1-r^2)
private theorem loss_lt_69_halves {r : ℝ} (h0:0≤r) (h1:r≤1) : loss r < 69/2 := by
  have hn : 0 ≤ 1-r := sub_nonneg.mpr h1
  have h :
      loss r =
      (354791/17300:ℝ)*(1-r)^4 + (176933/6920:ℝ)*4*r*(1-r)^3+
      (1209842/38925:ℝ)*6*r^2*(1-r)^2 + (415031/12975:ℝ)*4*r^3*(1-r)+
      (89354/2595:ℝ)*r^4 := by unfold loss bA bB; ring
  rw [h]
  calc
    _ ≤ (689/20:ℝ)*(1-r)^4 + (689/20:ℝ)*4*r*(1-r)^3+
        (689/20:ℝ)*6*r^2*(1-r)^2 + (689/20:ℝ)*4*r^3*(1-r)+
        (689/20:ℝ)*r^4  := by
      have wt (x y : ℝ) (hc : x ≤ (689/20:ℝ)) (hy : 0≤y) : 0≤(689/20-x)*y :=
        mul_nonneg (sub_nonneg.mpr hc) hy
      nlinarith only [
        wt (354791/17300) ((1-r)^4) (by norm_num) (by positivity),
        wt (176933/6920) (4*r*(1-r)^3) (by norm_num) (by positivity),
        wt (1209842/38925) (6*r^2*(1-r)^2) (by norm_num) (by positivity),
        wt (415031/12975) (4*r^3*(1-r)) (by norm_num) (by positivity),
        wt (89354/2595) (r^4) (by norm_num) (by positivity)]
    _ = (689/20:ℝ) := by ring
    _ < 69/2 := by norm_num

/-- Uniform in the radius and both tensor norms. The $69/2$ is the contribution
of half of the coefficient $69$ in the auxiliary twist-square term. -/
theorem bernsteinHessianAbsorption {r h n : ℝ} (h0 : 0≤r) (h1 : r≤1) :
    0 < h^2 + (3/2:ℝ)*n^2 - (9/10:ℝ)*h*n - bA r*h - bB r*n -
        (93/10:ℝ)*(1-r^2) + 69/2 := by
  have iden :
      h^2+(3/2:ℝ)*n^2-(9/10:ℝ)*h*n-bA r*h-bB r*n-(93/10:ℝ)*(1-r^2) =
      (h-(9/20:ℝ)*n-bA r/2)^2 + (519/400:ℝ)*
        (n-(bB r+(9/20:ℝ)*bA r)/(2*(519/400:ℝ)))^2 - loss r := by
    unfold loss; ring
  rw [iden]
  have hpos : 0 ≤ (519/400:ℝ)*(n-(bB r+(9/20:ℝ)*bA r)/(2*(519/400:ℝ)))^2 := by positivity
  linarith [sq_nonneg (h-(9/20:ℝ)*n-bA r/2),loss_lt_69_halves h0 h1]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
