module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Radial index comparison with the warped circle retained

The ordinary surface index estimate contains an integral of Gaussian
curvature along the geodesic. The radial warping inequality ρ''≤Kρ
from nonnegative three-dimensional Ricci curvature pays for the drift
at the endpoint. This calculation only concerns segments on which
ρ>0; it makes no assertion about geodesics crossing a collapsed axis. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem radial_index_integral {r : ℝ} (hr : 0≤r) {ρ u v K : ℝ→ℝ}
    (dρ : ∀t∈Icc 0 r, HasDerivAt ρ (u t) t)
    (du : ∀t∈Icc 0 r, HasDerivAt u (v t) t)
    (hρ : ∀t∈Icc 0 r, 0<ρ t)
    (rad : ∀t∈Icc 0 r, v t≤K t*ρ t)
    (integrable : IntegrableOn (fun t=>t^2*K t) (Icc 0 r)) :
    r^2*(u r/ρ r)-r ≤ ∫ t in 0..r, t^2*K t := by
  let f:=fun t:ℝ=>t^2*(u t/ρ t)-t
  let b:=fun t:ℝ=>2*t*(u t/ρ t)+t^2*((v t*ρ t-u t*u t)/(ρ t)^2)-1
  have der (t:ℝ) (ht:t∈Icc 0 r) : HasDerivAt f (b t) t := by
    have h:=(((hasDerivAt_pow 2 t).mul ((du t ht).div (dρ t ht) (hρ t ht).ne')).sub (hasDerivAt_id t))
    change HasDerivAt (fun t : ℝ => t^2 * (u t / ρ t) - t) _ t at h
    simpa [f,b,Nat.reduceSub,mul_comm,mul_left_comm,mul_assoc] using h
  have bound (t:ℝ) (ht:t∈Icc 0 r) : b t≤t^2*K t := by
    have q : v t/ρ t ≤ K t := (div_le_iff₀ (hρ t ht)).2 (rad t ht)
    have s : b t = t^2*(v t/ρ t)-(t*(u t/ρ t)-1)^2 := by
      dsimp [b];field_simp [(hρ t ht).ne'];ring
    rw [s]
    exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left q (sq_nonneg t))
  have I:=intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hr
    (fun t ht=>(der t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(der t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) integrable
    (fun t ht=>bound t (Ioo_subset_Icc_self ht))
  simpa [f] using I

/-- After the ordinary two-dimensional endpoint index test with transverse
field t/r, adding d(log ρ) to the endpoint Laplacian costs precisely the
one additional dimension of the warped product. -/
theorem weighted_square_distance_index_bound {r : ℝ} (hr : 0<r) {ρ u v K : ℝ→ℝ}
    (dρ : ∀t∈Icc 0 r, HasDerivAt ρ (u t) t)
    (du : ∀t∈Icc 0 r, HasDerivAt u (v t) t)
    (hρ : ∀t∈Icc 0 r, 0<ρ t)
    (rad : ∀t∈Icc 0 r, v t≤K t*ρ t)
    (integrable : IntegrableOn (fun t=>t^2*K t) (Icc 0 r))
    {ordinary : ℝ} (index : ordinary ≤ 4-(2/r)*(∫ t in 0..r,t^2*K t)) :
    ordinary+2*r*(u r/ρ r)≤6 := by
  have I:=radial_index_integral hr.le dρ du hρ rad integrable
  have h:=(mul_le_mul_of_nonneg_left I (a:=2/r) (by positivity))
  have E : (2/r)*(r^2*(u r/ρ r)-r)=2*r*(u r/ρ r)-2 := by field_simp [hr.ne']
  rw [E] at h
  linarith only [index,h]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
