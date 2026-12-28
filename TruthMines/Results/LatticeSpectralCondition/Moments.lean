module

public import TruthMines.Results.LatticeSpectralCondition.FiberBound
public import TruthMines.Results.LatticeSpectralCondition.Separation

/-!
# Positive moments on one slice and mixed moments on the other
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open Polynomial

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- One family of correlations evaluated in two reflection-positive spaces.
On the first slice the two steps correspond to z and its complex conjugate.
On the second they are the time coordinate s and the tangent character w.
The map m deletes the active momentum and time coordinate. -/
def SameMoments (μ : Measure X) [IsFiniteMeasure μ] (L : C(X, ℂ) →L[ℂ] ℂ)
    (m : C(X, X)) (z s w : C(X, ℂ)) : Prop :=
  ∀ (n j : ℕ) (a : C(X, ℂ)),
    integralFunctional μ (a.comp m * z^n * (star z)^j) =
      L (a.comp m * s^n * w^j)

variable {μ : Measure X} [IsFiniteMeasure μ] {L : C(X, ℂ) →L[ℂ] ℂ}
variable {m : C(X, X)} {z s w : C(X, ℂ)}

private def poly (P : ℂ[X]) (z : C(X, ℂ)) : C(X, ℂ) :=
  ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n • z^n

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem poly_apply (P : ℂ[X]) (f : C(X, ℂ)) (x : X) :
    poly P f x = P.eval (f x) := by
  rw [poly, ContinuousMap.sum_apply, eval_eq_sum_range]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.pow_apply]

private theorem same_poly (h : SameMoments μ L m z s w) (a : C(X, ℂ)) (P : ℂ[X]) :
    integralFunctional μ (a.comp m * poly P z * star (poly P z)) =
      L (a.comp m * poly P s * star (poly P (star w))) := by
  simp only [poly, star_sum, star_smul, star_pow, star_star, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, map_sum, map_smul]
  unfold SameMoments at h
  simp_rw [h]

private def paired (P : ℂ[X]) (s w : C(X, ℂ)) : C(X, ℂ) :=
  poly P s * star (poly P (star w))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem paired_apply (P : ℂ[X]) (s w : C(X, ℂ)) (y : X) :
    paired P s w y = P.eval (s y) * star (P.eval (star (w y))) := by
  simp only [paired, ContinuousMap.mul_apply, poly_apply, ContinuousMap.star_apply]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem paired_pow (P : ℂ[X]) (n : ℕ) (s w : C(X, ℂ)) :
    paired (P^n) s w = (paired P s w)^n := by
  ext y
  rw [ContinuousMap.pow_apply, paired_apply, paired_apply, eval_pow, eval_pow, star_pow, mul_pow]

private theorem same_power (h : SameMoments μ L m z s w) (P : ℂ[X])
    (a : C(X, ℝ)) (n : ℕ) :
    ((∫ y, (a (m y) * ‖P.eval (z y)‖^2)^n ∂μ : ℝ) : ℂ) =
      L ((realLift (a.comp m) * paired P s w) ^ n) := by
  have ha : realLift (a.comp m) ^ n = ((realLift a)^n).comp m := by ext; rfl
  rw [mul_pow, ha, ← paired_pow, paired, ← mul_assoc, ← same_poly h,
    integralFunctional_apply]
  refine (integral_ofReal (𝕜 := ℂ) (μ := μ)
    (f := fun y => (a (m y) * ‖P.eval (z y)‖^2)^n)).symm.trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.comp_apply,
    ContinuousMap.pow_apply, poly_apply, eval_pow, star_pow, realLift, ContinuousMap.coe_mk]
  rw [mul_assoc, ← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, mul_pow]
  simp only [RCLike.ofReal_mul, RCLike.ofReal_pow]
  rfl

/-- Control at one support point. The paired functional can be complex, so
the positivity needed for taking roots is only on the starting slice. -/
theorem SameMoments.pointwise (h : SameMoments μ L m z s w)
    {K : Set X} (hK : IsCompact K) (hL : Controlled L K) {x : X} (hx : x ∈ μ.support)
    (P : ℂ[X]) {r : ℝ} (hr : 0 < r)
    (hb : ∀ y ∈ K, m y = m x → ‖P.eval (s y)‖ * ‖P.eval (star (w y))‖ ≤ r) :
    ‖P.eval (z x)‖^2 ≤ r := by
  let f : C(X, ℝ) := ⟨fun y => ‖P.eval (z y)‖^2,
    (P.continuous.comp z.continuous).norm.pow 2⟩
  apply fiber_bound hx hK hL m f (paired P s w) (fun _ => sq_nonneg _)
    (same_power h P) hr
  intro y hy he
  rw [paired_apply, norm_mul, norm_star]
  exact hb y hy he

end TruthMines.LatticeSpectralCondition
