module

public import TruthMines.Core.Probability.VonMisesFisher
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bessel normalization of the von Mises–Fisher distribution

DLMF 10.25.2, the power series of the modified Bessel function of the first
kind, with real order and positive argument. We identify it directly with
the partition function and its derivative obtained from actual Euclidean
surface probability, via the exact moments.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Pointwise BigOperators Topology ProbabilityTheory

noncomputable section

variable (n : ℕ) [NeZero n]

/-- Real-order modified Bessel function of the first kind in the standard
DLMF 10.25.2 power-series form (used for nonnegative order and positive
argument). This extends, rather than replacing, the integer-order angular
integral convention. -/
def modifiedBesselIReal (ν t : ℝ) : ℝ :=
  (t / 2) ^ ν * ∑' k : ℕ, (t^2 / 4)^k /
    ((k.factorial : ℝ) * Real.Gamma (ν + k + 1))

theorem axialMoment_odd (hn : 2 ≤ n) (k : ℕ) :
    axialMoment n (2*k+1) = 0 := by
  induction k with
  | zero => simpa using axialMoment_one n hn
  | succ k ih =>
    have h := axialMoment_recurrence n (2*k+1)
    rw [ih, mul_zero] at h
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (NeZero.pos n)
    have hne : ((2*k+1 : ℕ) : ℝ) + n ≠ 0 := by positivity
    have hm := (mul_eq_zero.mp h).resolve_left hne
    rwa [show 2*(k+1)+1 = 2*k+1+2 by omega]

/-- The normalized even moment, i.e. the even Taylor coefficient of the partition. -/
def evenCoefficient (k : ℕ) : ℝ := axialMoment n (2*k) / ((2*k).factorial : ℝ)

private theorem evenCoefficient_rec (k : ℕ) :
    4 * ((k : ℝ)+1) * ((n : ℝ)/2+k) * evenCoefficient n (k+1) =
      evenCoefficient n k := by
  have h := axialMoment_recurrence n (2*k)
  rw [show 2*k+2 = 2*(k+1) by omega] at h
  push_cast at h
  unfold evenCoefficient
  rw [show 2*(k+1) = (2*k+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  rw [show 2*k+1+1 = 2*(k+1) by omega]
  push_cast
  have hf : ((2*k).factorial : ℝ) ≠ 0 := by positivity
  have h₁ : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h₂ : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp [hf, h₁, h₂]
  linear_combination ((2 : ℝ)*(k+1)) * h

/-- Every normalized even moment has the exact gamma coefficient. -/
theorem axialMoment_even_factorial (k : ℕ) :
    evenCoefficient n k =
      Real.Gamma ((n : ℝ)/2) /
        (4^k * (k.factorial : ℝ) * Real.Gamma ((n : ℝ)/2+k)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (NeZero.pos n)
  induction k with
  | zero =>
    simp [evenCoefficient, (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ)/2)).ne']
  | succ k ih =>
    have h := evenCoefficient_rec n k
    rw [ih] at h
    have hg : 0 < (n : ℝ)/2+k := by positivity
    have hG : Real.Gamma ((n : ℝ)/2+k) ≠ 0 := (Real.Gamma_pos_of_pos hg).ne'
    have hpos : 4 * ((k : ℝ)+1) * ((n : ℝ)/2+k) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    rw [h, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      show (n : ℝ)/2 + ((k+1 : ℕ):ℝ) = ((n : ℝ)/2+k)+1 by push_cast; ring,
      Real.Gamma_add_one hg.ne']
    field_simp [hG, hg.ne']
    <;> ring

private theorem bessel_even_term (k : ℕ) (t : ℝ) :
    axialMoment n (2*k) * (t^(2*k) / ((2*k).factorial : ℝ)) =
      Real.Gamma ((n : ℝ)/2) * ((t^2/4)^k /
        ((k.factorial : ℝ) * Real.Gamma ((n : ℝ)/2+k))) := by
  have he := axialMoment_even_factorial n k
  rw [show axialMoment n (2*k) * (t^(2*k) / ((2*k).factorial : ℝ)) =
      evenCoefficient n k * t^(2*k) by unfold evenCoefficient; ring,
    he, pow_mul, div_pow]
  ring

private theorem bessel_odd_derivative_term (k : ℕ) (t : ℝ) :
    axialMoment n (1+(2*k+1)) * (t^(2*k+1) / ((2*k+1).factorial : ℝ)) =
      (t/2) * Real.Gamma ((n : ℝ)/2) * ((t^2/4)^k /
        ((k.factorial : ℝ) * Real.Gamma ((n : ℝ)/2+k+1))) := by
  have he := axialMoment_even_factorial n (k+1)
  rw [show 1+(2*k+1) = 2*(k+1) by omega]
  have heq : axialMoment n (2*(k+1)) * (t^(2*k+1) / ((2*k+1).factorial : ℝ)) =
      ((2*k+2 : ℕ) : ℝ) * evenCoefficient n (k+1) * t^(2*k+1) := by
    unfold evenCoefficient
    rw [show 2*(k+1) = (2*k+1)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hn : ((2*k+1+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : ((2*k+1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn, hf]
    <;> ring
  rw [heq, he, pow_succ, pow_mul, pow_succ, div_pow, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, show (n : ℝ)/2 + ((k+1 : ℕ):ℝ) = (n : ℝ)/2+k+1 by push_cast; ring]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hG : Real.Gamma ((n : ℝ)/2+k+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hf, hG]
  push_cast
  ring

theorem partition_bessel_series (hn : 2 ≤ n) (t : ℝ) :
    partition n t = Real.Gamma ((n : ℝ)/2) *
       ∑' k : ℕ, (t^2/4)^k / ((k.factorial : ℝ) * Real.Gamma ((n : ℝ)/2+k)) := by
  have h := moment_exp_hasSum n 0 t
  simp only [Nat.zero_add, pow_zero, one_mul] at h
  change HasSum _ (partition n t) at h
  have he := h.summable.comp_injective (f := fun k : ℕ => 2*k) (by intro a b hab; omega)
  have ho := h.summable.comp_injective (f := fun k : ℕ => 2*k+1) (by intro a b hab; omega)
  rw [← h.tsum_eq, ← tsum_even_add_odd he ho]
  simp only [axialMoment_odd n hn, zero_mul, tsum_zero, add_zero, bessel_even_term, tsum_mul_left]

theorem partition_derivative_bessel_series (hn : 2 ≤ n) (t : ℝ) :
    deriv (partition n) t = (t/2) * Real.Gamma ((n : ℝ)/2) *
       ∑' k : ℕ, (t^2/4)^k / ((k.factorial : ℝ) * Real.Gamma ((n : ℝ)/2+k+1)) := by
  have h := moment_exp_hasSum n 1 t
  simp only [pow_one] at h
  rw [← iteratedDeriv_one, partition,
    iteratedDeriv_mgf (by
      -- The compact sphere guarantees integrable exponential moments.
      have hC := continuous_projection n (axis n)
      have hU : integrableExpSet (projection n (axis n)) (uniformSphere n) = univ := by
        ext r
        simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (Real.continuous_exp.comp (continuous_const.mul hC)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hU, interior_univ]
      trivial) 1]
  simp only [pow_one]
  rw [← h.tsum_eq]
  have he := h.summable.comp_injective (f := fun k : ℕ => 2*k) (by intro a b hab; omega)
  have ho := h.summable.comp_injective (f := fun k : ℕ => 2*k+1) (by intro a b hab; omega)
  rw [← tsum_even_add_odd he ho]
  have hodd (k : ℕ) : axialMoment n (1+2*k) = 0 := by
    rw [Nat.add_comm, axialMoment_odd n hn]
  simp only [hodd, zero_mul, tsum_zero, zero_add, bessel_odd_derivative_term, tsum_mul_left]

/-- Canonical Bessel normalization of the probability-relative partition
function, in ambient dimension n≥2. -/
theorem partition_eq_modifiedBesselI (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    modifiedBesselIReal ((n : ℝ)/2-1) t =
      (t/2)^((n : ℝ)/2-1) / Real.Gamma ((n : ℝ)/2) * partition n t := by
  rw [partition_bessel_series n hn, modifiedBesselIReal]
  have he (k : ℕ) : (n : ℝ)/2-1+k+1 = (n : ℝ)/2+k := by ring
  simp_rw [he]
  have hg : Real.Gamma ((n : ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hg]

/-- The mean resultant length is exactly the standard consecutive modified
Bessel ratio, with no restriction on the integer dimension n≥2. -/
theorem resultant_eq_modifiedBesselI_ratio (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    resultant n t = modifiedBesselIReal ((n : ℝ)/2) t /
      modifiedBesselIReal ((n : ℝ)/2-1) t := by
  rw [resultant_eq_partition_deriv, partition_eq_modifiedBesselI n hn ht,
    partition_derivative_bessel_series n hn, modifiedBesselIReal]
  have hp : t/2 > 0 := by positivity
  have hpow : (t/2)^((n : ℝ)/2-1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hG : Real.Gamma ((n : ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hZ := (partition_pos n t).ne'
  rw [show (n : ℝ)/2 = ((n : ℝ)/2-1)+1 by ring, Real.rpow_add hp, Real.rpow_one]
  have he (k : ℕ) : (n : ℝ)/2-1+1+k+1 = (n : ℝ)/2+k+1 := by ring
  simp_rw [he]
  field_simp [hpow, hG, hZ]

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => Metric.sphere (0 : E) 1

private theorem uniform_moment_direction (A : E) (k : ℕ) :
    (∫ x : S, projection n A x ^ k ∂uniformSphere n) =
      ‖A‖^k * axialMoment n k := by
  have hn : ‖A‖ = ‖‖A‖ • axis n‖ := by simp [norm_smul]
  let U := (ℝ ∙ (A - ‖A‖ • axis n))ᗮ.reflection
  have hU : U A = ‖A‖ • axis n := Submodule.reflection_sub hn
  have hmap := map_uniformSphere n U
  have heq : (∫ x : S, projection n (U A) x ^ k ∂uniformSphere n) =
      ∫ x : S, projection n A x ^ k ∂uniformSphere n := by
    calc
      _ = ∫ x : S, projection n (U A) x ^ k ∂(uniformSphere n).map (sphereMap n U) := by rw [hmap]
      _ = ∫ x : S, projection n (U A) (sphereMap n U x) ^ k ∂uniformSphere n :=
        integral_map (continuous_sphereMap n U).measurable.aemeasurable
          (show AEStronglyMeasurable (fun x : S => projection n (U A) x ^ k) _ from
            ((continuous_projection n (U A)).pow k).aestronglyMeasurable)
      _ = _ := by simp only [projection, sphereMap, U.inner_map_map]
  rw [hU] at heq
  rw [← heq]
  have h : (fun x : S => projection n (‖A‖ • axis n) x ^ k) =
      fun x => ‖A‖^k * projection n (axis n) x ^ k := by
    funext x
    simp [projection, real_inner_smul_left, mul_pow]
  rw [h, integral_const_mul, axialMoment]

/-- Uniform endpoint, with all linear statistics centered and isotropic
covariance exactly the Euclidean inner product divided by dimension. -/
theorem mean_variance_zero (hn : 2 ≤ n) (A : E) :
    (∫ x : S, projection n A x ∂vmf n 0) = 0 ∧
    Var[projection n A; vmf n 0] = ‖A‖^2 / n := by
  rw [vmf_zero]
  have h1 := uniform_moment_direction n A 1
  rw [axialMoment_one n hn, mul_zero] at h1
  simp only [pow_one] at h1
  refine ⟨h1, ?_⟩
  have h2 := axialMoment_recurrence n 0
  simp only [Nat.cast_zero, zero_add, axialMoment_zero, mul_one] at h2
  have h2' : axialMoment n 2 = 1 / (n : ℝ) :=
    (eq_div_iff (show (n : ℝ) ≠ 0 by positivity)).2 (by linarith [h2])
  have hLp : MemLp (projection n A) 2 (uniformSphere n) :=
    (continuous_projection n A).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [variance_eq_sub hLp, h1, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  change (∫ x : S, projection n A x ^ 2 ∂uniformSphere n) = _
  rw [uniform_moment_direction, h2']
  ring

theorem covariance_zero (hn : 2 ≤ n) (A B : E) :
    cov[projection n A, projection n B; vmf n 0] = inner ℝ A B / n := by
  let μ := vmf n 0
  have hA : MemLp (projection n A) 2 μ :=
    (continuous_projection n A).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : MemLp (projection n B) 2 μ :=
    (continuous_projection n B).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : projection n (A+B) = projection n A + projection n B := by
    funext x
    simp [projection, inner_add_left, Pi.add_apply]
  have h := variance_add hA hB
  rw [← hsum] at h
  change Var[projection n (A+B); vmf n 0] =
    Var[projection n A; vmf n 0] + 2 * cov[projection n A, projection n B; vmf n 0] +
      Var[projection n B; vmf n 0] at h
  rw [(mean_variance_zero n hn (A+B)).2, (mean_variance_zero n hn A).2,
    (mean_variance_zero n hn B).2, norm_add_sq_real] at h
  linear_combination (-1/2 : ℝ) * h

/-- The canonical all-dimensional vMF mean and entire covariance matrix,
as a bilinear form. Kitagawa–Rowley Proposition 2.1, Eqs. (7)–(10). -/
theorem mean_covariance_bessel (hn : 2 ≤ n) (V A B : E) (hV : ‖V‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    let R := modifiedBesselIReal ((n : ℝ)/2) t /
      modifiedBesselIReal ((n : ℝ)/2-1) t
    (∫ x : S, projection n A x ∂vmf n (t • V)) = R * inner ℝ V A ∧
    cov[projection n A, projection n B; vmf n (t • V)] =
      R/t * inner ℝ A B +
        (1 - (n : ℝ)*R/t - R^2) * inner ℝ V A * inner ℝ V B := by
  dsimp only
  rw [← resultant_eq_modifiedBesselI_ratio n hn ht]
  refine ⟨(mean_variance n V A hV ht).1, ?_⟩
  rw [covariance n V A B hV ht]
  have h := resultant_riccati n V hV ht
  have h' : deriv (resultant n) t = 1 - ((n : ℝ)-1)*resultant n t/t - resultant n t^2 := by
    linarith
  rw [h']
  ring

/-- Surface area of the Euclidean unit sphere. -/
theorem sphere_area_real :
    ((volume : Measure E).toSphere).real univ =
      2 * Real.pi ^ ((n : ℝ)/2) / Real.Gamma ((n : ℝ)/2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (NeZero.pos n)
  have hg : 0 < (n : ℝ)/2 := by positivity
  rw [Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt Real.pi)^n / Real.Gamma ((n : ℝ)/2+1))]
  rw [Real.Gamma_add_one hg.ne', Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_nonneg, show (1/2 : ℝ)*n = (n : ℝ)/2 by ring]
  field_simp [(Real.Gamma_pos_of_pos hg).ne', hn.ne']
  <;> ring

/-- The canonical normalizer with respect to ordinary surface area rather
than probability-normalized sphere measure. This is the reciprocal of
the standard vMF density constant. -/
theorem surface_partition_eq_modifiedBesselI (hn : 2 ≤ n) (V : E) (hV : ‖V‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : S, Real.exp (t * projection n V x) ∂(volume : Measure E).toSphere) =
      (2 * Real.pi) ^ ((n : ℝ)/2) / t ^ ((n : ℝ)/2-1) *
        modifiedBesselIReal ((n : ℝ)/2-1) t := by
  let σ := (volume : Measure E).toSphere
  have hσ : σ univ ≠ 0 := fun h => (volume : Measure E).toSphere_ne_zero
    (Measure.measure_univ_eq_zero.mp h)
  have hσf : σ univ ≠ ⊤ := measure_ne_top _ _
  have hs : σ = (σ univ) • uniformSphere n := by
    rw [uniformSphere, smul_smul, ENNReal.mul_inv_cancel hσ hσf, one_smul]
  have hrad : (∫ x : S, Real.exp (t * projection n V x) ∂uniformSphere n) =
      partition n t := by
    have he : (fun x : S => Real.exp (t * projection n V x)) =
        fun x => Real.exp (projection n (t • V) x) := by funext x; simp [projection, real_inner_smul_left]
    rw [he, radial_partition, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le, hV, mul_one]
  rw [show (volume : Measure E).toSphere = σ from rfl, hs, integral_smul_measure, hrad,
    smul_eq_mul, ← Measure.real, sphere_area_real n,
    partition_eq_modifiedBesselI n hn ht]
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) Real.pi_nonneg,
    Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2)]
  have hν : (2 : ℝ)^((n : ℝ)/2) = 2 * 2^((n : ℝ)/2-1) := by
    rw [show (n : ℝ)/2 = 1+((n : ℝ)/2-1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hν]
  have ht' : t ^ ((n : ℝ)/2-1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have h2 : (2 : ℝ)^((n : ℝ)/2-1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hg : Real.Gamma ((n : ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [ht', h2, hg]
  <;> ring

end
end TruthMines.Core.Probability.VonMisesFisher

