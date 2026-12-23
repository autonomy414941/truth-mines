module

public import Mathlib.MeasureTheory.Integral.Gamma
public import TruthMines.Core.Analysis.FluidKinetic.Maxwellian

/-!
# Mass, mean velocity and temperature

The hydrodynamic fields of a velocity density, and their values on Maxwellians. With them the
characterization of Maxwellians by detailed balance becomes an equivalence with no free parameters:
in dimension at least two, an integrable nonnegative density of positive mass is in detailed balance if
and only if it equals almost everywhere the Maxwellian with its own mass, mean velocity and
temperature.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Sections II.7 and II.8.
* C. Villani, *A review of mathematical topics in collisional kinetic theory*, Section 1.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace

namespace TruthMines.Core.Analysis.FluidKinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mass of a velocity density. -/
def mass (f : E → ℝ) : ℝ := ∫ v, f v

/-- The mean velocity of a velocity density. -/
def meanVelocity (f : E → ℝ) : E := (mass f)⁻¹ • ∫ v, f v • v

/-- The temperature of a velocity density: its mean squared deviation per degree of freedom. -/
def temperature (f : E → ℝ) : ℝ :=
  (finrank ℝ E * mass f)⁻¹ * ∫ v, f v * ‖v - meanVelocity f‖ ^ 2

/-! ### Gaussian moments -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Polynomial weights are absorbed by half of the Gaussian exponent. -/
theorem one_add_norm_pow_mul_exp_le {β : ℝ} (hβ : 0 < β) (u : E) (n : ℕ) (v : E) :
    (1 + ‖v‖) ^ n * Real.exp (-β * ‖v - u‖ ^ 2) ≤
      (n.factorial * Real.exp (1 + ‖u‖ + 1 / (2 * β))) * Real.exp (-(β / 2) * ‖v - u‖ ^ 2) := by
  have h1 : (1 + ‖v‖) ^ n ≤ n.factorial * Real.exp (1 + ‖v‖) := by
    have := Real.pow_div_factorial_le_exp (1 + ‖v‖) (by positivity) n
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : 1 + ‖v‖ ≤ 1 + ‖u‖ + 1 / (2 * β) + β / 2 * ‖v - u‖ ^ 2 := by
    have h3 : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa using norm_add_le (v - u) u
    have h4 : ‖v - u‖ ≤ 1 / (2 * β) + β / 2 * ‖v - u‖ ^ 2 := by
      have : 0 ≤ (β * ‖v - u‖ - 1) ^ 2 / (2 * β) := by positivity
      have e : (β * ‖v - u‖ - 1) ^ 2 / (2 * β) =
          1 / (2 * β) + β / 2 * ‖v - u‖ ^ 2 - ‖v - u‖ := by
        field_simp
        ring
      linarith
    linarith
  calc (1 + ‖v‖) ^ n * Real.exp (-β * ‖v - u‖ ^ 2)
      ≤ (n.factorial * Real.exp (1 + ‖u‖ + 1 / (2 * β) + β / 2 * ‖v - u‖ ^ 2)) *
          Real.exp (-β * ‖v - u‖ ^ 2) := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by
      rw [Real.exp_add, mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add]
      congr 3
      ring

/-- Gaussians have all polynomial moments. -/
theorem integrable_one_add_norm_pow_mul_exp {β : ℝ} (hβ : 0 < β) (u : E) (n : ℕ) :
    Integrable fun v : E => (1 + ‖v‖) ^ n * Real.exp (-β * ‖v - u‖ ^ 2) := by
  refine ((integrable_exp_neg_mul_norm_sub_sq (half_pos hβ) u).const_mul
    (n.factorial * Real.exp (1 + ‖u‖ + 1 / (2 * β)))).mono' (by fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_norm_pow_mul_exp_le hβ u n v

/-- Maxwellians have all polynomial moments. -/
theorem integrable_one_add_norm_pow_mul_maxwellian (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Integrable fun v : E => (1 + ‖v‖) ^ n * maxwellian ρ u T v := by
  refine ((integrable_one_add_norm_pow_mul_exp (β := (2 * T)⁻¹) (by positivity) u n).const_mul
    (ρ / (2 * Real.pi * T) ^ (finrank ℝ E / 2 : ℝ))).congr (ae_of_all _ fun v => ?_)
  simp only [maxwellian]
  rw [mul_left_comm]
  congr 3
  ring

/-- A density with an integrable polynomial moment is measurable. -/
theorem aestronglyMeasurable_of_moment {f : E → ℝ} {n : ℕ}
    (hf : Integrable fun v => (1 + ‖v‖) ^ n * f v) : AEStronglyMeasurable f volume := by
  have h : AEStronglyMeasurable (fun v : E => ((1 + ‖v‖) ^ n)⁻¹) volume := by
    have : Measurable fun v : E => ((1 + ‖v‖) ^ n)⁻¹ := by fun_prop
    exact this.aestronglyMeasurable
  refine (h.mul hf.aestronglyMeasurable).congr (ae_of_all _ fun v => ?_)
  have : (1 + ‖v‖) ^ n ≠ 0 := by positivity
  simp only [Pi.mul_apply]
  field_simp

/-- The second moment of a centred Gaussian. -/
theorem integral_norm_sq_mul_exp [Nontrivial E] {β : ℝ} (hβ : 0 < β) :
    ∫ v : E, Real.exp (-β * ‖v‖ ^ 2) * ‖v‖ ^ 2 =
      finrank ℝ E / (2 * β) * ∫ v : E, Real.exp (-β * ‖v‖ ^ 2) := by
  have hd : 0 < finrank ℝ E := finrank_pos
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  have hrad : ∀ k : ℕ, ∫ y in Ioi (0 : ℝ), y ^ (finrank ℝ E - 1) • (Real.exp (-β * y ^ 2) * y ^ k) =
      β ^ (-((finrank ℝ E : ℝ) + k) / 2) * (1 / 2) * Real.Gamma (((finrank ℝ E : ℝ) + k) / 2) := by
    intro k
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (finrank ℝ E : ℝ) + k - 1)
      two_pos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hβ
    rw [sub_add_cancel] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy : 0 < y := hy
    have e : (finrank ℝ E : ℝ) + k - 1 = ((finrank ℝ E - 1 + k : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ finrank ℝ E from hd)]
      ring
    simp only [smul_eq_mul]
    rw [e, Real.rpow_natCast, pow_add, Real.rpow_two]
    ring
  have h2 := integral_fun_norm_addHaar (volume : Measure E)
    fun y : ℝ => Real.exp (-β * y ^ 2) * y ^ 2
  have h0 := integral_fun_norm_addHaar (volume : Measure E)
    fun y : ℝ => Real.exp (-β * y ^ 2) * y ^ 0
  rw [hrad] at h2 h0
  simp only [pow_zero, mul_one, Nat.cast_zero, add_zero] at h0
  rw [h2, h0]
  have eG : ((finrank ℝ E : ℝ) + (2 : ℕ)) / 2 = (finrank ℝ E : ℝ) / 2 + 1 := by push_cast; ring
  have eβ : -((finrank ℝ E : ℝ) + (2 : ℕ)) / 2 = -(finrank ℝ E : ℝ) / 2 - 1 := by push_cast; ring
  rw [eG, eβ, Real.Gamma_add_one (by positivity), Real.rpow_sub_one hβ.ne']
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp

/-! ### The fields of a Maxwellian -/

theorem mass_maxwellian (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) : mass (maxwellian ρ u T) = ρ :=
  integral_maxwellian ρ u hT

theorem integral_maxwellian_smul (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) :
    ∫ v, maxwellian ρ u T v • v = ρ • u := by
  have hM := integrable_maxwellian ρ u hT
  have hMv : Integrable fun v => maxwellian ρ u T v • v := by
    refine (integrable_one_add_norm_pow_mul_maxwellian ρ u hT 1).norm.mono'
      ((continuous_maxwellian ρ u T).smul continuous_id).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [norm_smul, norm_mul, pow_one, mul_comm, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖v‖)]
    gcongr
    linarith
  have hodd : ∫ v, maxwellian ρ u T v • (v - u) = 0 := by
    have h1 : ∫ v, maxwellian ρ u T v • (v - u) = ∫ v, maxwellian ρ 0 T v • v := by
      rw [← integral_sub_right_eq_self (fun v => maxwellian ρ 0 T v • v) u]
      simp [maxwellian]
    have h2 : ∫ v : E, maxwellian ρ 0 T v • v = -∫ v : E, maxwellian ρ 0 T v • v := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]
      simp [maxwellian]
    rw [h1]
    have h3 : (2 : ℝ) • ∫ v : E, maxwellian ρ 0 T v • v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h2
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  simp_rw [smul_sub] at hodd
  rw [integral_sub hMv (hM.smul_const u), integral_smul_const, integral_maxwellian ρ u hT,
    sub_eq_zero] at hodd
  exact hodd

theorem meanVelocity_maxwellian {ρ : ℝ} (hρ : 0 < ρ) (u : E) {T : ℝ} (hT : 0 < T) :
    meanVelocity (maxwellian ρ u T) = u := by
  rw [meanVelocity, mass_maxwellian ρ u hT, integral_maxwellian_smul ρ u hT, smul_smul,
    inv_mul_cancel₀ hρ.ne', one_smul]

theorem temperature_maxwellian [Nontrivial E] {ρ : ℝ} (hρ : 0 < ρ) (u : E) {T : ℝ} (hT : 0 < T) :
    temperature (maxwellian ρ u T) = T := by
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have hβ : 0 < (2 * T)⁻¹ := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ v : E,
      maxwellian ρ u T v = c * Real.exp (-(2 * T)⁻¹ * ‖v - u‖ ^ 2) := by
    refine ⟨ρ / (2 * Real.pi * T) ^ (finrank ℝ E / 2 : ℝ), fun v => ?_⟩
    unfold maxwellian
    congr 2
    ring
  have hmass := integral_maxwellian ρ u hT
  have hvar : ∫ v, maxwellian ρ u T v * ‖v - u‖ ^ 2 = finrank ℝ E * ρ * T := by
    simp_rw [hc, integral_const_mul] at hmass
    simp_rw [hc, mul_assoc, integral_const_mul]
    rw [integral_sub_right_eq_self
      (fun v : E => Real.exp (-(2 * T)⁻¹ * ‖v‖ ^ 2) * ‖v‖ ^ 2) u, integral_norm_sq_mul_exp hβ]
    rw [integral_sub_right_eq_self (fun v : E => Real.exp (-(2 * T)⁻¹ * ‖v‖ ^ 2)) u] at hmass
    rw [mul_left_comm, hmass]
    field_simp
  rw [temperature, meanVelocity_maxwellian hρ u hT, mass_maxwellian ρ u hT, hvar]
  field_simp

/-! ### Detailed balance -/

theorem mass_congr {f g : E → ℝ} (h : f =ᵐ[volume] g) : mass f = mass g := integral_congr_ae h

theorem meanVelocity_congr {f g : E → ℝ} (h : f =ᵐ[volume] g) :
    meanVelocity f = meanVelocity g := by
  rw [meanVelocity, meanVelocity, mass_congr h]
  congr 1
  exact integral_congr_ae (h.mono fun v hv => by simp only [hv])

theorem temperature_congr {f g : E → ℝ} (h : f =ᵐ[volume] g) : temperature f = temperature g := by
  rw [temperature, temperature, mass_congr h, meanVelocity_congr h]
  congr 1
  exact integral_congr_ae (h.mono fun v hv => by simp only [hv])

/-- The Maxwellian with the mass, mean velocity and temperature of `f`. -/
def localMaxwellian (f : E → ℝ) : E → ℝ :=
  maxwellian (mass f) (meanVelocity f) (temperature f)

/-- A property of almost every velocity holds for both particles of almost every collision. -/
theorem ae_collision_of_ae {P : E → Prop} (h : ∀ᵐ v : E, P v) :
    ∀ᵐ x ∂collisionMeasure E, P x.1.1 ∧ P x.1.2 := by
  have hp : ∀ᵐ p : E × E, P p.1 ∧ P p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  exact Measure.quasiMeasurePreserving_fst.ae hp

/-- A property of almost every velocity holds for both outgoing particles of almost every
collision. -/
theorem ae_scatter_of_ae {P : E → Prop} (h : ∀ᵐ v : E, P v) :
    ∀ᵐ x ∂collisionMeasure E, P (scatter x).1.1 ∧ P (scatter x).1.2 :=
  measurePreserving_scatter.quasiMeasurePreserving.ae (ae_collision_of_ae h)

/-- **Detailed balance and Maxwellians.** In dimension at least two, an integrable nonnegative
density of positive mass satisfies `f(v') f(w') = f(v) f(w)` for almost every collision if and only
if it is almost everywhere the Maxwellian with its own mass, mean velocity and temperature. -/
theorem ae_detailedBalance_iff (hd : 2 ≤ finrank ℝ E) {f : E → ℝ} (hf : Integrable f)
    (h0 : 0 ≤ᵐ[volume] f) (hpos : 0 < mass f) :
    (∀ᵐ x ∂collisionMeasure E,
      f (scatter x).1.1 * f (scatter x).1.2 = f x.1.1 * f x.1.2) ↔
        f =ᵐ[volume] localMaxwellian f := by
  constructor
  · intro h
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨u, T, hT, hfM⟩ := exists_ae_eq_maxwellian hd hf h0 hpos h
    have hu := (meanVelocity_congr hfM).trans (meanVelocity_maxwellian hpos u hT)
    have hθ := (temperature_congr hfM).trans (temperature_maxwellian hpos u hT)
    rw [localMaxwellian, hu, hθ]
    exact hfM
  · intro h
    filter_upwards [ae_collision_of_ae h, ae_scatter_of_ae h] with x hx hx'
    rw [hx.1, hx.2, hx'.1, hx'.2]
    exact maxwellian_collide _ _ _ (norm_apse x) x.1

end TruthMines.Core.Analysis.FluidKinetic
