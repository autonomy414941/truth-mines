module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.ProductGauge

/-!
# Global independence of the scalar multiplying the invariant differential

The scalar effect at each completion is the normalized absolute value
with its local-degree exponent, including exponent two at complex places.
The local probabilities do not change, and the product of the local
moduli is one. This compares all nonzero scalar multiples of the fixed
Weierstrass invariant differential on the same point group.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith
open scoped Classical ENNReal BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

variable {K : Type*} [Field K] [NumberField K]

/-- The classical normalized local modulus of the given global scalar. -/
def differentialModulus (a : Kˣ) (v : Place K) : ℝ≥0∞ :=
  ENNReal.ofReal (v.abv (a : K) ^ v.deg)

theorem differentialModulus_pos_finite (a : Kˣ) (v : Place K) :
    0 < differentialModulus a v ∧ differentialModulus a v < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (pow_pos (v.abv.pos a.ne_zero) _), ENNReal.ofReal_lt_top⟩

theorem differentialModulus_finiteSupport (a : Kˣ) :
    Function.HasFiniteMulSupport (differentialModulus a) := by
  refine (Place.hasFiniteMulSupport a.ne_zero).subset ?_
  intro v hv hq
  exact hv (by simp [differentialModulus, show v.abv (a : K) = 1 from hq])

/-- The product formula with exactly the same exponents as every local
differential normalization. -/
theorem finprod_differentialModulus (a : Kˣ) : ∏ᶠ v : Place K, differentialModulus a v = 1 := by
  let r (v : Place K) := v.abv (a : K) ^ v.deg
  have ha := Place.hasFiniteMulSupport a.ne_zero
  let hs := ha.toFinset
  have hr : Function.mulSupport r ⊆ hs := by
    intro x hx
    apply ha.mem_toFinset.mpr
    intro h1
    exact hx (by simp [r, show x.abv (a : K) = 1 from h1])
  have hd : Function.mulSupport (differentialModulus a) ⊆ hs := by
    intro x hx
    apply ha.mem_toFinset.mpr
    intro h1
    exact hx (by simp [differentialModulus, show x.abv (a : K) = 1 from h1])
  have H (s : Finset (Place K)) :
      ∏ v ∈ s, ENNReal.ofReal (r v) = ENNReal.ofReal (∏ v ∈ s, r v) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, ih]
      exact (ENNReal.ofReal_mul (show 0 ≤ r x from pow_nonneg (x.abv.nonneg (a : K)) _)).symm
  unfold differentialModulus at hd ⊢
  rw [finprod_eq_prod_of_mulSupport_subset _ hd]
  change ∏ v ∈ hs, ENNReal.ofReal (r v) = 1
  rw [H, ← finprod_eq_prod_of_mulSupport_subset _ hr]
  exact (congrArg ENNReal.ofReal (Place.finprod_abv_pow_deg a.ne_zero)).trans ENNReal.ofReal_one

variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- The local gauge for the scalar multiple of the fixed differential. -/
def scaledDifferentialLocalFactor (a : Kˣ) (v : Place K) :
    Measure (NativeCompletionPoint W v) :=
  differentialModulus a v • adelicLocalFactor W v

theorem scaledDifferentialLocalFactor_univ (a : Kˣ) (v : Place K) :
    scaledDifferentialLocalFactor W a v univ = differentialModulus a v * adelicLocalMass W v := by
  rw [scaledDifferentialLocalFactor, Measure.smul_apply, smul_eq_mul, adelicLocalMass]

theorem scaledDifferentialLocalMass_finiteSupport (a : Kˣ) :
    Function.HasFiniteMulSupport (fun v ↦ scaledDifferentialLocalFactor W a v univ) := by
  have h₁ := eventually_cofinite.mpr (differentialModulus_finiteSupport a)
  have h₂ := eventually_cofinite.mpr (adelicLocalMass_finiteSupport W)
  apply eventually_cofinite.mp
  filter_upwards [h₁,h₂] with v hv hw
  change differentialModulus a v = 1 at hv
  change adelicLocalMass W v = 1 at hw
  rw [scaledDifferentialLocalFactor_univ W, hv, hw, mul_one]

/-- The scale factor is removed again by local probability normalization. -/
theorem scaledDifferentialNormalize (a : Kˣ) (v : Place K) :
    (scaledDifferentialLocalFactor W a v univ)⁻¹ • scaledDifferentialLocalFactor W a v =
      adelicLocalProbability W v := by
  let d := differentialModulus a v
  let m := adelicLocalMass W v
  have hd := differentialModulus_pos_finite a v
  have hm := adelicLocalMass_pos_finite W v
  have h : (d*m)⁻¹ * d = m⁻¹ := by
    calc
      (d*m)⁻¹ * d = ((d*m)⁻¹ * d) * (m*m⁻¹) := by
        rw [ENNReal.mul_inv_cancel hm.1.ne' hm.2.ne, mul_one]
      _ = ((d*m)⁻¹ * (d*m)) * m⁻¹ := by ac_rfl
      _ = m⁻¹ := by
        rw [ENNReal.inv_mul_cancel (mul_ne_zero hd.1.ne' hm.1.ne')
          (ENNReal.mul_ne_top hd.2.ne hm.2.ne), one_mul]
  rw [scaledDifferentialLocalFactor_univ, scaledDifferentialLocalFactor, smul_smul,
    adelicLocalProbability, h]

/-- Construct the adelic measure using the scaled genuine local factors,
not the equality with the unscaled product. -/
def scaledDifferentialAdelicMeasure (a : Kˣ) : Measure (NativeAdelicPoint W) :=
  adelicDiscriminantFactor K •
    ((∏ᶠ v : Place K, scaledDifferentialLocalFactor W a v univ) •
      Measure.infinitePi (fun v ↦ (scaledDifferentialLocalFactor W a v univ)⁻¹ •
        scaledDifferentialLocalFactor W a v))

/-- Conrad's differential-independence assertion on the fixed curve:
the correctly scaled local factors give the same adelic measure for
every nonzero global multiple of the differential. -/
theorem scaledDifferentialAdelicMeasure_eq (a : Kˣ) :
    scaledDifferentialAdelicMeasure W a = adelicTamagawaMeasure W := by
  have hprod : (∏ᶠ v : Place K, scaledDifferentialLocalFactor W a v univ) =
      ∏ᶠ v : Place K, adelicLocalMass W v := by
    calc
      _ = ∏ᶠ v : Place K, differentialModulus a v * adelicLocalMass W v :=
        finprod_congr (scaledDifferentialLocalFactor_univ W a)
      _ = _ := by
        rw [finprod_mul_distrib (differentialModulus_finiteSupport a) (adelicLocalMass_finiteSupport W),
          finprod_differentialModulus, one_mul]
  unfold scaledDifferentialAdelicMeasure adelicTamagawaMeasure adelicRawGauge
  rw [hprod, funext (scaledDifferentialNormalize W a)]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
