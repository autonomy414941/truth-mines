module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.AdicTamagawaVolume
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.DifferentialScaling
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal

/-!
# Fractional differential ideals in the elliptic adelic volume

The finite part in the elliptic form of Conrad's (6.3) is the absolute norm of a
fractional ideal, not just an abstract product of positive numbers.
At each place its exponent is the valuation of the factor expressing
the minimal differential in terms of the differential of the given
equation. No integral global equation or globally minimal equation
is required. The construction uses the local invariant differential
transformation in Tate, §§2–3, without adding a competing minimal
discriminant design. The construction uses local minimal equations and
smooth-reduction indices, not a schematic Néron model.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Classical ENNReal BigOperators RestrictedProduct

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The existing minimalizing choice with the residue-prime parameter inferred from the place. -/
def gaugeMinimalizingChangeAtFinPlace (z : FinPlace K) : VariableChange (Place.fin z).Completion :=
  letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let v : PPlace K z.resPrime.val := ⟨z, rfl⟩
  (gaugeMinimalizingChangeAt v W).val

/-- The idèle of coefficients for the chosen local minimal equations,
with unit archimedean components. -/
def differentialIdele : Idele K := by
  let u (v : Place K) : v.Completionˣ :=
    match v with
    | .inf _ => 1
    | .fin z => (gaugeMinimalizingChangeAtFinPlace W z).u
  refine ⟨u, Place.eventually_iff_fin.mpr ?_⟩
  filter_upwards [integralGoodModelAt_eventually W] with z hz
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let v : PPlace K z.resPrime.val := ⟨z, rfl⟩
  have hC : gaugeMinimalizingChangeAtFinPlace W z = 1 :=
    gaugeMinimalizingChangeAt_val_eq_one_of_isMinimal v W
      (completionGoodReduction_of_smallCoeffs v W hz).toIsMinimal
  change (gaugeMinimalizingChangeAtFinPlace W z).u ∈ (Place.fin z).subgroup
  rw [hC]
  exact (Place.fin z).subgroup.one_mem

/-- The fractional ideal generated locally by the minimalizing scales:
its product with the supplied invariant differential is the lattice
of minimal local differentials. -/
def minimalDifferentialIdeal : (FracIdeal K)ˣ := Idele.ideal (differentialIdele W)

private theorem minimalDifferentialIdeal_count_chosen (z : FinPlace K) :
    FractionalIdeal.count K z (minimalDifferentialIdeal W).val =
      z.ord (gaugeMinimalizingChangeAtFinPlace W z).u := Idele.count_ideal _ z

private theorem minimalizingChange_ord_eq {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (C D : MinimalizingHeightChangeAtPPlace v W) : v.val.ord C.val.u = v.val.ord D.val.u := by
  have h := congrArg ENNReal.toReal (finiteDifferentialScale_independent v W C D)
  simp only [finiteDifferentialScale, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (norm_nonneg _)] at h
  have hNorm : ‖C.val.u.val‖ = ‖D.val.u.val‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) v.val.deg_pos.ne').mp (inv_injective h)
  exact (v.val.ord_eq_iff _ _).mpr (hNorm.trans (v.val.norm_eq D.val.u))

/-- At every finite place the exponent of the differential ideal is the
order of the scale of any minimalizing change, independent of all choices. -/
theorem minimalDifferentialIdeal_count_of_minimalizingChange {p : ℕ} [Fact p.Prime]
    (v : PPlace K p) (C : MinimalizingHeightChangeAtPPlace v W) :
    FractionalIdeal.count K v.val (minimalDifferentialIdeal W).val = v.val.ord C.val.u := by
  obtain ⟨z, hz⟩ := v
  subst p
  rw [minimalDifferentialIdeal_count_chosen]
  exact minimalizingChange_ord_eq W ⟨z, rfl⟩ (gaugeMinimalizingChangeAt ⟨z, rfl⟩ W) C

private theorem finiteScale_is_idealRadius (z : FinPlace K) :
    finiteGaugeScale W z =
      ENNReal.ofReal ((z.radius (minimalDifferentialIdeal W).val)⁻¹ ^ z.deg) := by
  have hR : z.radius (minimalDifferentialIdeal W).val = ‖(gaugeMinimalizingChangeAtFinPlace W z).u.val‖ := by
    rw [FinPlace.radius_eq _ (minimalDifferentialIdeal W).ne_zero, FinPlace.norm_eq,
      minimalDifferentialIdeal_count_chosen]
  change (ENNReal.ofReal ‖(gaugeMinimalizingChangeAtFinPlace W z).u.val‖ ^ z.deg)⁻¹ = _
  rw [hR, ← ENNReal.ofReal_pow (norm_nonneg _) _, ← ENNReal.ofReal_inv_of_pos
    (pow_pos (norm_pos_iff.mpr (gaugeMinimalizingChangeAtFinPlace W z).u.ne_zero) _), inv_pow]

/-- The finite differential correction in the adelic volume is the
usual absolute norm of the (possibly nonprincipal) fractional ideal. -/
theorem finprod_finiteGaugeScale_eq_absNorm :
    (∏ᶠ z : FinPlace K, finiteGaugeScale W z) =
      ENNReal.ofReal (FractionalIdeal.absNorm (minimalDifferentialIdeal W).val : ℝ) := by
  let I := (minimalDifferentialIdeal W).val
  let f (z : FinPlace K) := (z.radius I)⁻¹ ^ z.deg
  have hf : Function.HasFiniteMulSupport f := by
    apply eventually_cofinite.mp
    filter_upwards [FinPlace.eventually_radius (minimalDifferentialIdeal W).ne_zero] with v hv
    simp [f, I, hv]
  have hle : Function.mulSupport (finiteGaugeScale W) ⊆ ↑hf.toFinset := by
    intro v hv
    apply hf.mem_toFinset.mpr
    intro h₁
    apply hv
    rw [finiteScale_is_idealRadius W v]
    change ENNReal.ofReal (f v) = 1
    rw [h₁, ENNReal.ofReal_one]
  rw [FinPlace.absNorm_eq_finprod (minimalDifferentialIdeal W).ne_zero,
    finprod_eq_prod_of_mulSupport_subset _ hle, finprod_eq_prod f hf,
    ENNReal.ofReal_prod_of_nonneg (fun v _ ↦ pow_nonneg (inv_nonneg.mpr (v.radius_nonneg I)) _)]
  exact Finset.prod_congr rfl (fun v _ ↦ finiteScale_is_idealRadius W v)

/-- The minimal-Weierstrass form of Conrad's (6.3): the actual adelic
volume with smooth-reduction Tamagawa indices and the absolute norm
of the fractional differential ideal, for any global equation. -/
theorem adelicTamagawaVolume_eq_differentialIdealNorm {L : Type} [Field L] [NumberField L]
    (V : WeierstrassCurve L) [V.IsElliptic] :
    adelicTamagawaMeasure V univ =
      adelicDiscriminantFactor L *
        ((∏ v : InfinitePlace L, infiniteLocalGauge V v univ) *
          ((numberFieldGlobalTamagawa V : ℝ≥0∞) *
            ENNReal.ofReal (FractionalIdeal.absNorm (minimalDifferentialIdeal V).val : ℝ))) := by
  rw [adelicTamagawaVolume_eq_tamagawaProduct, finprod_finiteGaugeScale_eq_absNorm]

private theorem differentialIdeal_count_change (A : VariableChange K) (z : FinPlace K) :
    FractionalIdeal.count K z (minimalDifferentialIdeal (A • W)).val +
        z.ord (Units.map (algebraMap K (Place.fin z).Completion) A.u) =
      FractionalIdeal.count K z (minimalDifferentialIdeal W).val := by
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let v : PPlace K z.resPrime.val := ⟨z, rfl⟩
  let F := v.place.Completion
  let D := gaugeMinimalizingChangeAt v (A • W)
  let B : VariableChange v.place.Completion := A.map (algebraMap K F)
  have hV : B • W.baseChange F = (A • W).baseChange F :=
    W.map_variableChange A (algebraMap K F)
  have hEq : (D.val * B) • W.baseChange F = D.val • (A • W).baseChange F := by
    rw [mul_smul, hV]
  let E : MinimalizingHeightChangeAtPPlace v W := ⟨D.val * B, hEq.symm ▸ D.property⟩
  rw [minimalDifferentialIdeal_count_of_minimalizingChange (A • W) v D,
    minimalDifferentialIdeal_count_of_minimalizingChange W v E]
  exact (z.ord_mul D.val.u B.u).symm

/-- The ideal of minimal invariant differentials changes by the inverse
principal factor when the supplied Weierstrass differential is changed. -/
theorem minimalDifferentialIdeal_mul_principal_variableChange (A : VariableChange K) :
    minimalDifferentialIdeal (A • W) * toPrincipalIdeal (𝓞 K) K A.u =
      minimalDifferentialIdeal W := by
  apply Idele.ideal_ext
  intro z
  rw [Units.val_mul, FractionalIdeal.count_mul K z (minimalDifferentialIdeal (A • W)).ne_zero
    ((toPrincipalIdeal (𝓞 K) K) A.u).ne_zero,
    ← Idele.ideal_diag, Idele.count_ideal]
  exact differentialIdeal_count_change W A z

/-- The finite local scalar of a changed equation is the original scalar
times the normalized local modulus of its scaling coefficient. This is
the radius form of the transformation law of the differential ideal. -/
theorem finiteGaugeScale_variableChange (A : VariableChange K) (z : FinPlace K) :
    finiteGaugeScale (A • W) z = differentialModulus A.u (.fin z) * finiteGaugeScale W z := by
  let I := minimalDifferentialIdeal W
  let J := minimalDifferentialIdeal (A • W)
  have hJ : J * toPrincipalIdeal (𝓞 K) K A.u = I :=
    minimalDifferentialIdeal_mul_principal_variableChange W A
  have hR := congrArg (fun D : (FracIdeal K)ˣ => z.radius D.val) hJ
  rw [Units.val_mul, map_mul, coe_toPrincipalIdeal, FinPlace.radius_span] at hR
  let b := z.abv (A.u : K)
  have hb : 0 < b := z.abv.pos A.u.ne_zero
  have hmul : b * (z.radius I.val)⁻¹ = (z.radius J.val)⁻¹ := by
    rw [← hR, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  rw [finiteScale_is_idealRadius, finiteScale_is_idealRadius, differentialModulus,
    Place.abv_fin, Place.deg_fin, ← ENNReal.ofReal_mul (pow_nonneg hb.le _), ← mul_pow]
  exact congrArg (fun x : ℝ => ENNReal.ofReal (x ^ z.deg)) hmul.symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
