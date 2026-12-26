module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Weight
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.TraceWords

/-! # Signed traces in centered torus coordinates

The actual centered derivatives give the flat torus Laplacian and the
same mixed trace contraction as the Lie algebra frame. No radial
identity is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

/-- Restriction of a continuous function to the actual diagonal subgroup. -/
abbrev torusRestrict (N : ℕ) : C(SUN N,ℂ) →ₐ[ℂ] C(Torus N,ℂ) :=
  ContinuousMap.compRightAlgHom ℂ ℂ ⟨Subtype.val,continuous_subtype_val⟩

@[simp] theorem torusRestrict_apply (f : C(SUN N,ℂ)) (t : Torus N) :
    torusRestrict N f t = f t.val := rfl

theorem torusRestrict_star (f : C(SUN N,ℂ)) :
    torusRestrict N (star f) = star (torusRestrict N f) := rfl

/-- The coordinate character raised to an integer power. -/
abbrev coordPower (i : Fin N) (m : ℤ) : C(Torus N,ℂ) :=
  torusMonomial (Pi.single i m)

@[simp] theorem coordPower_apply (i : Fin N) (m : ℤ) (t : Torus N) :
    coordPower i m t = coord t i ^ m := by
  change (∏ j, coord t j ^ ((Pi.single i m : Fin N → ℤ) j)) = _
  have hh (j : Fin N) : coord t j ^ ((Pi.single i m : Fin N → ℤ) j) =
      if j=i then coord t i ^ m else 1 := by
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  simp_rw [hh]
  simp

private theorem frequency_single (i a : Fin N) (m : ℤ) :
    frequency (Pi.single i m) a = (m : ℝ) * angleDirection a i := by
  simp only [frequency, Pi.single_apply, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
  simp

/-- The restriction of a trace power is the genuine power sum of the
diagonal coordinates. -/
theorem torusRestrict_tracePower (m : ℤ) :
    torusRestrict N (tracePower m) = ∑ i : Fin N, coordPower i m := by
  ext t
  change ((t.val^m).val).trace = _
  rw [← Subgroup.coe_zpow, matrix_eq_diagonal, Matrix.trace_diagonal]
  simp only [ContinuousMap.sum_apply,coordPower_apply,coord_zpow]

/-- Complex logarithmic derivative coefficient of a single coordinate power. -/
def angleCoeff (a i : Fin N) (m : ℤ) : ℂ :=
  Complex.I * (m : ℂ) * (angleDirection a i : ℂ)

theorem along_coordPower (hN : 0 < N) (a i : Fin N) (m : ℤ) :
    Along (phaseMotion hN a) (coordPower i m) (angleCoeff a i m • coordPower i m) := by
  have h := along_monomial hN (Pi.single i m) a
  rw [frequency_single] at h
  simpa [angleCoeff,Complex.ofReal_mul,Complex.ofReal_intCast,mul_assoc] using h

/-- First derivative of the restricted trace power. -/
def torusPrime (a : Fin N) (m : ℤ) : C(Torus N,ℂ) :=
  ∑ i : Fin N, angleCoeff a i m • coordPower i m

/-- Second derivative of the restricted trace power. -/
def torusSecond (a : Fin N) (m : ℤ) : C(Torus N,ℂ) :=
  ∑ i : Fin N, (angleCoeff a i m)^2 • coordPower i m

theorem torusPrime_spec (hN : 0 < N) (a : Fin N) (m : ℤ) :
    Along (phaseMotion hN a) (torusRestrict N (tracePower m)) (torusPrime a m) := by
  rw [torusRestrict_tracePower]
  exact Along.finsetSum _ _ _ (fun i _ => along_coordPower hN a i m)

theorem torusSecond_spec (hN : 0 < N) (a : Fin N) (m : ℤ) :
    Along (phaseMotion hN a) (torusPrime a m) (torusSecond a m) := by
  unfold torusPrime torusSecond
  apply Along.finsetSum
  intro i _
  simpa only [pow_two,smul_smul] using (along_coordPower hN a i m).smul (angleCoeff a i m)

theorem angleDirection_complex (a i : Fin N) :
    (angleDirection a i : ℂ) = (if i=a then (1:ℂ) else 0) - (N:ℂ)⁻¹ := by
  unfold angleDirection
  split_ifs <;> push_cast <;> ring

theorem torusPrime_apply (a : Fin N) (m : ℤ) (t : Torus N) :
    torusPrime a m t =
      Complex.I * (m : ℂ) * (coord t a ^ m - (N : ℂ)⁻¹ * (torusRestrict N (tracePower m)) t) := by
  simp only [torusPrime, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    angleCoeff,coordPower_apply, mul_assoc, ← Finset.mul_sum, torusRestrict_tracePower]
  congr 1
  simp only [angleDirection_complex, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ]
  simp

private theorem sum_angleCoeff_sq (hN : 0 < N) (i : Fin N) (m : ℤ) :
    (∑ a : Fin N, (angleCoeff a i m)^2) = -((m : ℂ)^2) * (1 - (N : ℂ)⁻¹) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he (a : Fin N) : (angleCoeff a i m)^2 =
      -((m : ℂ)^2) * ((if i=a then (1:ℂ) else 0) - (N:ℂ)⁻¹)^2 := by
    simp only [angleCoeff,angleDirection_complex,mul_pow,Complex.I_sq]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  congr 1
  have hh (a : Fin N) :
      ((if i=a then (1:ℂ) else 0) - (N:ℂ)⁻¹)^2 =
      (if i=a then 1-(2:ℂ)/(N:ℂ) else 0) + (N:ℂ)⁻¹^2 := by
    split_ifs <;> (simp; try ring)
  simp_rw [hh]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- The flat part of the centered torus Laplacian. -/
theorem sum_torusSecond (hN : 0 < N) (m : ℤ) :
    (∑ a : Fin N, torusSecond a m) =
      (-((m : ℂ)^2) * (1 - (N:ℂ)⁻¹)) • torusRestrict N (tracePower m) := by
  ext t
  simp only [torusSecond, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    torusRestrict_tracePower]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,sum_angleCoeff_sq hN]
  rw [← Finset.mul_sum]

/-- The mixed first derivative pairing in the centered torus agrees
exactly with the special-unitary matrix frame contraction. -/
theorem sum_torusPrime_mul (hN : 0 < N) (m n : ℤ) :
    (∑ a : Fin N, torusPrime a m * torusPrime a n) =
      torusRestrict N (traceCross (N := N) m n) := by
  ext t
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let p (r : ℤ) := torusRestrict N (tracePower r) t
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,torusPrime_apply,traceCross,
    map_smul,map_add,map_neg,map_mul,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,
    ContinuousMap.neg_apply]
  change (∑ a : Fin N, (Complex.I*(m:ℂ)*(coord t a^m - (N:ℂ)⁻¹*p m)) *
      (Complex.I*(n:ℂ)*(coord t a^n - (N:ℂ)⁻¹*p n))) =
    ((m:ℂ)*(n:ℂ)) * (-p (m+n) + (N:ℂ)⁻¹*(p m*p n))
  have hp (r : ℤ) : (∑ a, coord t a ^ r) = p r := by
    dsimp only [p]
    rw [torusRestrict_tracePower]
    simp only [ContinuousMap.sum_apply,coordPower_apply]
  have he (a : Fin N) :
      (Complex.I*(m:ℂ)*(coord t a^m - (N:ℂ)⁻¹*p m)) *
      (Complex.I*(n:ℂ)*(coord t a^n - (N:ℂ)⁻¹*p n)) =
      ((m:ℂ)*(n:ℂ)) * (-(coord t a ^ (m+n)) +
        ((N:ℂ)⁻¹*p n)*coord t a^m + ((N:ℂ)⁻¹*p m)*coord t a^n -
        ((N:ℂ)⁻¹*p m)*((N:ℂ)⁻¹*p n)) := by
    rw [zpow_add₀ (coord_ne_zero t a)]
    have hI := Complex.I_mul_I
    linear_combination
      (m:ℂ)*(n:ℂ)*(coord t a^m-(N:ℂ)⁻¹*p m)*(coord t a^n-(N:ℂ)⁻¹*p n) * hI
  simp_rw [he]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem torusPrime_neg (a : Fin N) (m : ℤ) : torusPrime a (-m) = star (torusPrime a m) := by
  rw [torusPrime,torusPrime,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_smul]
  have he : star (angleCoeff a i m) = angleCoeff a i (-m) := by
    simp [angleCoeff,star_mul]
    ring
  rw [he,star_torusMonomial]
  congr 1
  change torusMonomial (Pi.single i (-m)) = torusMonomial (-Pi.single i m)
  congr 1
  funext j
  by_cases h : j=i
  · subst j; simp
  · simp [h]

theorem torusSecond_neg (a : Fin N) (m : ℤ) : torusSecond a (-m) = star (torusSecond a m) := by
  rw [torusSecond,torusSecond,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_smul,star_pow]
  have he : star (angleCoeff a i m) = angleCoeff a i (-m) := by
    simp [angleCoeff,star_mul]
    ring
  rw [he,star_torusMonomial]
  congr 1
  change torusMonomial (Pi.single i (-m)) = torusMonomial (-Pi.single i m)
  congr 1
  funext j
  by_cases h : j=i
  · subst j; simp
  · simp [h]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
