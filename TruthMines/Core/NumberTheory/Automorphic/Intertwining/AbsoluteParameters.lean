/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Specification

/-!
# Absolute values of genuine spherical vectors

Taking positive norms of the complex inducing parameters gives the pointwise
absolute value of the actual normalized spherical vector. This makes Tonelli
applicable in the Weyl induction without a cancellation argument.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ)

local notation "Fv" => Place.Completion (Place.fin v)

/-- Replace the unramified complex inducing parameters by the corresponding
positive real values, still viewed as complex units. -/
def absoluteParameters (α : Fin n → ℂˣ) (k : Fin n) : ℂˣ :=
  Units.mk0 (‖(α k : ℂ)‖ : ℂ)
    (by exact_mod_cast (norm_pos_iff.mpr (α k).ne_zero).ne')

@[simp] theorem absoluteParameters_val (k : Fin n) :
    (absoluteParameters α k : ℂ) = (‖(α k : ℂ)‖ : ℂ) := rfl

private theorem units_val_prod {ι : Type*} (S : Finset ι) (a : ι → ℂˣ) :
    (↑(∏ k ∈ S, a k) : ℂ) = ∏ k ∈ S, (a k : ℂ) :=
  map_prod (Units.coeHom ℂ) a S

private theorem unramifiedBorelCharacter_absolute (b : upperBorel (F := Fv) n) :
    (unramifiedBorelCharacter v (absoluteParameters α) b : ℂ) =
      (‖(unramifiedBorelCharacter v α b : ℂ)‖ : ℂ) := by
  change (↑(∏ k, absoluteParameters α k ^ v.ord (upperBorelDiagonal n b k)) : ℂ) =
    (‖(↑(∏ k, α k ^ v.ord (upperBorelDiagonal n b k)) : ℂ)‖ : ℂ)
  simp only [units_val_prod, Units.val_zpow_eq_zpow_val, norm_prod, norm_zpow,
    Complex.ofReal_prod, Complex.ofReal_zpow, absoluteParameters_val]

private theorem borelHalfModulus_absolute (b : upperBorel (F := Fv) n) :
    (borelHalfModulus v n b : ℂ) = (‖(borelHalfModulus v n b : ℂ)‖ : ℂ) := by
  let e := fun p : Fin n × Fin n => v.ord (upperBorelDiagonal n b p.2) -
    v.ord (upperBorelDiagonal n b p.1)
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  change (↑(∏ p ∈ S, residueCardSqrt v ^ e p) : ℂ) =
    (‖(↑(∏ p ∈ S, residueCardSqrt v ^ e p) : ℂ)‖ : ℂ)
  have hq : (residueCardSqrt v : ℂ) = (‖(residueCardSqrt v : ℂ)‖ : ℂ) := by
    change (↑(Real.sqrt (v.asIdeal.absNorm : ℝ)) : ℂ) =
      (‖(↑(Real.sqrt (v.asIdeal.absNorm : ℝ)) : ℂ)‖ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [units_val_prod, Units.val_zpow_eq_zpow_val, norm_prod, norm_zpow,
    Complex.ofReal_prod, Complex.ofReal_zpow]
  congr 1 with p
  rw [← hq]

theorem normalizedSphericalVector_absoluteParameters (g : FinitePlaceGL n v) :
    (normalizedSphericalVector v (absoluteParameters α)).valueAt v (absoluteParameters α) g =
      (‖(normalizedSphericalVector v α).valueAt v α g‖ : ℂ) := by
  obtain ⟨b,hb,k,hk,hg⟩ := finitePlace_iwasawa n v g
  let b' : upperBorel (F := Fv) n := ⟨b,hb⟩
  let k' : finitePlaceIntegralSubgroup n v := ⟨k,hk⟩
  change g = b'.val * k'.val at hg
  rw [hg, normalizedSphericalVector_apply, normalizedSphericalVector_apply]
  change (unramifiedBorelCharacter v (absoluteParameters α) b' : ℂ) * (borelHalfModulus v n b' : ℂ) =
    (‖(unramifiedBorelCharacter v α b' : ℂ) * (borelHalfModulus v n b' : ℂ)‖ : ℂ)
  rw [norm_mul, Complex.ofReal_mul, unramifiedBorelCharacter_absolute,
    ← borelHalfModulus_absolute]

@[simp] theorem inversionRootRatio_absolute_norm (w : Equiv.Perm (Fin n))
    (p : WeylInversion w) :
    ‖inversionRootRatio w (absoluteParameters α) p‖ = ‖inversionRootRatio w α p‖ := by
  simp [inversionRootRatio]


end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
