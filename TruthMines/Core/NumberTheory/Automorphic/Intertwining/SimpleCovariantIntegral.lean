/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleIntegral
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-!
# The rank-one integral on the whole spherical line

The affine change of root coordinate under an upper-Borel multiplier brings
the Haar Jacobian that converts the conjugated half modulus into the normalized
inducing character with the simple-reflected parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix MeasureTheory
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {i j : Fin n}
variable (v : FinPlace K) (α : Fin n → ℂˣ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Bv" => upperBorel (F := Fv) n
local notation "Kv" => finitePlaceIntegralSubgroup n v

/-- The Weyl-permuted diagonal, regarded as a Borel element. -/
def swappedDiagonal (b : Bv) (s : Equiv.Perm (Fin n)) : Bv :=
  diagonalInBorel (upperBorelDiagonal n b ∘ s)

private theorem simpleIntertwiningKernel_covariant (h : IsSimpleRoot i j)
    (b : Bv) (k : Kv) (x : Fv) :
    simpleIntertwiningKernel v α h (b.val * k.val) x =
      (normalizedUnramifiedCharacter v α (swappedDiagonal v b (Equiv.swap i j)) : ℂ) *
        simpleIntertwiningKernel v α h 1 ((simpleCellSlope b i j : Fv) * x + simpleCellOffset b i j) := by
  obtain ⟨c, hc, he⟩ := weyl_simpleCell_covariance h b x
  simp only [simpleIntertwiningKernel, mul_one]
  rw [← mul_assoc _ b.val k.val, he, sphericalValue_mul_left_right]
  rw [normalizedUnramifiedCharacter_eq_of_diagonal_eq v α c
    (swappedDiagonal v b (Equiv.swap i j)) (by simpa [swappedDiagonal] using hc)]

/-- The Haar Jacobian converts the transported Borel character. -/
theorem simpleCell_inducingCharacter (h : IsSimpleRoot i j) (b : Bv) :
    (normalizedUnramifiedCharacter v α (swappedDiagonal v b (Equiv.swap i j)) : ℂ) *
      (↑(((Place.fin v).moduleCharacter (simpleCellSlope b i j))⁻¹) : ℂ) =
        (normalizedUnramifiedCharacter v (weylTwist (Equiv.swap i j) α) b : ℂ) := by
  let s := Equiv.swap i j
  let c := swappedDiagonal v b s
  have hc : upperBorelDiagonal n c = upperBorelDiagonal n b ∘ s := by simp [c,swappedDiagonal]
  have hδ := borelHalfModulus_eq_swap_mul v h b c hc
  have hχ := unramifiedBorelCharacter_eq_weylTwist v s α b c hc
  have hm : (↑(((Place.fin v).moduleCharacter (simpleCellSlope b i j))⁻¹) : ℂ) =
      (residueCardSqrt v : ℂ) ^
        (2 * (v.ord (upperBorelDiagonal n b j) - v.ord (upperBorelDiagonal n b i))) := by
    rw [finitePlace_moduleCharacter_eq_zpow, simpleCellSlope, v.ord_div,
      ← _root_.zpow_neg, neg_neg, Complex.ofReal_zpow, Complex.ofReal_natCast,
      _root_.zpow_mul, zpow_ofNat, residueCardSqrt_sq]
  change
    (unramifiedBorelCharacter v α c : ℂ) * (borelHalfModulus v n c : ℂ) * _ =
      (unramifiedBorelCharacter v (weylTwist s α) b : ℂ) * (borelHalfModulus v n b : ℂ)
  rw [hχ,hδ,hm]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, mul_assoc]

/-- At every element of the actual local group, the simple-root integral on the
spherical vector converges absolutely and is the rank-one factor times the
normalized spherical vector of the reflected inducing character. -/
theorem simpleIntertwiningKernel_integral_at (h : IsSimpleRoot i j)
    (hr : ‖(α i : ℂ) / (α j : ℂ)‖ < 1) (g : Gv) :
    Integrable (simpleIntertwiningKernel v α h g) (unitAdditiveHaar v) ∧
      (∫ x, simpleIntertwiningKernel v α h g x ∂unitAdditiveHaar v) =
        gindikinKarpelevichFactor v ((α i : ℂ) / (α j : ℂ)) *
          (normalizedSphericalVector v (weylTwist (Equiv.swap i j) α)).valueAt v
            (weylTwist (Equiv.swap i j) α) g := by
  obtain ⟨b, hb, k, hk, hg⟩ := finitePlace_iwasawa n v g
  let b' : Bv := ⟨b,hb⟩
  let k' : Kv := ⟨k,hk⟩
  change g = b'.val * k'.val at hg
  rw [hg]
  let C := (normalizedUnramifiedCharacter v α (swappedDiagonal v b' (Equiv.swap i j)) : ℂ)
  let a := simpleCellSlope b' i j
  let d := simpleCellOffset b' i j
  have he : simpleIntertwiningKernel v α h (b'.val * k'.val) =
      fun x => C * simpleIntertwiningKernel v α h 1 ((a : Fv) * x + d) :=
    funext (simpleIntertwiningKernel_covariant v α h b' k')
  rw [he]
  refine ⟨(unitAdditiveHaar_integrable_affine v a d
    (simpleIntertwiningKernel_integrable_one v α h hr)).const_mul C, ?_⟩
  rw [integral_const_mul, unitAdditiveHaar_integral_affine,
    simpleIntertwiningKernel_integral_one v α h hr,
    normalizedSphericalVector_apply, Complex.real_smul]
  rw [← simpleCell_inducingCharacter v α h b']
  change C * (_ * _) = _ * (C * _)
  ring

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
