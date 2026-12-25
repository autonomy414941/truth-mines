module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.TorusLaurent

/-! # The exact SU(N) Wilson character coefficient

J.-M. Drouffe and J.-B. Zuber, *Strong coupling and mean field methods
in lattice gauge theories*, Phys. Rep. 102 (1983), 1–119, Appendix A.3,
eq. (A.32), p. 111. Use the Weyl classification in increasing shifted
exponents: the coefficient is the sum of Bessel Toeplitz determinants
over all integer determinant-charge sectors.

All the integrals and sums here use the genuine Wilson weight and
the canonical irreducible class. No weak-coupling or rank cutoff.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter

open SUNWeylIntegration SUNWeylCharacter CompactGraph CompactHarmonic SU2WilsonBessel
variable {N : ℕ}

/-- The ordinary Haar coefficient of the exact unshifted Wilson
weight at its genuine irreducible class. -/
def wilsonCoefficient (hN : 0<N) (β : ℝ) (k : AlternantIndex N) : ℂ :=
  characterPair (wilsonUnshifted β) (irrepCharacter (weylIrrepEquiv hN k))

/-- Bessel Toeplitz determinant, with rows the increasing shifted
exponents and columns the ordinary staircase. -/
def toeplitzSector (β : ℝ) (k : AlternantIndex N) (q : ℤ) : ℂ :=
  (Matrix.of fun i j : Fin N =>
    (modifiedBesselI (q+(k.exp i:ℤ)-(j.val:ℤ)).natAbs (β/N):ℂ)).det

private def stair (N : ℕ) (i : Fin N) : ℤ := i.val

private theorem vandermonde_alternant (N : ℕ) : vandermondeDet N = alternant (stair N) := by
  ext t
  rw [vandermondeDet_apply]
  change _ = (Matrix.of fun i j : Fin N => coord t i^(j.val:ℤ)).det
  simp [zpow_natCast,Matrix.vandermonde]

private def ordinaryExponents (k : AlternantIndex N) (σ τ : Equiv.Perm (Fin N)) :
    Fin N → ℤ :=
  -altExponent (fun i => (k.exp i:ℤ)) τ + altExponent (stair N) σ

private theorem wilsonCoefficient_torus (hN : 0<N) (β : ℝ) (k : AlternantIndex N) :
    wilsonCoefficient hN β k =
      (N.factorial:ℂ)⁻¹ * ∫ t,
        wilsonUnshifted β t.val *
          (star (alternant (fun i => (k.exp i:ℤ)) t) * alternant (stair N) t) ∂torusHaar N := by
  let χ := irrepCharacter (weylIrrepEquiv hN k)
  have hχ : IsCentral χ := irrepCharacter_central _
  have hc : IsCentral (wilsonUnshifted β * star χ) := by
    rw [isCentral_iff_conj_apply]
    intro g v
    simp only [ContinuousMap.mul_apply,ContinuousMap.star_apply,
      isCentral_iff_conj_apply.mp (wilsonUnshifted_central (N := N) β) g v,
      isCentral_iff_conj_apply.mp hχ g v]
  rw [wilsonCoefficient,characterPair,class_means_eq hN _ hc,torusMean_apply]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change star (vandermondeDet N t)*vandermondeDet N t *
      (wilsonUnshifted β t.val * star (χ t.val)) = _
    rw [← vandermonde_alternant]
    change _ = wilsonUnshifted β t.val * (star (alternant (fun i => (k.exp i:ℤ)) t) * vandermondeDet N t)
    have h := weyl_character_formula hN k t
    change vandermondeDet N t * χ t.val = _ at h
    rw [← h,star_mul]
    ring

private theorem wilsonCoefficient_double_sum (hN : 0<N) (β : ℝ) (k : AlternantIndex N) :
    wilsonCoefficient hN β k =
      (N.factorial:ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N),
          (permSign τ*permSign σ) * ∫ t, wilsonUnshifted β t.val *
            torusMonomial (ordinaryExponents k σ τ) t ∂torusHaar N := by
  rw [wilsonCoefficient_torus hN]
  congr 1
  change (∫ t, wilsonUnshifted β t.val *
    ((star (alternant (fun i => (k.exp i:ℤ)))) * alternant (stair N)) t ∂torusHaar N) = _
  rw [alternant_product_expansion]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro τ _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro σ _
      change (∫ t, wilsonUnshifted β t.val *
          (permSign τ * permSign σ * torusMonomial (ordinaryExponents k σ τ) t)
          ∂torusHaar N) = _
      calc
        _ = ∫ t, (permSign τ * permSign σ) *
            (wilsonUnshifted β t.val * torusMonomial (ordinaryExponents k σ τ) t)
            ∂torusHaar N := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun t => by ring
        _ = _ := by rw [integral_const_mul]

    · intro σ _
      exact (((wilsonUnshifted (N := N) β).continuous.comp continuous_subtype_val).mul
        (continuous_const.mul (torusMonomial _).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro τ _
    apply integrable_finsetSum
    intro σ _
    exact (((wilsonUnshifted (N := N) β).continuous.comp continuous_subtype_val).mul
        (continuous_const.mul (torusMonomial _).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

private def relativePerm (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) where
  toFun τ := τ⁻¹*σ
  invFun ρ := σ*ρ⁻¹
  left_inv τ := by simp
  right_inv ρ := by simp

private theorem permSign_relative (σ τ : Equiv.Perm (Fin N)) :
    permSign (relativePerm σ τ) = permSign τ * permSign σ := by
  simp [permSign,relativePerm,Equiv.Perm.sign_mul,Equiv.Perm.sign_inv]

private theorem relative_bessel_product (β : ℝ) (q : ℤ) (k : AlternantIndex N)
    (σ τ : Equiv.Perm (Fin N)) :
    besselProduct (β/N) (fun i => q-ordinaryExponents k σ τ i) =
      ∏ j : Fin N, (modifiedBesselI (q+(k.exp (relativePerm σ τ j):ℤ)-(j.val:ℤ)).natAbs (β/N):ℂ) := by
  rw [besselProduct]
  symm
  apply Fintype.prod_equiv σ
  intro j
  congr 2
  simp only [ordinaryExponents,Pi.add_apply,Pi.neg_apply,altExponent,stair,
    relativePerm,Equiv.coe_fn_mk,Equiv.Perm.mul_apply]
  have hs : σ⁻¹ (σ j)=j := σ.symm_apply_apply j
  rw [hs]
  ring_nf

private theorem single_permutation_sector (β : ℝ) (q : ℤ) (k : AlternantIndex N)
    (σ : Equiv.Perm (Fin N)) :
    (∑ τ : Equiv.Perm (Fin N), (permSign τ * permSign σ) *
      besselProduct (β/N) (fun i => q-ordinaryExponents k σ τ i)) = toeplitzSector β k q := by
  rw [toeplitzSector,Matrix.det_apply']
  apply Fintype.sum_equiv (relativePerm σ)
  intro τ
  rw [relative_bessel_product,← permSign_relative]
  rfl

private theorem sector_norm_summable (hN : 0<N) (β : ℝ) (k : AlternantIndex N) :
    Summable (fun q : ℤ => ‖toeplitzSector β k q‖) := by
  classical
  let σ : Equiv.Perm (Fin N) := 1
  simp_rw [← single_permutation_sector β _ k σ]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  apply summable_sum
  intro τ _
  simp only [norm_mul]
  exact ((hasSum_wilson_torus_moment hN β (ordinaryExponents k σ τ)).2).mul_left _

/-- **Drouffe–Zuber SU(N) Wilson character coefficient formula**,
Appendix A.3 eq. (A.32), for every N>0, every real β and every
genuine irreducible class. The determinant-charge sum is absolutely
convergent. -/
theorem wilson_coefficient_toeplitz (hN : 0<N) (β : ℝ) (k : AlternantIndex N) :
    HasSum (toeplitzSector β k) (wilsonCoefficient hN β k) ∧
      Summable (fun q : ℤ => ‖toeplitzSector β k q‖) := by
  classical
  rw [wilsonCoefficient_double_sum hN β k]
  have h := (hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin N)))) fun τ _ =>
    hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin N)))) fun σ _ =>
      ((hasSum_wilson_torus_moment hN β (ordinaryExponents k σ τ)).1).mul_left
        (permSign τ*permSign σ)).mul_left ((N.factorial:ℂ)⁻¹)
  have hn : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  refine ⟨?_,sector_norm_summable hN β k⟩
  convert h using 1
  funext q
  rw [Finset.sum_comm]
  simp_rw [single_permutation_sector]
  simp [Fintype.card_perm,hn]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter
