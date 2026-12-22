module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SingularWeierstrass
public import TruthMines.Core.NumberTheory.Arith.Local.Adic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Centered coordinates at additive Weierstrass reduction

A singular specialization on an additive equation can be moved to the
standard cusp by an integral change. Minimality gives the precise
uniformizer-depth alternative used in the local height formula.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical

noncomputable section

private theorem cusp_shear_over_finite {k : Type*} [Field k] [Finite k] (A B : k)
    (hb : A ^ 2 + 4 * B = 0) :
    ∃ s : k, A + 2 * s = 0 ∧ B - s * A - s ^ 2 = 0 := by
  by_cases h₂ : (2:k) = 0
  · have h₄ : (4:k) = 0 := by rw [show (4:k) = 2 * 2 by ring,h₂,zero_mul]
    have hA : A = 0 := by
      by_contra hA
      exact (pow_ne_zero 2 hA) (by simpa [h₄] using hb)
    let sq : k → k := fun v ↦ v ^ 2
    have inj : Function.Injective sq := by
      intro x y hh
      have hsq : (x-y)^2 = 0 := by
        change x ^ 2 = y ^ 2 at hh
        linear_combination hh - h₂ * y * (x-y)
      apply sub_eq_zero.mp
      by_contra hne
      exact (pow_ne_zero 2 hne) hsq
    obtain ⟨s,hs⟩ := Finite.surjective_of_injective inj B
    refine ⟨s, by simp [hA,h₂], ?_⟩
    change s ^ 2 = B at hs
    simp [hA,hs]
  · refine ⟨-A/2, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination hb

/-- An integral translation and shear placing a given singular specialization
of an additive Weierstrass equation at the standard residue cusp. No
residue characteristic is excluded. -/
theorem exists_centering_additive_specialization {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite (ResidueField R)] (W : WeierstrassCurve R) (X Y : R)
    (hEq : W.toAffine.Equation X Y)
    (hS : ¬ (W.map (residue R)).toAffine.Nonsingular (residue R X) (residue R Y))
    (hC : residue R W.c₄ = 0) :
    ∃ s : R, let T : VariableChange R := ⟨1,X,s,Y⟩
      residue R (T • W).a₁ = 0 ∧ residue R (T • W).a₂ = 0 ∧
        residue R (T • W).a₃ = 0 ∧ residue R (T • W).a₄ = 0 ∧ (T • W).a₆ = 0 := by
  let ρ := residue R
  let T₀ : VariableChange R := ⟨1,X,0,Y⟩
  let U := T₀ • W
  have hmap : U.map ρ = (VariableChange.mk 1 (ρ X) 0 (ρ Y)) • W.map ρ := by
    rw [show U = T₀ • W from rfl, ← map_variableChange]
    simp [T₀, VariableChange.map]
  have hres : (U.map ρ).a₃ = 0 ∧ (U.map ρ).a₄ = 0 ∧ (U.map ρ).a₆ = 0 := by
    rw [hmap]
    exact singularTranslation_coefficients (W.map ρ) (hEq.map ρ) hS
  obtain ⟨h₃,h₄,_⟩ := hres
  change ρ U.a₃ = 0 at h₃
  change ρ U.a₄ = 0 at h₄
  have h₆ : U.a₆ = 0 :=
    Affine.equation_zero.mp ((Affine.equation_iff_variableChange X Y).mp hEq)
  have hUc : U.c₄ = W.c₄ := by simp [U,T₀,variableChange_c₄]
  have hUc' : ρ U.c₄ = 0 := hUc ▸ hC
  have hUb4 : ρ U.b₄ = 0 := by simp [WeierstrassCurve.b₄,h₃,h₄]
  have hUb2 : ρ U.b₂ = 0 := by
    by_contra hn
    apply pow_ne_zero 2 hn
    simpa [WeierstrassCurve.c₄,hUb4] using hUc'
  have hb : (ρ U.a₁)^2 + 4 * ρ U.a₂ = 0 := by
    simpa [WeierstrassCurve.b₂,map_ofNat] using hUb2
  obtain ⟨t,ht1,ht2⟩ := cusp_shear_over_finite (ρ U.a₁) (ρ U.a₂) hb
  obtain ⟨s,hs⟩ := IsLocalRing.residue_surjective (R := R) t
  let T : VariableChange R := ⟨1,X,s,Y⟩
  let S : VariableChange R := ⟨1,0,s,0⟩
  have hT : T = S*T₀ := by ext <;> simp [T,S,T₀,VariableChange.mul_def]
  refine ⟨s, ?_⟩
  change ρ (T • W).a₁ = 0 ∧ ρ (T • W).a₂ = 0 ∧
    ρ (T • W).a₃ = 0 ∧ ρ (T • W).a₄ = 0 ∧ (T • W).a₆ = 0
  rw [hT,mul_smul]
  change ρ (S • U).a₁ = 0 ∧ ρ (S • U).a₂ = 0 ∧
    ρ (S • U).a₃ = 0 ∧ ρ (S • U).a₄ = 0 ∧ (S • U).a₆ = 0
  change ρ s = t at hs
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [S,variableChange_a₁,hs,map_ofNat] using ht1
  · simpa [S,variableChange_a₂,hs] using ht2
  · simpa [S,variableChange_a₃] using h₃
  · simp [S,variableChange_a₄,h₃,h₄]
  · simpa [S,variableChange_a₆] using h₆

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [IsDiscreteValuationRing (integers K)]

local notation "O" => integers K

private theorem cannot_scale_centered_minimal (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O]
    (π : O) (hπ : (π : K) ≠ 0) (hm : ‖(π : K)‖ < 1)
    (h₁ : ‖W.a₁‖ ≤ ‖(π : K)‖)
    (h₂ : ‖W.a₂‖ ≤ ‖(π : K)‖ ^ 2)
    (h₃ : ‖W.a₃‖ ≤ ‖(π : K)‖ ^ 3)
    (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0) : False := by
  let C : VariableChange K := ⟨Units.mk0 (π : K) hπ,0,0,0⟩
  let V := C • W
  have hnorm (n : ℕ) (a : K) (ha : ‖a‖ ≤ ‖(π:K)‖^n) :
      ‖((π : K)⁻¹)^n * a‖ ≤ 1 := by
    rw [norm_mul,norm_pow,norm_inv,inv_pow,← div_eq_inv_mul]
    exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hπ) _)).2 (by simpa using ha)
  have hlift (a : K) (ha : ‖a‖ ≤ 1) : ∃ b : O, algebraMap O K b = a :=
    ⟨⟨a, mem_integers.mpr ha⟩, rfl⟩
  have hC : (C.u : K) = (π : K) := rfl
  have hv₁ : V.a₁ = ((π : K)⁻¹)^1 * W.a₁ := by
    simp [V,C,variableChange_a₁,Units.val_inv_eq_inv_val]
  have hv₂ : V.a₂ = ((π : K)⁻¹)^2 * W.a₂ := by
    simp [V,C,variableChange_a₂,Units.val_inv_eq_inv_val]
  have hv₃ : V.a₃ = ((π : K)⁻¹)^3 * W.a₃ := by
    simp [V,C,variableChange_a₃,Units.val_inv_eq_inv_val]
  have hv₄ : V.a₄ = 0 := by
    simp [V,C,variableChange_a₄,h₄]
  have hv₆ : V.a₆ = 0 := by
    simp [V,C,variableChange_a₆,h₆]
  have hV : V.IsIntegral O := isIntegral_of_exists_lift O
    (by rw [hv₁]; exact hlift _ (hnorm 1 W.a₁ (by simpa using h₁)))
    (by rw [hv₂]; exact hlift _ (hnorm 2 W.a₂ h₂))
    (by rw [hv₃]; exact hlift _ (hnorm 3 W.a₃ h₃))
    (by rw [hv₄]; exact ⟨0,map_zero _⟩)
    (by rw [hv₆]; exact ⟨0,map_zero _⟩)
  let I := IsDiscreteValuationRing.maximalIdeal O
  let ν := I.valuation K
  have hν : ν (π:K) < 1 := (valuation_lt_one_iff_mem I π).mpr
    ((mem_maximalIdeal_iff_norm (x := π)).2 hm)
  have hν₀ : 0 < ν (π:K) := zero_lt_iff.mpr ((Valuation.ne_zero_iff ν).mpr hπ)
  have hΔ₀ : 0 < ν W.Δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff ν).mpr
    (isUnit_iff_ne_zero.mp (W.isElliptic_iff.mp ‹W.IsElliptic›)))
  have hfac : 1 < (ν (π:K))⁻¹ ^ 12 := one_lt_pow₀ ((one_lt_inv₀ hν₀).2 hν) (by decide)
  have hΔ : ν W.Δ < ν V.Δ := by
    change ν W.Δ < ν ((C • W).Δ)
    rw [variableChange_Δ,Units.val_inv_eq_inv_val,hC,Valuation.map_mul,map_pow,map_inv₀]
    exact lt_mul_of_one_lt_left hΔ₀ hfac
  have haux : valuation_Δ_aux O W < valuation_Δ_aux O V := by
    change (valuation_Δ_aux O W).val < (valuation_Δ_aux O V).val
    rwa [valuation_Δ_aux_eq_of_isIntegral O W,valuation_Δ_aux_eq_of_isIntegral O V]
  have hmax := IsMinimal.val_Δ_maximal (R := O) (W := W)
  have hle := hmax.2 hV (by simpa only [one_smul] using haux.le)
  exact haux.not_ge (by simpa only [one_smul] using hle)

-- The second centered branch needs exactly one discrete valuation step.
/-- In tangent coordinates for a minimal model, if the a₂-depth is
strictly smaller than the a₃-depth, the a₂-depth is exactly one uniformizer
step. These inequalities also cover the boundary needed after doubling. -/
theorem cusp_smaller_depth_is_uniformizer (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O]
    (h₁ : ‖W.a₁‖ < 1) (h₂ : ‖W.a₂‖ < 1)
    (h₃ : W.a₃ ≠ 0) (h₂₃ : ‖W.a₃‖ < ‖W.a₂‖)
    (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0) :
    ‖W.a₁‖ ≤ ‖W.a₂‖ ∧ ‖W.a₃‖ ≤ ‖W.a₂‖^2 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hp : (π:K) ≠ 0 := by exact_mod_cast hπ.ne_zero
  have hp0 : 0 < ‖(π:K)‖ := norm_pos_iff.mpr hp
  have hp1 : ‖(π:K)‖ < 1 := by
    change ‖π‖ < 1
    apply (mem_maximalIdeal_iff_norm (x:=π)).1
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mp hπ]
    exact Ideal.subset_span (Set.mem_singleton π)
  have ha₂ : W.a₂ ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg _).trans_lt h₂₃).ne'
  obtain ⟨k,hk⟩ := exists_norm_zpow hπ ha₂
  obtain ⟨j,hj⟩ := exists_norm_zpow hπ h₃
  change ‖W.a₂‖ = ‖(π:K)‖ ^ k at hk
  change ‖W.a₃‖ = ‖(π:K)‖ ^ j at hj
  have hk0 : 0 < k := by
    apply (zpow_lt_zpow_iff_right_of_lt_one₀ hp0 hp1).mp
    simpa [← hk] using h₂
  have hjk : k < j := by
    apply (zpow_lt_zpow_iff_right_of_lt_one₀ hp0 hp1).mp
    rwa [← hk, ← hj]
  have hpow {x : K} (hx : ‖x‖ < 1) : ‖x‖ ≤ ‖(π:K)‖ := by
    by_cases h0 : x = 0
    · simp [h0]
    · obtain ⟨i,hi⟩ := exists_norm_zpow hπ h0
      change ‖x‖ = ‖(π:K)‖ ^ i at hi
      have hi0 : 0 < i := by
        apply (zpow_lt_zpow_iff_right_of_lt_one₀ hp0 hp1).mp
        simpa [← hi] using hx
      rw [hi]
      have hle : ‖(π:K)‖ ^ i ≤ ‖(π:K)‖ ^ (1:ℤ) :=
        (zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1).2 (by omega)
      simpa only [zpow_one] using hle
  have hk1 : k = 1 := by
    by_contra hne
    have hval₂ : ‖W.a₂‖ ≤ ‖(π:K)‖^2 := by
      rw [hk, ← zpow_natCast, zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1]
      omega
    have hval₃ : ‖W.a₃‖ ≤ ‖(π:K)‖^3 := by
      rw [hj, ← zpow_natCast, zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1]
      omega
    exact cannot_scale_centered_minimal W π hp hp1 (hpow h₁) hval₂ hval₃ h₄ h₆
  have hk' : ‖W.a₂‖ = ‖(π:K)‖ := by simpa [hk1] using hk
  refine ⟨?_, ?_⟩
  · rw [hk']; exact hpow h₁
  · rw [hj,hk', ← zpow_natCast, zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1]
    omega

/-- An integral model obtained by a unit-scale Weierstrass change remains
minimal: all competing changes compose with the specified change, and
the discriminant does not change. -/
theorem isMinimal_of_unitScale_integralChange (W : WeierstrassCurve K)
    [W.IsMinimal O] (C : VariableChange K) [(C • W).IsIntegral O] (hu : (C.u : K) = 1) :
    (C • W).IsMinimal O := by
  have hv : valuation_Δ_aux O (C • W) = valuation_Δ_aux O W := by
    apply Subtype.ext
    rw [valuation_Δ_aux_eq_of_isIntegral O W,valuation_Δ_aux_eq_of_isIntegral O (C • W),
      variableChange_Δ,Units.val_inv_eq_inv_val,hu,inv_one,one_pow,one_mul]
  refine ⟨⟨by simpa only [one_smul] using (inferInstance : (C • W).IsIntegral O),?_⟩⟩
  intro D hD hle
  have hD' : IsIntegral O ((D*C) • W) := by simpa only [mul_smul] using hD
  have hle' : valuation_Δ_aux O ((1 : VariableChange K) • W) ≤
      valuation_Δ_aux O ((D*C) • W) := by
    simpa only [one_smul,hv,mul_smul] using hle
  have hmax := IsMinimal.val_Δ_maximal (R := O) (W := W)
  simpa only [one_smul,hv,mul_smul] using hmax.2 hD' hle'

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
