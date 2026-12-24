/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.InverseDoubleCoset
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.Character
public import TruthMines.Core.NumberTheory.Automorphic.BaseChange

/-! # Reciprocal Satake roots and complementary elementary eigenvalues -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

/-- Invert each Satake root, with its multiplicity. -/
def SatakeParameter.reciprocal {n : ℕ} (a : SatakeParameter n) : SatakeParameter n :=
  ⟨a.eigenvalues.map (fun u : ℂˣ => u⁻¹), by simp⟩

theorem SatakeParameter.reciprocal_ofInducingValues {n : ℕ} (α : Fin n → ℂˣ) :
    (SatakeParameter.ofInducingValues α).reciprocal = SatakeParameter.ofInducingValues (fun i => (α i)⁻¹) := by
  apply Subtype.ext
  simp [SatakeParameter.reciprocal, SatakeParameter.ofInducingValues, SatakeParameter.eigenvalues,
    List.map_ofFn, Function.comp_def]

/-- Inverting all roots exchanges a size-r elementary polynomial with the
complementary elementary polynomial divided by the determinant, even when
roots repeat. -/
theorem minusculeEulerCoefficient_inverse {n : ℕ} (α : Fin n → ℂˣ) (r : ℕ) (hr : r ≤ n) :
    minusculeEulerCoefficient (fun i => (α i)⁻¹) r =
      minusculeEulerCoefficient α (n-r) * (((∏ i, α i)⁻¹ : ℂˣ) : ℂ) := by
  classical
  rw [minusculeEulerCoefficient_eq_sum, minusculeEulerCoefficient_eq_sum, Finset.sum_mul]
  have hm (k : ℕ) (T : Finset (Fin n)) (ht : T ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
      Tᶜ ∈ (Finset.univ : Finset (Fin n)).powersetCard (n-k) := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp ht).2]⟩
  apply Finset.sum_bij' (fun T _ => Tᶜ) (fun T _ => Tᶜ) (fun T ht => hm r T ht)
    (fun T ht => by simpa only [Nat.sub_sub_self hr] using hm (n-r) T ht)
    (fun T _ => compl_compl T) (fun T _ => compl_compl T)
  intro T _
  have hprod : (∏ i ∈ T, (α i)⁻¹) = (∏ i ∈ Tᶜ, α i) * (∏ i, α i)⁻¹ := by
    rw [← Finset.prod_mul_prod_compl T α, Finset.prod_inv_distrib]
    group
  simpa only [Units.coe_prod, Units.val_mul] using congrArg (fun x : ℂˣ => (x : ℂ)) hprod

namespace Spherical

theorem parameterCharacter_reciprocal_elementary {n : ℕ} (a : SatakeParameter (n+1)) (r : ℕ)
    (hr : r ≤ n+1) :
    parameterCharacter a.reciprocal (elementaryLaurent (n+1) r) =
      parameterCharacter a (elementaryLaurent (n+1) (n+1-r)) *
        parameterCharacter a (uniformLaurent (n+1) (-1)) := by
  obtain ⟨α,rfl⟩ := exists_inducing_values (n+1) a
  rw [SatakeParameter.reciprocal_ofInducingValues, parameterCharacter_ofInducingValues,
    parameterCharacter_ofInducingValues, evaluateSymmetricLaurent_elementary,
    evaluateSymmetricLaurent_elementary, evaluateSymmetricLaurent_uniform,
    minusculeEulerCoefficient_inverse α r hr]
  simp [Finset.prod_inv_distrib]

open TruthMines.Core.NumberTheory.Arith
variable {K : Type*} [Field K] [NumberField K]

theorem normalizationUnit_complement {n : ℕ} (v : FinPlace K) (i : Fin n) :
    satakeNormalizationUnit v i.rev = satakeNormalizationUnit v i := by
  unfold satakeNormalizationUnit
  have h : n-i.rev.val = n+1-(n-i.val) := by rw [Fin.val_rev]; omega
  have hh : n+1-(n-i.rev.val) = n-i.val := by omega
  rw [hh, h, Nat.mul_comm]

end Spherical
end TruthMines.Core.NumberTheory.Automorphic
