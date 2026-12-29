-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.NakayamaPeriodicity
public import TruthMines.Core.NumberTheory.Arith.Place.IdealExponents

/-! Prime-localization comparison for the actual monogenic order and its primary ideal count. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical Polynomial

variable {K : Type} [Field K] [NumberField K]

/-- The exact modulus power comparison on the monogenic quotient. -/
def monogenicLocalizationEquiv (v : FinPlace K) (b n : ℕ)
    (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) :
    (MonogenicOrder (𝓞 K) n a c ⧸ Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c)) (v.asIdeal ^ b))
      ≃+*
    (MonogenicOrder (PrimeDVR v) n
      (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) ⧸
        Ideal.map (algebraMap (PrimeDVR v) (MonogenicOrder (PrimeDVR v) n
          (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
          (algebraMap (𝓞 K) (PrimeDVR v) c))) (IsLocalRing.maximalIdeal (PrimeDVR v) ^ b)) := by
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow v.asIdeal (PrimeDVR v) b).toRingEquiv
  refine (monogenicQuotBaseChangeEquiv (v.asIdeal ^ b) n a c).trans
    ((AdjoinRoot.mapRingEquiv e _ _ ?_).trans
      (monogenicQuotBaseChangeEquiv (IsLocalRing.maximalIdeal (PrimeDVR v) ^ b) n
        (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
        (algebraMap (𝓞 K) (PrimeDVR v) c)).symm)
  rw [steinbergCharPoly_map]
  apply Associated.of_eq
  congr 1

theorem primaryIdeal_count_eq_local (v : FinPlace K) (k n : ℕ)
    (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) :
    Nat.card {I : Ideal (MonogenicOrder (𝓞 K) n a c) //
      Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c)) (v.asIdeal ^ k) ≤ I ∧
      Nat.card (_ ⧸ I) = v.asIdeal.absNorm ^ k} =
    localIdealCount (PrimeDVR v) n
      (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) k := by
  rw [← primeDVR_residueCard v]
  let R := PrimeDVR v
  let S := MonogenicOrder R n (fun i => algebraMap (𝓞 K) R (a i)) (algebraMap (𝓞 K) R c)
  let A := Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R ^ k)
  refine Nat.card_congr ((idealAboveCardEquivQuotIdeal _ _).trans
    ((idealCardSubtypeEquivOfRingEquiv (monogenicLocalizationEquiv v k n a c) _).trans
      ((idealAboveCardEquivQuotIdeal A _).symm.trans ?_)))
  exact
    { toFun := fun J => ⟨J.1, J.2.2⟩
      invFun := fun J => ⟨J.1, dvr_maxIdeal_pow_le_of_quotient_card le_rfl J.2, J.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
