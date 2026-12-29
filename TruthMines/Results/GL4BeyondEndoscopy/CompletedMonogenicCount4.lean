-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CompletionResiduePowers4
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.PrimaryCount

/-! # The completed monogenic ideal count is the actual primary count

Both finite-index ideal counts reduce to the same prime-power residue
ring, with the polynomial coefficients carried by their actual
canonical embeddings. -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial
open scoped Classical Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

section FinitePlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

local notation "F" => v.place.Completion
local notation "O" => integers F
local notation "m" => IsLocalRing.maximalIdeal O
local notation "A" => 𝓞 K

/-- The exact comparison of the number-ring and completed-order
monogenic quotients at a prime-power modulus. -/
def monogenicCompletionEquiv4 (b n : ℕ)
    (a : Fin (n-1) → A) (c : A) :
    (MonogenicOrder A n a c ⧸
      Ideal.map (algebraMap A (MonogenicOrder A n a c)) (v.asIdeal^b)) ≃+*
    (MonogenicOrder O n (fun i => v.intHom (a i)) (v.intHom c) ⧸
      Ideal.map (algebraMap O (MonogenicOrder O n (fun i => v.intHom (a i)) (v.intHom c)))
        (m^b)) := by
  let E := completionIntegerQuotPowEquiv4 v b
  refine (monogenicQuotBaseChangeEquiv (v.asIdeal^b) n a c).trans
    ((AdjoinRoot.mapRingEquiv E _ _ ?_).trans
      (monogenicQuotBaseChangeEquiv (m^b) n (fun i => v.intHom (a i)) (v.intHom c)).symm)
  rw [steinbergCharPoly_map]
  apply Associated.of_eq
  congr 1

/-- The completed local ideal count matches the actual rational
primary count, without replacing the completed order by a proxy. -/
theorem primaryIdeal_count_eq_completion4 (k n : ℕ)
    (a : Fin (n-1) → A) (c : A) :
    Nat.card {I : Ideal (MonogenicOrder A n a c) //
      Ideal.map (algebraMap A (MonogenicOrder A n a c)) (v.asIdeal^k) ≤ I ∧
      Nat.card (_ ⧸ I) = v.asIdeal.absNorm^k} =
    localIdealCount O n (fun i => v.intHom (a i)) (v.intHom c) k := by
  have hq : residueCard O = v.asIdeal.absNorm := v.card_res
  rw [←hq]
  let S := MonogenicOrder O n (fun i => v.intHom (a i)) (v.intHom c)
  let J := Ideal.map (algebraMap O S) (m^k)
  refine Nat.card_congr ((idealAboveCardEquivQuotIdeal _ _).trans
    ((idealCardSubtypeEquivOfRingEquiv (monogenicCompletionEquiv4 v k n a c) _).trans
      ((idealAboveCardEquivQuotIdeal J _).symm.trans ?_)))
  exact
    { toFun := fun J => ⟨J.val,J.property.2⟩
      invFun := fun J => ⟨J.val,dvr_maxIdeal_pow_le_of_quotient_card le_rfl J.property,J.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The local counts appearing in the global number-ring factorization
are exactly the completed local ideal counts. -/
theorem localization_idealCount_eq_completion4 (k n : ℕ)
    (a : Fin (n-1) → A) (c : A) :
    let L := PrimeDVR v
    localIdealCount L n (fun i => algebraMap A L (a i))
      (algebraMap A L c) k =
    localIdealCount O n (fun i => v.intHom (a i)) (v.intHom c) k :=
  (primaryIdeal_count_eq_local v k n a c).symm.trans
    (primaryIdeal_count_eq_completion4 v k n a c)

end FinitePlace

end TruthMines.Results.GL4BeyondEndoscopy
