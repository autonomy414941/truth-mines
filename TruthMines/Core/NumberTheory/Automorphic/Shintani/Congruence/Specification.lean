module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.FinitePlaces
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteWeights

/-!
# The principal-congruence norm correspondence

The proposition below specifies the principal-congruence case of
Scholze, Proposition 2.1. The proof and reduction maps are in `Norm`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open IsLocalRing Matrix MulAction NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {v : FinPlace K} {w : FinPlace L}

/-- Exact target on the canonical integral quotients, including class
identification, stabilizers and normalized counting weights. -/
def principalCongruenceNormStatement
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n m : ℕ) : Prop :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  let I := maximalIdeal (integers v.place.Completion) ^ m
  let R := integers v.place.Completion ⧸ I
  let J := I.map (algebraMap (integers v.place.Completion) (integers w.place.Completion))
  let S := integers w.place.Completion ⧸ J
  let d := w.relF (algebraMap K L)
  let F : MulAut (GeneralLinearGroup (Fin n) S) :=
    glCoefficients n (quotientFrob I (actualIntegerFrobHom hw
      ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩))
  0 < m → w.relE (algebraMap K L) = 1 →
    J = maximalIdeal (integers w.place.Completion) ^ m ∧
    F ^ d = 1 ∧
    ∃ e : Quotient (twistedSetoid F d) ≃ ConjClasses (GeneralLinearGroup (Fin n) R),
      (∀ (X : fixedGroup (F ^ d)) (Y : GeneralLinearGroup (Fin n) R),
        e (Quotient.mk _ X) = ConjClasses.mk Y ↔
          IsConj (twistedNorm F d X) (GeneralLinearGroup.map (algebraMap R S) Y)) ∧
      ∀ X : fixedGroup (F ^ d), ∃ Y : GeneralLinearGroup (Fin n) R,
        e (Quotient.mk _ X) = ConjClasses.mk Y ∧
        Nonempty (twistedCentralizer F d X ≃* Subgroup.centralizer ({Y} : Set _)) ∧
        (Nat.card {Z // (twistedSetoid F d).r X Z} : ℚ) /
          Nat.card (GeneralLinearGroup (Fin n) S) =
          (Nat.card (ConjClasses.mk Y).carrier : ℚ) /
            Nat.card (GeneralLinearGroup (Fin n) R)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
