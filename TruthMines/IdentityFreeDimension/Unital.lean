import TruthMines.IdentityFreeDimension.UpperBound
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A unital commutative algebra of rank `k + 1` without multilinear identities of degree `≤ k + 1`

The unitization `Unitization R (W k R)` of the suffix-sum algebra is a unital commutative
non-associative `R`-algebra, free of rank `k + 1`, and it contains `W k R`.  Hence every
multilinear identity of degree `≤ k + 1` of the unitization is a consequence of commutativity.

The scalar-action instances and the evaluation lemmas `lift_inr` and
`lift_eq_zero_of_unitization` are stated for the unitization of an arbitrary non-associative
algebra; they are also used for the non-commutative algebra of
`TruthMines.IdentityFreeDimension.NonCommutative`.
-/

namespace TruthMines.IdentityFreeDimension

open Finset

variable {R : Type*} [CommRing R] {k n : ℕ}

section General

variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

instance instIsScalarTowerUnitization :
    IsScalarTower R (Unitization R A) (Unitization R A) :=
  ⟨fun r u v => by
    refine Unitization.ext ?_ ?_
    · simp only [smul_eq_mul, Unitization.fst_mul, Unitization.fst_smul, mul_assoc]
    · simp only [smul_eq_mul, Unitization.snd_mul, Unitization.fst_smul, Unitization.snd_smul,
        mul_smul, smul_add, smul_mul_assoc]
      rw [smul_comm v.fst r u.snd]⟩

instance instSMulCommClassUnitization :
    SMulCommClass R (Unitization R A) (Unitization R A) :=
  ⟨fun r u v => by
    refine Unitization.ext ?_ ?_
    · simp only [smul_eq_mul, Unitization.fst_mul, Unitization.fst_smul, mul_left_comm]
    · simp only [smul_eq_mul, Unitization.snd_mul, Unitization.fst_smul, Unitization.snd_smul,
        mul_smul, smul_add, mul_smul_comm]
      rw [smul_comm u.fst r v.snd]⟩

omit [IsScalarTower R A A] [SMulCommClass R A A] in
/-- The embedding of an algebra into its unitization commutes with the evaluation of trees. -/
theorem lift_inr {X : Type*} (y : X → A) (w : FreeMagma X) :
    FreeMagma.lift (fun i => ((y i : A) : Unitization R A)) w
      = ((FreeMagma.lift y w : A) : Unitization R A) := by
  induction w using FreeMagma.rec with
  | of a => rfl
  | mul u v ihu ihv =>
    show FreeMagma.lift _ (u * v) = ((FreeMagma.lift y (u * v) : A) : Unitization R A)
    rw [map_mul, map_mul, ihu, ihv, Unitization.inr_mul]

/-- An identity of the unitization of an algebra is an identity of the algebra. -/
theorem lift_eq_zero_of_unitization {X : Type*} {f : FreeNonUnitalNonAssocAlgebra R X}
    (hU : ∀ x : X → Unitization R A, FreeNonUnitalNonAssocAlgebra.lift R x f = 0)
    (y : X → A) : FreeNonUnitalNonAssocAlgebra.lift R y f = 0 := by
  have h := hU fun i => ((y i : A) : Unitization R A)
  rw [lift_eq_sum] at h ⊢
  apply Unitization.inr_injective (R := R)
  rw [Unitization.inr_zero, ← h]
  have : ∀ s : Finset (FreeMagma X),
      ((∑ w ∈ s, f.coeff w • FreeMagma.lift y w : A) : Unitization R A)
        = ∑ w ∈ s, f.coeff w • FreeMagma.lift
            (fun i => ((y i : A) : Unitization R A)) w := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [Unitization.inr_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Unitization.inr_add, ih,
        Unitization.inr_smul, lift_inr]
  exact this _

end General

/-- The unitization of the suffix-sum algebra is commutative. -/
theorem unitization_mul_comm (u v : Unitization R (W k R)) : u * v = v * u := by
  refine Unitization.ext ?_ ?_
  · simp only [Unitization.fst_mul, mul_comm]
  · simp only [Unitization.snd_mul, mul_comm u.snd v.snd, add_comm (u.fst • v.snd)]

/-- The unitization of the suffix-sum algebra is free of rank `k + 1`. -/
theorem finrank_unitization [Nontrivial R] :
    Module.finrank R (Unitization R (W k R)) = k + 1 := by
  rw [(Unitization.linearEquiv R R (W k R)).finrank_eq, Module.finrank_prod, W.finrank_eq,
    Module.finrank_self, add_comm]

/-- Every multilinear identity of degree `n ≤ k + 1` of the unital commutative algebra
`Unitization R (W k R)` (free of rank `k + 1`) is a consequence of commutativity. -/
theorem multilinear_identity_of_unitization {f : FreeNonUnitalNonAssocAlgebra R (Fin n)}
    (hk : 0 < k) (hnk : n ≤ k + 1) (hf : IsMultilinear f)
    (hU : ∀ x : Fin n → Unitization R (W k R), FreeNonUnitalNonAssocAlgebra.lift R x f = 0)
    {A : Type*} [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (x : Fin n → A) :
    FreeNonUnitalNonAssocAlgebra.lift R x f = 0 :=
  multilinear_identity_of_W hk hnk hf (lift_eq_zero_of_unitization hU) x

end TruthMines.IdentityFreeDimension
