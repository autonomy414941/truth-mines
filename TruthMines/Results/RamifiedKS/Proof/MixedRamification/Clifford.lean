module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Corners
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The split-centre Clifford isomorphism

The two five-generator representations are jointly faithful by the
Clifford–exterior linear equivalence and the equality of dimensions.
This gives an algebra equivalence for the actual even subalgebra of
the rank-six quadratic form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MixedRamification

namespace Spin

open Module

variable {K : Type*} [Field K] [CharZero K] {b c t : K}

theorem pair_bijective (h : 2 * b * t ^ 2 = c) (hb : b ≠ 0) (ht : t ≠ 0) :
    Function.Bijective (pair b c t h) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let base := (Pi.basisFun K (Fin 5)).ExteriorAlgebra.map
    (CliffordAlgebra.equivExterior (five b c)).symm
  have : Module.Finite K (CliffordAlgebra (five b c)) := Module.Finite.of_basis base
  have d : finrank K (CliffordAlgebra (five b c)) = finrank K (Block b × Block b) := by
    rw [finrank_eq_card_basis base, Fintype.card_finset, Fintype.card_fin,
      finrank_prod, finrank_matrix, QuaternionAlgebra.finrank_eq_four]
    norm_num
  have hs := pair_surjective h hb ht
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d
    (f := (pair b c t h).toLinearMap)).mpr hs, hs⟩

/-- Both matrix factors over the sign-split centre, as algebras. -/
def splitCentre (h : 2 * b * t ^ 2 = c) (hb : b ≠ 0) (ht : t ≠ 0) :
    CliffordAlgebra.even (six b c) ≃ₐ[K] Block b × Block b :=
  (CliffordAlgebra.equivEven (five b c)).symm.trans
    (AlgEquiv.ofBijective _ (pair_bijective h hb ht))

end Spin

end TruthMines.MixedRamification
