/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SeparableSubfieldGrowth
public import TruthMines.Core.Algebra.BrauerGroup.FieldCentralizer

/-!
# Separable maximal subfields of central division algebras

Choose an actual commutative separable subfield of largest degree.
Its true centralizer is central division over that subfield.
Jacobson–Noether and separable subfield growth exclude a nonscalar
element in the centralizer. The centralizer dimension theorem
then gives the square of the degree and self-centrality.
-/

@[expose] public noncomputable section

open TruthMines.Core.Algebra.BrauerGroup

namespace TruthMines.Core.Algebra.CentralSimple

universe u
variable (K D : Type u) [Field K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

/-- Gille–Szamuely, Proposition 4.5.4: an actual maximal commutative
subfield can be chosen separable over the center, with degree equal
to the degree of the central division algebra. -/
theorem exists_separable_maximal_subfield :
    ∃ S : Subalgebra K D, IsMulCommutative S ∧ Algebra.IsSeparable K S ∧
      Module.finrank K D = Module.finrank K S ^ 2 ∧
      Subalgebra.centralizer K (S : Set D) = S := by
  classical
  obtain ⟨S,hc,hs,hm⟩ := exists_maximal_separable_commutative_subalgebra (K := K) (D := D)
  let : IsMulCommutative S := hc
  let : Field S := finiteCommutativeSubalgebraField S
  let : Algebra.IsSeparable K S := hs
  let C := fieldCentralizer S.val
  let : Algebra S C := fieldCentralizerAlgebra S.val
  let : IsScalarTower K S C := fieldCentralizerTower S.val
  let : FiniteDimensional S C := fieldCentralizerFinite S.val
  let : Algebra.IsCentral S C := fieldCentralizerCentral S.val
  let : DivisionRing C := divisionRingOfFiniteDimensional S C
  have hb : (⊥ : Subalgebra S C) = ⊤ := by
    by_contra hn
    obtain ⟨T,hcT,hsT,hlt⟩ := exists_larger_separableSubfield
      (K := K) (E := S) (C := C) (D := D) (fieldCentralizer S.val).val hn
    exact not_lt_of_ge (hm T hcT hsT) hlt
  let e : S ≃ₐ[S] C := AlgEquiv.ofBijective (Algebra.ofId S C)
    ⟨(algebraMap S C).injective,Algebra.surjective_algebraMap_iff.2 hb.symm⟩
  have hC : Module.finrank S C = 1 := by
    rw [← e.toLinearEquiv.finrank_eq,Module.finrank_self]
  have hdim := fieldCentralizer_finrank_over_base S.val
  rw [← Module.finrank_mul_finrank K S C,hC,mul_one] at hdim
  have hd : Module.finrank K D = Module.finrank K S ^ 2 := by
    simpa [pow_two] using hdim.symm
  exact ⟨S,hc,hs,hd,(square_finrank_iff_selfCentralizer S).1 hd⟩

end TruthMines.Core.Algebra.CentralSimple
