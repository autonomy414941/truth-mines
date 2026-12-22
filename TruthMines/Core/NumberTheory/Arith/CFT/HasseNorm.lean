module

public import TruthMines.Core.NumberTheory.Arith.CFT.Lower
import TruthMines.Core.NumberTheory.Arith.Adele.Global
import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# The cyclic Hasse norm theorem

An element of a number field is a norm from a cyclic extension if and
only if it is a norm at every completion, including the archimedean
places. The norm index and the S-unit index are assembled on the
existing ideles and completion norms. No Brauer exact sequence is
needed to obtain this direction of the class-formation argument.

Classical reference: Milne, *Class Field Theory*, VII §5 and VIII §4.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.CFT

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

/-- A principal idele in the idele norm image comes from a field
norm, for an arbitrary cyclic extension of number fields. -/
theorem cyclic_hasse_norm_principal (a : Kˣ) :
    a ∈ (Units.map (Algebra.norm K : L →* K)).range ↔
      Idele.diag a ∈ (Idele.normMap (algebraMap K L)).range := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨Idele.diag b, Idele.normMap_diag K b⟩
  · intro h
    letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
    have lo := NormBound.assemblyStep K L
    have hi := UpperNorm.assemblyStep K L lo.isOpen
    have hIndex := le_antisymm hi (Nat.le_of_dvd (Nat.pos_of_ne_zero lo.index.1) lo.index.2)
    exact cyclic_hasse_norm_of_idele_index hIndex a h

/-- The full local-to-global norm criterion with all completions of the
same global extension; includes the real-to-complex sign condition. -/
theorem cyclic_hasse_norm_iff (a : Kˣ) :
    a ∈ (Units.map (Algebra.norm K : L →* K)).range ↔
      ∀ (v : Place K) (w : Place L) (hw : w.comap (algebraMap K L) = v),
        Idele.diag a v ∈ (Place.normMap hw).range :=
  (cyclic_hasse_norm_principal a).trans ((NormBound.assemblyStep K L).mem (Idele.diag a))

#print axioms cyclic_hasse_norm_iff

end TruthMines.Core.NumberTheory.Arith.CFT
