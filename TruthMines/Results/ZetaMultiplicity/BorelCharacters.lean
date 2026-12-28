module

public import TruthMines.Results.ZetaMultiplicity.CharacterWeights
public import TruthMines.Results.ZetaMultiplicity.SplitTorus
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The dual group and the diagonal quotient of the Borel -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

open Heilbronn

namespace Heilbronn

variable {X : Type} [CommGroup X] [Finite X]

theorem card_dual : Nat.card (Dual X) = Nat.card X :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity X qbar

noncomputable scoped instance dualFintype (X : Type) [CommGroup X] [Finite X] :
    Fintype (Dual X) := by
  let := Fintype.ofFinite X
  exact Fintype.ofEquiv X
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity X qbar).some.symm.toEquiv

end Heilbronn

namespace Split

variable {F : Type} [Field F]

private theorem diagonal_upper (g : borel F) {a : Fˣ} {b : F} (h : upper a b = g.val) :
    g.property.choose = a := by
  obtain ⟨c, hc⟩ := g.property.choose_spec
  exact (upper_inj (hc.trans h.symm)).1

def projection (F : Type) [Field F] : borel F →* Fˣ where
  toFun g := g.property.choose
  map_one' := by exact diagonal_upper 1 upper_one
  map_mul' := by
    rintro ⟨_, a, b, rfl⟩ ⟨_, c, d, rfl⟩
    rw [diagonal_upper ⟨upper a b,a,b,rfl⟩ (a := a) (b := b) rfl,
      diagonal_upper ⟨upper c d,c,d,rfl⟩ (a := c) (b := d) rfl]
    exact diagonal_upper _ (upper_mul a c b d).symm

theorem projection_upper (a : Fˣ) (b : F) :
    projection F ⟨upper a b, a, b, rfl⟩ = a :=
  by exact diagonal_upper _ (b := b) rfl

end Split
end TruthMines.ZetaMultiplicity
