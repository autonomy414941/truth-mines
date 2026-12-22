module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightAnalytic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronFunction

/-!
# Existence and uniqueness of the finite-place Néron function

The original finite-place minimal-model interface is a specialization
of the model-independent characterization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve LocalReduction TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open scoped Classical Padic Topology

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion

variable (W : WeierstrassCurve v.place.Completion)
  [W.IsElliptic]
local notation "G" => W.toAffine.Point

/-- The conditions in Silverman C.18.1(i)–(iii) in the discriminant
normalization, on the actual finite-place punctured point group. -/
def IsFinitePlaceNeronFunction (f : {P : G // P ≠ 0} → ℝ) : Prop :=
  IsLocalNeronFunction W f

/-- The three classical clauses identify the existing normalized local Néron
height on the actual point group, in the finite-place minimal-model case. -/
theorem isFinitePlaceNeronFunction_iff_eq_localNeronHeight
    [W.IsMinimal (integers v.place.Completion)] (f : {P : G // P ≠ 0} → ℝ) :
    IsFinitePlaceNeronFunction v W f ↔ f = localNeronHeight (NormedField.toAbsoluteValue K) W := by
  refine ⟨(isLocalNeronFunction_iff_eq_localNeronHeight W f).mp, ?_⟩
  rintro rfl
  unfold IsFinitePlaceNeronFunction IsLocalNeronFunction
  rw [← finitePlacePointTopology_eq_affineCompactification v W]
  refine ⟨finitePlaceNeronHeight_continuous v W,
    ⟨_, finitePlaceNeronHeight_logarithmic_remainder v W⟩, ?_⟩
  intro x y h h₂
  exact localNeronHeight_double_affine (NormedField.toAbsoluteValue K) W h h₂

/-- The finite-place local-height characterization of Silverman, *The
Arithmetic of Elliptic Curves*, C.18, Proposition 18.1(i)–(iii), for the
actual point group of a minimal model. The witness is the existing
discriminant-normalized Néron local height. -/
theorem finitePlaceNeronFunction_existsUnique [W.IsMinimal (integers v.place.Completion)] :
    ∃! f, IsFinitePlaceNeronFunction v W f := by
  exact ⟨_, (isFinitePlaceNeronFunction_iff_eq_localNeronHeight v W _).mpr rfl,
    fun f hf ↦ (isFinitePlaceNeronFunction_iff_eq_localNeronHeight v W f).mp hf⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
