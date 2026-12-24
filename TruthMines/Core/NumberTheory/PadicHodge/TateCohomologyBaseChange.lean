module

public import TruthMines.Core.NumberTheory.PadicHodge.AdicCohomologyBaseChange
public import TruthMines.Core.NumberTheory.PadicHodge.RationalKummer

/-!
# All-degree localization for the multiplicative Tate module

Specialize the native all-degree comparison to the actual compatible
root lattice and its rational tensor representation. The previously
proved primitive tower gives the integral coordinate, so no freeness
or topological-model hypothesis is supplied by the user of the theorem.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic TensorProduct nonZeroDivisors
open CategoryTheory TopRep ContRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] [IsSepClosed L]
variable [IsSepClosure K L] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : L)]

local notation "T" => integralTateAdicRep K L ℓ
local notation "V" => rationalTateRep K L ℓ
local notation "j" => rationalTateInclusion K L ℓ

/-- In every degree, rationalization of continuous cohomology of the
actual integral Tate lattice is continuous cohomology of its rational
tensor representation. Its pure tensor formula is the specialization
of `continuousCohomologyLocalization_tmul`. -/
def rationalTateCohomologyEquiv (n : ℕ) :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] (continuousCohomology n T : Type) ≃ₗ[ℚ_[ℓ]] continuousCohomology n V :=
  let e := absoluteTateCoordinate K L ℓ
  let hj := rationalTateInclusion_isEmbedding K L ℓ e
  continuousCohomologyLocalization (j).toAddMonoidHom hj.continuous
    (rationalTateInclusion_equivariant K L ℓ) (adicRationalInclusion_smul ℓ T) hj
    (fun _D _ _ f hf => rationalTate_uniform_denominator K L ℓ e f hf) n

/-- The all-degree comparison for the actual multiplicative Tate
representation of the absolute Galois group of any field. -/
def absoluteRationalTateCohomologyEquiv (k : Type) [Field k] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (n : ℕ) :
    ℚ_[l] ⊗[ℤ_[l]] (continuousCohomology n (integralTateAdicRep k (SeparableClosure k) l) : Type)
      ≃ₗ[ℚ_[l]] continuousCohomology n (rationalTateRep k (SeparableClosure k) l) := by
  let : NeZero (l : SeparableClosure k) :=
    ⟨fun h => hl <| (algebraMap k (SeparableClosure k)).injective (by simpa using h)⟩
  exact rationalTateCohomologyEquiv k (SeparableClosure k) l n

end TruthMines.Core.NumberTheory.PadicHodge
