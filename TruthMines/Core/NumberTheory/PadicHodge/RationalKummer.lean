module

public import TruthMines.Core.NumberTheory.PadicHodge.TateRankOne
public import TruthMines.Core.NumberTheory.PadicHodge.RationalTateLattice
public import TruthMines.Core.NumberTheory.PadicHodge.AdicKummerLinear
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousH1Localization

/-!
# Rational continuous Galois Kummer theory

For every field of characteristic different from the coefficient
prime, the actual rational Tate representation is obtained by tensoring
the compatible-root integral lattice with the adic field. Continuous
degree-one Galois cohomology commutes with this localization, and the
canonical integral Kummer equivalence is linear over the adic integers.
Composing these equivalences gives the classical rational Kummer
isomorphism with the tensor of the full unit-power completion.

The localization step is the degree-one instance of Neukirch--Schmidt--
Wingberg, *Cohomology of Number Fields*, 2.7.11. The proof uses compactness
of the actual absolute Galois group and the uniform denominator lemma
on continuous cocycles; no finiteness of the base-field unit quotient
or replacement of the coefficient by a discrete representation is
assumed.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic TensorProduct nonZeroDivisors
open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] [IsSepClosed L]
variable [IsSepClosure K L] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : L)]

local notation "T" => integralTateAdicRep K L ℓ
local notation "V" => rationalTateRep K L ℓ
local notation "j" => rationalTateInclusion K L ℓ
local notation "hx" => integralTateAdicRep_action_continuous K L ℓ
local notation "hy" => rationalTateRep_action_continuous K L ℓ

/-- The integral coordinate associated with a compatible primitive
tower in the actual separable closure. -/
def absoluteTateCoordinate : (integralTateAdicRep K L ℓ : Type) ≃L[ℤ_[ℓ]] ℤ_[ℓ] :=
  (primitiveTateEquiv K L ℓ (NeZero.ne (ℓ : L))).symm

/-- The actual lattice-induced map of continuous cohomology classes. -/
def rationalTateClassMap :=
  scalarClassMap (X := T) (Y := V) j
    (rationalTateInclusion_isEmbedding K L ℓ (absoluteTateCoordinate K L ℓ)).continuous
    (rationalTateInclusion_equivariant K L ℓ)

/-- Localization on native continuous H¹ of the genuine Tate coefficient.
The map is induced by the actual lattice inclusion. -/
def rationalTateH1Equiv :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] (continuousCohomology 1 T : Type) ≃ₗ[ℚ_[ℓ]] continuousCohomology 1 V :=
  let e := absoluteTateCoordinate K L ℓ
  let hj := rationalTateInclusion_isEmbedding K L ℓ e
  ((topologicalH1Comparison T hx).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).trans
    ((scalarClassLocalization (X := T) (Y := V) j hj.continuous
      (rationalTateInclusion_equivariant K L ℓ) hj.injective hj.isInducing
      (fun z => rationalTate_uniform_denominator K L ℓ e (fun g => z.val g) z.prop)
      (rationalTate_point_denominator K L ℓ e)).trans
      (topologicalH1Comparison V hy).symm)

/-- Pure tensors are sent to scalar multiples of the class induced by
the actual coefficient inclusion. -/
theorem rationalTateH1Equiv_tmul (a : ℚ_[ℓ]) (x : continuousCohomology 1 T) :
    rationalTateH1Equiv K L ℓ (a ⊗ₜ x) =
      a • (topologicalH1Comparison V hy).symm
        (rationalTateClassMap K L ℓ (topologicalH1Comparison T hx x)) := by
  simp only [rationalTateH1Equiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    scalarClassLocalization_tmul, map_smul, rationalTateClassMap]

/-- The canonical rational Kummer isomorphism with the actual tensor
rationalization of the unit-power completion. -/
def rationalKummerEquiv :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] unitPowerCompletion K ℓ ≃ₗ[ℚ_[ℓ]] continuousCohomology 1 V :=
  ((adicKummerLinearEquiv K ℓ L (NeZero.ne (ℓ : L))).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).trans
    (rationalTateH1Equiv K L ℓ)

theorem rationalKummerEquiv_tmul (a : ℚ_[ℓ]) (x : unitPowerCompletion K ℓ) :
    rationalKummerEquiv K L ℓ (a ⊗ₜ x) =
      a • (topologicalH1Comparison V hy).symm
        (rationalTateClassMap K L ℓ
          (topologicalH1Comparison T hx (adicKummerLinearEquiv K ℓ L (NeZero.ne (ℓ : L)) x))) := by
  simp only [rationalKummerEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    rationalTateH1Equiv_tmul]

/-- Rational Kummer theory in the actual absolute Galois group of any
field, for every prime different from its characteristic. -/
def absoluteRationalKummerEquiv (k : Type) [Field k] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) :
    ℚ_[l] ⊗[ℤ_[l]] unitPowerCompletion k l ≃ₗ[ℚ_[l]]
      continuousCohomology 1 (rationalTateRep k (SeparableClosure k) l) := by
  let : NeZero (l : SeparableClosure k) :=
    ⟨fun h => hl <| (algebraMap k (SeparableClosure k)).injective (by simpa using h)⟩
  exact rationalKummerEquiv k (SeparableClosure k) l

end TruthMines.Core.NumberTheory.PadicHodge
