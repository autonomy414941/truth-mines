import CasselsUnramifiedRelativeInvariantScratch
import CasselsRationalCircleTorsionScratch

open TruthMines.Core.NumberTheory.Arith.Local
open IsLocalRing CasselsRelativeLocalCharacterScratch
open CasselsUnramifiedRelativeInvariantScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedRationalInvariantScratch

variable {B T : Type} [NontriviallyNormedField B] [CompleteSpace B] [IsUltrametricDist B]
variable [NormedField T] [IsUltrametricDist T] [NormedAlgebra B T]
variable [FiniteDimensional B T] [IsGalois B T] [IsCyclic Gal(T/B)]
variable [IsDiscreteValuationRing (integers B)] [IsDiscreteValuationRing (integers T)]
variable (τ : integers B) (hτ : Irreducible τ)
variable (hm : (maximalIdeal (integers B)).map (algebraMap (integers B) (integers T)) =
  maximalIdeal (integers T))
variable (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g)

omit [NontriviallyNormedField B] [CompleteSpace B] [IsUltrametricDist B]
  [NormedField T] [IsUltrametricDist T] [NormedAlgebra B T] [FiniteDimensional B T] [IsGalois B T]
  [IsCyclic Gal(T/B)] [IsDiscreteValuationRing (integers B)] [IsDiscreteValuationRing (integers T)] in
abbrev uniformizerUnit : Bˣ := Units.mk0 (τ : B) (fun h => hτ.ne_zero (Subtype.ext h))

omit [CompleteSpace B] [NormedField T] [IsUltrametricDist T] [NormedAlgebra B T]
  [FiniteDimensional B T] [IsGalois B T] [IsCyclic Gal(T/B)] [IsDiscreteValuationRing (integers T)] in
theorem uniformizer_zpow_order (m : ℤ) :
    normalizedOrder τ hτ (uniformizerUnit τ hτ ^ m) = m := by
  apply normalizedOrder_eq_of_norm τ hτ
  rw [Units.val_zpow_eq_zpow_val,norm_zpow]
  rfl

include hm in
/-- The uniformizer class generates the genuine finite relative H²,
by the valuation isomorphism and the finite local norm index. -/
theorem uniformizer_class_add_generator
    (hsize : Nat.card (relativeH2 B T) = Module.finrank B T) (y : relativeH2 B T) :
    ∃ m : ℤ, m • (relativeClassMul B T g hg (uniformizerUnit τ hτ)).toAdd = y := by
  let f := unramifiedRelativeValClass τ hτ hm g hg
  obtain ⟨m,hm'⟩ := ZMod.intCast_surjective (f (Multiplicative.ofAdd y)).toAdd
  have huv : f (relativeClassMul B T g hg (uniformizerUnit τ hτ ^ m)) = f (Multiplicative.ofAdd y) := by
    change unramifiedRelativeValClass τ hτ hm g hg
      (relativeClassMul B T g hg (uniformizerUnit τ hτ ^ m)) = _
    rw [unramifiedRelativeValClass_apply]
    apply congrArg Multiplicative.ofAdd
    rw [uniformizer_zpow_order τ hτ m]
    exact hm'
  have he := (unramifiedRelativeValClass_bijective τ hτ hm g hg hsize).1 huv
  rw [map_zpow] at he
  exact ⟨m,congrArg Multiplicative.toAdd he⟩

/-- Rational-valued normalization on the native finite H² group, ready
to glue on the positive-degree unramified tower. -/
def unramifiedInvariantIntoRationalModIntegers :
    relativeH2 B T →+ rationalModIntegers :=
  let : NeZero (Module.finrank B T) := ⟨Module.finrank_pos.ne'⟩
  (finiteInvariantIntoRationalModIntegers (Module.finrank B T)).comp
    ((unramifiedRelativeValClass τ hτ hm g hg).toAdditive)

include hm in
theorem unramifiedInvariant_eval (a : Bˣ) :
    unramifiedInvariantIntoRationalModIntegers τ hτ hm g hg ((relativeClassMul B T g hg a).toAdd) =
      rationalClass ((normalizedOrder τ hτ a : ℚ) / (Module.finrank B T : ℚ)) := by
  let : NeZero (Module.finrank B T) := ⟨Module.finrank_pos.ne'⟩
  change finiteInvariantIntoRationalModIntegers _
    (unramifiedRelativeValClass τ hτ hm g hg (relativeClassMul B T g hg a)).toAdd = _
  rw [unramifiedRelativeValClass_apply]
  exact finiteInvariantIntoRationalModIntegers_intCast _ _

include hm in
theorem unramifiedInvariant_uniformizer :
    unramifiedInvariantIntoRationalModIntegers τ hτ hm g hg
      ((relativeClassMul B T g hg (uniformizerUnit τ hτ)).toAdd) =
      rationalClass ((1 : ℚ) / (Module.finrank B T : ℚ)) := by
  have hv := uniformizer_zpow_order (B := B) τ hτ 1
  rw [zpow_one] at hv
  rw [unramifiedInvariant_eval,hv,Int.cast_one]

#print axioms uniformizer_class_add_generator
#print axioms unramifiedInvariant_uniformizer

end CasselsUnramifiedRationalInvariantScratch
