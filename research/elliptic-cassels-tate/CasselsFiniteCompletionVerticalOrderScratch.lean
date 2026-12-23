import CasselsFiniteCompletionVerticalBaseScratch
import CasselsWeierstrassVerticalPrimitiveBasisScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteCompletionVerticalOrderScratch

open WeierstrassCurve Affine
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open CasselsFiniteCompletionVerticalBaseScratch CasselsWeierstrassGoodReductionRingScratch
open CasselsWeierstrassVerticalTranslationValuationScratch CasselsWeierstrassVerticalPrimitiveBasisScratch
open IsLocalRing
open scoped WithZero

section Generic

variable {K : Type} [Field K]

/-- Use the usual additive order, the negative logarithm of the
normalized multiplicative valuation, on genuine field units. -/
def additiveOrder (v : Valuation K ℤᵐ⁰) : Additive Kˣ →+ ℤ where
  toFun x := -WithZero.log (v x.toMul.val)
  map_zero' := by
    change -WithZero.log (v (1 : K)) = 0
    rw [map_one,WithZero.log_one,neg_zero]
  map_add' x y := by
    change -WithZero.log (v (x.toMul.val * y.toMul.val)) = _
    rw [map_mul,WithZero.log_mul ((map_ne_zero v).2 x.toMul.ne_zero)
      ((map_ne_zero v).2 y.toMul.ne_zero),neg_add]

end Generic

variable {L : Type} [Field L] [NumberField L] (w : FinPlace L)
local notation "F" => Place.Completion (Place.fin w)
local notation "R" => integers F
local notation "k" => res F

variable (u : (Place.Completion (Place.fin w))ˣ) (hu : w.ord u = 1)

local notation "φ" => residue R
local notation "π" => liftCompletionUniformizer w u hu
local notation "hπ" => liftCompletionUniformizer_ne_zero w u hu
local notation "hker" => completion_residue_ker w u hu

variable (W : WeierstrassCurve.Affine (integers (Place.Completion (Place.fin w))))
local notation "G" => Affine.FunctionField (W.map (algebraMap R F))

/-- The vertical valuation restricted to the constant functions is
the original normalized order of the actual completion. -/
theorem verticalValue_scalar (a : Fˣ) :
    letI := completionIntegers_isDVR w
    genericVerticalValuation (K := F) W φ π hπ hker (algebraMap F G a.val) =
      WithZero.exp (-w.ord a) := by
  letI := completionIntegers_isDVR w
  let v := genericVerticalValuation (K := F) W φ π hπ hker
  let b : Fˣ := a * u ^ (-w.ord a)
  have hb : w.ord b = 0 := by
    change w.ord (a * u ^ (-w.ord a)) = 0
    rw [FinPlace.ord_mul,FinPlace.ord_zpow,hu,mul_one,add_neg_cancel]
  have hbn : ‖b.val‖ = 1 := by rw [w.norm_eq,hb,neg_zero,zpow_zero]
  let c : R := ⟨b.val,hbn.le⟩
  have hc : φ c ≠ 0 := by
    rw [ne_eq,Local.residue_eq_zero_iff_norm]
    change ¬ ‖b.val‖ < 1
    rw [hbn]
    exact lt_irrefl 1
  have hnc : specializeCoordinate W φ (algebraMap R W.CoordinateRing c) ≠ 0 := by
    rw [specializeCoordinate_scalar]
    exact (map_ne_zero (algebraMap k (Affine.CoordinateRing (W.map φ)))).2 hc
  have hvb := (genericVerticalValuation_coordinate_eq_one (K := F) W φ π hπ hker
    (algebraMap R W.CoordinateRing c)).2 hnc
  rw [genericCoordinate_scalar] at hvb
  change v (algebraMap F G (b.val)) = 1 at hvb
  rw [show b = a * u ^ (-w.ord a) from rfl,Units.val_mul,Units.val_zpow_eq_zpow_val] at hvb
  have hvu : v (algebraMap F G u.val) = WithZero.exp (-1 : ℤ) :=
    genericVerticalValuation_uniformizer W φ π hπ hker
  rw [map_mul,map_zpow₀,map_mul,map_zpow₀,hvu,← WithZero.exp_zsmul] at hvb
  have hn : (-w.ord a) • (-1 : ℤ) = w.ord a := by simp
  rw [hn,show WithZero.exp (w.ord a) = (WithZero.exp (-w.ord a))⁻¹ by
    rw [WithZero.exp_neg,inv_inv],← div_eq_mul_inv] at hvb
  exact (div_eq_one_iff_eq WithZero.exp_ne_zero).1 hvb

theorem verticalOrder_scalar (a : Fˣ) :
    letI := completionIntegers_isDVR w
    additiveOrder (genericVerticalValuation (K := F) W φ π hπ hker)
      (Additive.ofMul (Units.map (algebraMap F G).toMonoidHom a)) = w.ord a := by
  letI := completionIntegers_isDVR w
  change -WithZero.log (genericVerticalValuation (K := F) W φ π hπ hker
    (algebraMap F G a.val)) = _
  rw [verticalValue_scalar,WithZero.log_exp,neg_neg]

#print axioms verticalValue_scalar
#print axioms verticalOrder_scalar

end CasselsFiniteCompletionVerticalOrderScratch
