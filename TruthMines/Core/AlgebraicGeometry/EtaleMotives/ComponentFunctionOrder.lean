/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComponentStalkOrder
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatDivisorComponents

/-! # Rational functions on the actual components of a flat inverse image

Each generic component dominates an integral base. On a codimension-one
stalk, its quotient-ring equation orders agree with the orders of the
rational function on the actual integral component.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {T X V : Scheme.{u}}

/-- A global generic component of a flat inverse image dominates its integral base. -/
theorem flat_component_generic [IsIntegral X] (j : T ⟶ X) [_root_.AlgebraicGeometry.Flat j]
    (η : genericPoints T) :
    ((pointClosure T η).inclusion ≫ j) (genericPoint (pointClosure T η).carrier) =
      genericPoint X := by
  change j ((pointClosure T η).inclusion _) = _
  rw [pointClosure_generic]
  have h := (image_coheight_le_of_flat j η.val).trans (coheight_eq_zero_of_component_generic η.prop).le
  simpa [genericPoints_eq_singleton] using (mem_genericPoints_iff_coheight_zero (j η.val)).mpr
    (le_antisymm h bot_le)

theorem integral_component_coheight_one (W : IntegralSubscheme T) (w : W.carrier)
    (hW : W.inclusion (genericPoint W.carrier) ∈ genericPoints T) (hz : coheight (W.inclusion w) = 1) :
    coheight w = 1 := by
  have hle := coheight_le_coheight_apply_of_strictMono _ (specializationEmbedding W.inclusion).strictMono w
  refine le_antisymm (hle.trans (le_of_eq hz)) (Order.one_le_iff_ne_zero.mpr ?_)
  intro h0
  have hw : w = genericPoint W.carrier := by
    simpa [genericPoints_eq_singleton] using (mem_genericPoints_iff_coheight_zero w).mpr h0
  rw [hw,coheight_eq_zero_of_component_generic hW] at hz
  exact zero_ne_one hz

/-- The geometric order of a regular, nonzero local equation is its true
principal-quotient length at a codimension-one point. -/
theorem ord_of_local_equation [IsIntegral X] [IsLocallyNoetherian X] {x : X}
    (hx : coheight x = 1) {a : X.presheaf.stalk x} (ha : a ≠ 0) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x =
      ((Ring.ord (X.presheaf.stalk x) a).toNat : ℤ) := by
  let A := X.presheaf.stalk x
  have : Ring.KrullDimLE 1 A := krullDimLE_of_coheight_le hx.le
  have hi := FaithfulSMul.algebraMap_injective A X.functionField
  apply (X.ord_eq_iff hx ((map_ne_zero_iff _ hi).mpr ha)).mpr
  change Ring.ordFrac A (algebraMap A X.functionField a) = _
  rw [Ring.ordFrac_eq_ord A ha]
  apply Ring.ordMonoidWithZeroHom_eq_coe A (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  exact (ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr ha))).symm

/-- Geometric order of an arbitrary quotient of nonzero elements of a
one-dimensional integral stalk, computed by lengths even at singular points. -/
theorem ord_of_local_fraction [IsIntegral X] [IsLocallyNoetherian X] {x : X}
    (hx : coheight x = 1) {a b : X.presheaf.stalk x} (ha : a ≠ 0) (hb : b ≠ 0) :
    X.ord (algebraMap _ X.functionField a / algebraMap _ X.functionField b) x =
      ((Ring.ord (X.presheaf.stalk x) a).toNat : ℤ) - ((Ring.ord (X.presheaf.stalk x) b).toNat : ℤ) := by
  let F := algebraMap (X.presheaf.stalk x) X.functionField
  have hi := FaithfulSMul.algebraMap_injective (X.presheaf.stalk x) X.functionField
  have ha' : F a ≠ 0 := (map_ne_zero_iff _ hi).mpr ha
  have hb' : F b ≠ 0 := (map_ne_zero_iff _ hi).mpr hb
  have h := X.ord_mul (x := x) (div_ne_zero ha' hb') hb'
  rw [div_mul_cancel₀ _ hb'] at h
  calc _ = X.ord (F a) x - X.ord (F b) x := eq_sub_iff_add_eq.mpr h.symm
       _ = _ := congrArg₂ (·-·) (ord_of_local_equation hx ha) (ord_of_local_equation hx hb)

/-- A dominant map between integral schemes is injective on every stalk;
we use the embeddings in their true function fields rather than purity. -/
theorem stalkMap_injective_of_generic [IsIntegral V] [IsIntegral X] (j : V ⟶ X)
    (hj : j (genericPoint V) = genericPoint X) (v : V) : Function.Injective (j.stalkMap v) := by
  intro a b h
  apply FaithfulSMul.algebraMap_injective (X.presheaf.stalk (j v)) X.functionField
  apply (functionFieldMapOfGeneric j hj).hom.injective
  rw [functionFieldMapOfGeneric_algebraMap,functionFieldMapOfGeneric_algebraMap,h]

/-- The component summand of the geometric flat pullback formula expressed
using the full quotient of the ambient stalk. -/
theorem component_order_of_flat_fraction [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian T]
    (j : T ⟶ X) [_root_.AlgebraicGeometry.Flat j] (η : genericPoints T)
    (w : (pointClosure T η).carrier) (hz : coheight ((pointClosure T η).inclusion w) = 1)
    (p : PrimeSpectrum (T.presheaf.stalk ((pointClosure T η).inclusion w)))
    (hp : T.fromSpecStalk ((pointClosure T η).inclusion w) p = η)
    {a b : X.presheaf.stalk (j ((pointClosure T η).inclusion w))} (ha : a ≠ 0) (hb : b ≠ 0) :
    let W := pointClosure T η.val
    let δ := W.inclusion ≫ j
    W.carrier.ord (functionFieldMapOfGeneric δ (flat_component_generic j η)
      (algebraMap _ X.functionField a / algebraMap _ X.functionField b)) w =
      ((Ring.ord (_ ⧸ p.asIdeal) (Ideal.Quotient.mk _ (j.stalkMap _ a))).toNat : ℤ) -
        ((Ring.ord (_ ⧸ p.asIdeal) (Ideal.Quotient.mk _ (j.stalkMap _ b))).toNat : ℤ) := by
  let W := pointClosure T η.val
  let δ := W.inclusion ≫ j
  let hδ := flat_component_generic j η
  have hw := integral_component_coheight_one W w (by rw [pointClosure_generic]; exact η.prop) hz
  have hI := stalkMap_injective_of_generic δ hδ w
  have hpr : T.fromSpecStalk (W.inclusion w) p = W.inclusion (genericPoint W.carrier) :=
    hp.trans (pointClosure_generic _).symm
  let ψ := functionFieldMapOfGeneric δ hδ
  let A := X.presheaf.stalk (δ w)
  have hfrac : ψ (algebraMap A X.functionField a / algebraMap A X.functionField b) =
      algebraMap (W.carrier.presheaf.stalk w) W.carrier.functionField (δ.stalkMap w a) /
      algebraMap (W.carrier.presheaf.stalk w) W.carrier.functionField (δ.stalkMap w b) :=
    (map_div₀ ψ.hom _ _).trans (congrArg₂ (·/·) (functionFieldMapOfGeneric_algebraMap δ hδ w a)
      (functionFieldMapOfGeneric_algebraMap δ hδ w b))
  calc _ = _ := congrArg (fun v ↦ W.carrier.ord v w) hfrac
       _ = _ := ord_of_local_fraction hw ((map_ne_zero_iff _ hI).mpr ha) ((map_ne_zero_iff _ hI).mpr hb)
       _ = _ := by
         rw [show δ.stalkMap w = _ from Scheme.Hom.stalkMap_comp W.inclusion j w]
         exact congrArg₂ (·-·)
           (congrArg (fun z : ℕ∞ ↦ (z.toNat : ℤ)) (component_stalk_order W w p hpr (j.stalkMap _ a))).symm
           (congrArg (fun z : ℕ∞ ↦ (z.toNat : ℤ)) (component_stalk_order W w p hpr (j.stalkMap _ b))).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
