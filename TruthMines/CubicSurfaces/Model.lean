import TruthMines.CubicSurfaces.Algebraic
import TruthMines.CubicSurfaces.Nonzero

/-! # Lifting the tuple into a finitely generated field -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith IntermediateField
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} {ι L : Type} [Field L] [CharZero L]

structure Model (F : Form) (z : Slot m → L) (c : Fin m → L) : Prop where
  basis : IsTranscendenceBasis ℚ z
  equation : ∀ i, value F (lift z c i) = 0
  regular : ∀ i, grad F z c i 2 ≠ 0
  nz : ∀ i, c i ≠ 0

def basePoints (z : Slot m → L) (c : Fin m → L) (j : Slot m) : generated z c :=
  ⟨z j, subset_adjoin _ _ (Or.inl (Set.mem_range_self _))⟩

def otherPoints (z : Slot m → L) (c : Fin m → L) (i : Fin m) : generated z c :=
  ⟨c i, subset_adjoin _ _ (Or.inr (Set.mem_range_self _))⟩

lemma generate (z : Slot m → L) (c : Fin m → L) :
    generated (basePoints z c) (otherPoints z c) = ⊤ := by
  let E := generated z c
  apply IntermediateField.map_injective E.val
  erw [generated,IntermediateField.adjoin_map,Set.image_union,← Set.range_comp,← Set.range_comp]
  change E = IntermediateField.map E.val ⊤
  ext x
  rw [IntermediateField.mem_map]
  exact ⟨fun hx => ⟨⟨x,hx⟩,trivial,rfl⟩,fun ⟨y,_,e⟩ => e ▸ y.property⟩

lemma fin_generated (z : Slot m → L) (c : Fin m → L) : Algebra.EssFiniteType ℚ (generated z c) :=
  IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite
    ((Set.finite_range z).union (Set.finite_range c)))

lemma Batch.regular (h : F.IsHomogeneous 3) (w : Batch F m K l n) (i : Fin m) :
    grad F w.coord w.last i 2 ≠ 0 := by
  rw [grad,w.lift_eq,value,cast_scale h.pderiv]
  have hw : ((w.pts i) 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw)) (by
    exact_mod_cast (w.chart i).regular)

lemma model (h : F.IsHomogeneous 3) {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    (hi : AlgebraicIndependent ℚ (coordinates u w)) :
    Model F (basePoints (coordinates u w) (extension u w))
      (otherPoints (coordinates u w) (extension u w)) := by
  let z := coordinates u w
  let c := extension u w
  let E := generated z c
  let φ : E →+* Limit u := E.val.toRingHom
  have he (j) : value F (lift (basePoints z c) (otherPoints z c) j) = 0 := by
    apply φ.injective
    rw [map_zero,map_form,show φ ∘ lift (basePoints z c) (otherPoints z c) j =
      lift z c j from funext (map_lift _ _ _ φ)]
    rw [show value F (lift z c j) = _ from (up_form u w j F).symm]
    exact Ultrafield.mk_eq_zero.mpr (.of_forall fun i => by
      rw [Batch.lift_eq]
      exact frame_zero h ℚ ((w i).chart j).zero)
  have hd (j) : grad F (basePoints z c) (otherPoints z c) j 2 ≠ 0 := by
    intro hz
    have hg := congrArg φ hz
    rw [map_zero,map_grad] at hg
    change value _ (lift z c j) = 0 at hg
    have hh := (up_form u w j (pderiv 2 F)).trans hg
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun i => Batch.regular h (w i) j) hh
  refine ⟨basis_property (AlgebraicIndependent.of_comp E.val hi) (generate z c) he hd,
    he,hd,fun j hz => ?_⟩
  exact extension_ne h hi j ((congrArg φ hz).trans (map_zero φ))

end CubicSurfaces
