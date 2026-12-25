/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.VectorAffineZeroSection
public import TruthMines.Core.Geometry.EtaleMotives.RelativeQuotientTwist
/-! # The inclusion of closed linear subbundles and the projective completion -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
open Projectivization Relative
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def augmentedMap (q : E ⟶ F) : augmented E ⟶ augmented F := biprod.map q (𝟙 _)
instance (q : E ⟶ F) [Epi q] : Epi (augmentedMap q) := by
  delta augmentedMap
  infer_instance

private def augIndex (A : Quotient.Index E F e f) : Quotient.Index (augmented E) (augmented F) (e+1) (f+1) :=
  ⟨augmentOpen E e A.tgt,(augmentOpen F f A.src).property⟩

private theorem augmentedMap_scalar (q : E ⟶ F) (U : X.Opens) :
    Quotient.sections (augmentedMap q) U ((augmentedSections E U).symm (0,1)) =
      (augmentedSections F U).symm (0,1) := by
  let L := SheafOfModules.unit X.ringCatSheaf
  have hv (M : X.Modules) : (augmentedSections M U).symm (0,1) =
    (biprod.inr : L ⟶ augmented M).val.app (op U) (1 : Γ(X,U)) := by
    change (biprod.inl : M ⟶ augmented M).val.app (op U) 0 + _ = _
    rw [map_zero,zero_add]
  rw [hv E,hv F]
  change ((biprod.inr : L ⟶ augmented E) ≫ biprod.map q (𝟙 L)).val.app (op U) (1 : Γ(X,U)) = _
  rw [biprod.inr_map,Category.id_comp]

variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f) (q : E ⟶ F) [Epi q]
local notation "heA" => augmented_hasLocalFrames E e he
local notation "hfA" => augmented_hasLocalFrames F f hf
local notation "Q" => Projectivization.Quotient.map heA hfA (augmentedMap q)
local notation "oE" => affineEmbedding E e he
local notation "oF" => affineEmbedding F f hf

private theorem chart_affine_preimage (A : Quotient.Index E F e f)
    (x : affineProjectivization Γ(X,A.tgt.val.val) Γ(augmented F,A.tgt.val.val)) :
    Quotient.chart heA hfA (augmentedMap q) (augIndex A) x ∈ (openOn E e A.tgt).opensRange ↔
    x ∈ (openOn F f A.src).opensRange := by
  rw [openOn_range,openOn_range]
  change x ∈ Proj.basicOpen _ (linearGraded (Quotient.sections (augmentedMap q) A.tgt.val.val)
    (scalarCoordinate (augmentedSections E A.tgt.val.val))) ↔ _
  rw [scalarCoordinate,linearGraded_generator,augmentedMap_scalar]
  rfl

theorem augmentedMap_affine_preimage : Q ⁻¹ᵁ (oE).opensRange = (oF).opensRange := by
  ext x
  obtain ⟨_,⟨A,rfl⟩,hx,_⟩ := Opens.isBasis_iff_nbhd.mp (Quotient.index_basis he hf)
    (Opens.mem_top (completionProjection F f hf x))
  have hx' : x ∈ (completionChart F f hf A.src).opensRange := by
    change x ∈ (chartIn _ _ _ _).opensRange
    rw [chartRange]
    exact hx
  obtain ⟨y,rfl⟩ := hx'
  let B := augIndex A
  let l := Quotient.chart heA hfA (augmentedMap q) B
  have over (z) : Q (completionChart F f hf A.src z) = completionChart E e he A.tgt (l z) :=
    congrArg (fun m : affineProjectivization Γ(X,A.tgt.val.val) Γ(augmented F,A.tgt.val.val) ⟶ completion E e he ↦ m z)
      (Quotient.map_on_chart heA hfA (augmentedMap q) B)
  change Q (completionChart F f hf A.src y) ∈ Set.range oE ↔ completionChart F f hf A.src y ∈ Set.range oF
  rw [over]
  exact (Set.ext_iff.mp (range_of_pullback_square (affineEmbedding_cartesian E e he A.tgt)) (l y)).symm.trans
    ((chart_affine_preimage he hf q A y).trans
      (Set.ext_iff.mp (range_of_pullback_square (affineEmbedding_cartesian F f hf A.src)) y))

/-- The map on ordinary vector bundle total spaces associated contravariantly
with a surjection of sheaves. -/
def affineQuotient : total F f hf ⟶ total E e he :=
  IsOpenImmersion.lift oE (oF ≫ Q) <| by
    rintro _ ⟨v,rfl⟩
    change oF v ∈ Q ⁻¹ᵁ (oE).opensRange
    rw [augmentedMap_affine_preimage he hf q]
    exact ⟨v,rfl⟩

@[reassoc] theorem affineQuotient_square : affineQuotient he hf q ≫ oE = oF ≫ Q :=
  IsOpenImmersion.lift_fac _ _ _

theorem affineQuotient_cartesian : IsPullback (affineQuotient he hf q) oF oE Q :=
  IsOpenImmersion.isPullback _ _ _ _ (affineQuotient_square he hf q).symm (augmentedMap_affine_preimage he hf q)

instance : IsClosedImmersion (affineQuotient he hf q) := by
  rw [←(affineQuotient_cartesian he hf q).isoPullback_hom_fst]
  infer_instance

@[reassoc] theorem affineQuotient_over : affineQuotient he hf q ≫ projection E e he = projection F f hf := by
  rw [←affineEmbedding_over,←Category.assoc,affineQuotient_square,Category.assoc,
    Quotient.map_over, affineEmbedding_over]


omit [Epi q] in
private theorem augmentedMap_components (U : X.Opens) (v : Γ(augmented E,U)) :
    augmentedSections F U (Quotient.sections (augmentedMap q) U v) =
      (Quotient.sections q U (augmentedSections E U v).1,(augmentedSections E U v).2) := by
  ext
  · change (biprod.map q (𝟙 _) ≫ biprod.fst).val.app (op U) v =
      (biprod.fst ≫ q).val.app (op U) v
    rw [biprod.map_fst]
  · change (biprod.map q (𝟙 _) ≫ biprod.snd).val.app (op U) v =
      (biprod.snd : augmented E ⟶ _).val.app (op U) v
    rw [biprod.map_snd,Category.comp_id]

private theorem quotient_open_chart (A : Quotient.Index E F e f) :
    openOn F f A.src ≫ Quotient.chart heA hfA (augmentedMap q) (augIndex A) =
      Spec.map (CommRingCat.ofHom (linearGraded (Quotient.sections q A.tgt.val.val)).toRingHom) ≫ openOn E e A.tgt := by
  let U := A.tgt.val.val
  let g := linearGraded (Quotient.sections (augmentedMap q) U)
  let h := linearGraded (Quotient.sections q U)
  let u := augmentedSections E U
  let v := augmentedSections F U
  have ht : g (scalarCoordinate u) = scalarCoordinate v := by
    rw [scalarCoordinate,linearGraded_generator,augmentedMap_scalar]
    rfl
  have hv (x : SymmetricAlgebra Γ(X,U) Γ(augmented E,U)) : scalarEvaluation v (g x) = h (scalarEvaluation u x) := by
    induction x using SymmetricAlgebra.induction with
    | algebraMap a => rw [linearGraded_scalar,AlgHom.commutes,AlgHom.commutes,linearGraded_scalar]
    | ι w =>
      rw [linearGraded_generator,scalarEvaluation_generator,scalarEvaluation_generator,map_add,linearGraded_generator,linearGraded_scalar]
      rw [show v (Quotient.sections (augmentedMap q) U w) = _ from augmentedMap_components q U w]
    | add x y hx hy => simp only [map_add,hx,hy]
    | mul x y hx hy => simp only [map_mul,hx,hy]
  change (Spec.map (CommRingCat.ofHom (scalarChartMap v)) ≫ Proj.awayι _ _ _ _) ≫ Proj.map g _ =
    Spec.map (CommRingCat.ofHom h.toRingHom) ≫ Spec.map (CommRingCat.ofHom (scalarChartMap u)) ≫ Proj.awayι _ _ _ _
  rw [Category.assoc]
  apply ProjectiveSpace.square_on_away g _ (scalarCoordinate_mem u) (scalarCoordinate_mem v) zero_lt_one ht
  intro n x hx
  exact (scalarChartMap_mk v n (g x) (g.map_mem hx)).trans ((hv x).trans (congrArg h (scalarChartMap_mk u n x hx)).symm)

/-- In actual simultaneous affine frames, V(F)→V(E) is precisely the
affine spectrum of the map of symmetric algebras induced by E→F. -/
theorem affineQuotient_on_chart (A : Quotient.Index E F e f) :
    affineIn F f hf A.src ≫ affineQuotient he hf q =
      Spec.map (CommRingCat.ofHom (linearGraded (Quotient.sections q A.tgt.val.val)).toRingHom) ≫ affineIn E e he A.tgt := by
  apply (cancel_mono oE).mp
  rw [Category.assoc,affineQuotient_square,←Category.assoc,chart_affineEmbedding,Category.assoc,chart_affineEmbedding]
  change (openOn F f A.src ≫ completionChart F f hf A.src) ≫ Q =
    _ ≫ openOn E e A.tgt ≫ completionChart E e he A.tgt
  have hh : completionChart F f hf A.src ≫ Q =
      Quotient.chart heA hfA (augmentedMap q) (augIndex A) ≫ completionChart E e he A.tgt :=
    Quotient.map_on_chart heA hfA (augmentedMap q) (augIndex A)
  rw [Category.assoc,hh,←Category.assoc,quotient_open_chart he hf q A,Category.assoc]

end TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
