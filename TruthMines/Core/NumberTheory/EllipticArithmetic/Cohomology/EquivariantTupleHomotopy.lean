/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.EquivariantTuples
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TuplePrism

@[expose] public noncomputable section

open CategoryTheory Opposite SimplexCategory AlgebraicTopology
open scoped Simplicial

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k H : Type u} [CommRing k] [Group H]
variable (A : Rep.{u} k H)
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction H X] [MulAction H Y]

variable (f g : X → Y) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ (h : H) x, f (h • x) = h • f x)
    (he' : ∀ (h : H) x, g (h • x) = h • g x)

include hf hg in
theorem tuplePrism_continuous {n : ℕ} (i : Fin (n+1)) : Continuous (tuplePrism f g i) := by
  apply continuous_pi
  intro j
  unfold tuplePrism
  split
  · exact hf.comp (continuous_apply _)
  · exact hg.comp (continuous_apply _)

omit [TopologicalSpace X] [TopologicalSpace Y] in
include he he' in
theorem tuplePrism_equivariant {n : ℕ} (i : Fin (n+1))
    (s : H) (v : Fin (n+1) → X) :
    tuplePrism f g i (fun j => s • v j) = fun j => s • tuplePrism f g i v j := by
  funext a
  unfold tuplePrism
  split <;> simp_all

/-- The genuine simplex prism gives a simplicial homotopy between the
pullbacks along any two continuous equivariant maps. -/
def equivariantTupleHomotopy :
    SimplicialObject.Homotopy (equivariantTupleMap A f hf he)
      (equivariantTupleMap A g hg he') where
  h i := (ModuleCat.ofHom (equivariantTuplePullback A (tuplePrism f g i)
    (tuplePrism_continuous f g hf hg i)
    (tuplePrism_equivariant f g he he' i))).op
  h_zero_comp_δ_zero n := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change c.val (tuplePrism f g 0 v ∘ (0 : Fin (n+2)).succAbove) = c.val (g ∘ v)
    rw [tuplePrism_face_zero]
  h_last_comp_δ_last n := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change c.val (tuplePrism f g (Fin.last n) v ∘ (Fin.last (n+1)).succAbove) =
      c.val (f ∘ v)
    rw [tuplePrism_face_last]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change c.val (tuplePrism f g j.succ v ∘ i.castSucc.succAbove) =
      c.val (tuplePrism f g j (v ∘ i.succAbove))
    rw [tuplePrism_face_before f g v i j hij]
  h_succ_comp_δ_castSucc_succ j := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change c.val (tuplePrism f g j.succ v ∘ j.castSucc.succ.succAbove) =
      c.val (tuplePrism f g j.castSucc v ∘ j.castSucc.succ.succAbove)
    rw [tuplePrism_face_middle]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change c.val (tuplePrism f g j.castSucc v ∘ i.succ.succAbove) =
      c.val (tuplePrism f g j (v ∘ i.succAbove))
    rw [tuplePrism_face_after f g v i j hji]
  h_comp_σ_castSucc_of_le i j hij := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change c.val (tuplePrism f g j v ∘ i.castSucc.predAbove) =
      c.val (tuplePrism f g j.succ (v ∘ i.predAbove))
    rw [tuplePrism_degeneracy_before f g v i j hij]
  h_comp_σ_succ_of_lt i j hji := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change c.val (tuplePrism f g j v ∘ i.succ.predAbove) =
      c.val (tuplePrism f g j.castSucc (v ∘ i.predAbove))
    rw [tuplePrism_degeneracy_after f g v i j hji]

/-- The ordinary cochain complex obtained from the genuine equivariant tuple object. -/
abbrev equivariantTupleComplex (X : Type u) [TopologicalSpace X] [MulAction H X] :
    CochainComplex (ModuleCat.{u} k) ℕ :=
  ((alternatingFaceMapComplex (ModuleCat.{u} k)ᵒᵖ).obj (equivariantTupleSimplicial A X)).unop

abbrev equivariantTupleComplexMap :
    equivariantTupleComplex A Y ⟶ equivariantTupleComplex A X :=
  ((HomologicalComplex.unopFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ)).map
    (((alternatingFaceMapComplex (ModuleCat.{u} k)ᵒᵖ).map
      (equivariantTupleMap A f hf he)).op))

/-- The prism chain homotopy, using the existing simplicial chain-homotopy theorem. -/
def equivariantTupleComplexHomotopy :
    Homotopy (equivariantTupleComplexMap A f hf he)
      (equivariantTupleComplexMap A g hg he') :=
  (equivariantTupleHomotopy A f g hf hg he he').toChainHomotopy.unop

set_option backward.isDefEq.respectTransparency false in
/-- The actual alternating cochain differential is deletion of one tuple vertex. -/
theorem equivariantTupleComplex_d_apply (X : Type u) [TopologicalSpace X] [MulAction H X]
    (n : ℕ) (c : equivariantTupleSubmodule A X n) (v : Fin (n+2) → X) :
    ((equivariantTupleComplex A X).d n (n+1) c).val v =
      ∑ i : Fin (n+2), (-1 : ℤ)^(i : ℕ) • c.val (v ∘ i.succAbove) := by
  change ((((alternatingFaceMapComplex (ModuleCat.{u} k)ᵒᵖ).obj
    (equivariantTupleSimplicial A X)).d (n+1) n).unop c).val v = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, CategoryTheory.unop_sum]
  simp only [CategoryTheory.unop_zsmul, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  let ev : equivariantTupleSubmodule A X (n+1) →+ A :=
    { toFun := fun a => a.val v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i : Fin (n+2), (-1 : ℤ)^(i : ℕ) •
    (((equivariantTupleSimplicial A X).δ i).unop c)) = _
  rw [map_sum]
  simp only [map_zsmul]
  rfl

@[simp] theorem equivariantTupleComplexMap_id :
    equivariantTupleComplexMap A (id : X → X) continuous_id (fun _ _ => rfl) = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  rfl

variable {Z : Type u} [TopologicalSpace Z] [MulAction H Z]

/-- Pullback on the actual alternating complex composes contravariantly. -/
theorem equivariantTupleComplexMap_comp (f : X → Y) (g : Y → Z)
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ (h : H) x, f (h • x) = h • f x)
    (he' : ∀ (h : H) y, g (h • y) = h • g y) :
    equivariantTupleComplexMap A g hg he' ≫ equivariantTupleComplexMap A f hf he =
      equivariantTupleComplexMap A (g ∘ f) (hg.comp hf)
        (fun h x => by rw [Function.comp_apply, he, he']; rfl) := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
