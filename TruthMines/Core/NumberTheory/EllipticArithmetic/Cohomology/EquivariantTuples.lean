/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.Algebra.Homology.Opposite

@[expose] public noncomputable section

open CategoryTheory Opposite SimplexCategory AlgebraicTopology
open scoped Simplicial

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k H : Type u} [CommRing k] [Group H]
variable (A : Rep.{u} k H)

/-- The actual module of equivariant locally constant functions on tuples. -/
def equivariantTupleSubmodule (X : Type u) [TopologicalSpace X] [MulAction H X]
    (n : ℕ) : Submodule k ((Fin (n+1) → X) → A) where
  carrier := {f | IsLocallyConstant f ∧ ∀ h v, f (fun i => h • v i) = A.ρ h (f v)}
  add_mem' {f g} hf hg := ⟨hf.1.comp₂ hg.1 (·+·), fun h v => by
    change f (fun i => h • v i) + g (fun i => h • v i) = A.ρ h (f v + g v)
    rw [hf.2, hg.2, map_add]⟩
  zero_mem' := ⟨IsLocallyConstant.const _, fun _ _ => by simp⟩
  smul_mem' c f hf := ⟨hf.1.comp (c • ·), fun h v => by
    change c • f (fun i => h • v i) = A.ρ h (c • f v)
    rw [hf.2, map_smul]⟩

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction H X] [MulAction H Y] [MulAction H Z]

/-- Pull back a tuple cochain along any continuous equivariant map of tuples. -/
def equivariantTuplePullback {m n : ℕ}
    (F : (Fin (m+1) → X) → (Fin (n+1) → Y)) (hF : Continuous F)
    (he : ∀ (h : H) v, F (fun i => h • v i) = fun i => h • F v i) :
    equivariantTupleSubmodule A Y n →ₗ[k] equivariantTupleSubmodule A X m where
  toFun f := ⟨f.val ∘ F, f.prop.1.comp_continuous hF, fun h v => by
    change f.val (F (fun i => h • v i)) = A.ρ h (f.val (F v))
    rw [he, f.prop.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The simplicial object in the opposite module category consisting of
equivariant locally constant tuple cochains and index precomposition. -/
def equivariantTupleSimplicial (X : Type u) [TopologicalSpace X] [MulAction H X] :
    SimplicialObject (ModuleCat.{u} k)ᵒᵖ where
  obj n := op (ModuleCat.of k (equivariantTupleSubmodule A X (unop n).len))
  map {m n} φ := (ModuleCat.ofHom (equivariantTuplePullback A
    (fun v i => v (φ.unop i)) (continuous_pi fun i => continuous_apply (φ.unop i))
    (fun _ _ => rfl))).op
  map_id n := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext f : 1
    apply Subtype.ext
    rfl
  map_comp φ ψ := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext f : 1
    apply Subtype.ext
    rfl

/-- An equivariant continuous map induces simplicial pullback (in the opposite category). -/
def equivariantTupleMap (f : X → Y) (hf : Continuous f)
    (he : ∀ (h : H) x, f (h • x) = h • f x) :
    equivariantTupleSimplicial A X ⟶ equivariantTupleSimplicial A Y where
  app n := (ModuleCat.ofHom (equivariantTuplePullback A
    (fun v i => f (v i)) (continuous_pi fun i => hf.comp (continuous_apply i))
    (fun h v => funext fun i => he h (v i)))).op
  naturality m n φ := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    rfl

@[simp] theorem equivariantTupleMap_id :
    equivariantTupleMap A (id : X → X) continuous_id (fun _ _ => rfl) = 𝟙 _ := by
  ext n : 1
  apply Quiver.Hom.unop_inj
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  rfl

theorem equivariantTupleMap_comp (f : X → Y) (g : Y → Z) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ (h : H) x, f (h • x) = h • f x) (he' : ∀ (h : H) y, g (h • y) = h • g y) :
    equivariantTupleMap A f hf he ≫ equivariantTupleMap A g hg he' =
      equivariantTupleMap A (g ∘ f) (hg.comp hf) (fun h x => by rw [Function.comp_apply, he, he']; rfl) := by
  ext n : 1
  apply Quiver.Hom.unop_inj
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
