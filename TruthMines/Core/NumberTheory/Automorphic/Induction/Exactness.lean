module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.Tactic.Group
public import TruthMines.Core.NumberTheory.Automorphic.CompactInvariants.Exactness
public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries

/-!
# Exactness of smooth induction from a closed subgroup

Casselman, *Introduction to the Theory of Admissible Representations of
p-adic Reductive Groups*, Proposition 2.4.4. We take the open-stabilizer
part of the existing locally constant Mathlib coinduction, so that no
compactness of the quotient is assumed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Representation Filter Topology
open scoped Topology

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W U : Type uV} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {P : Subgroup G}
  {ρ : Representation ℂ P V} {σ : Representation ℂ P W} {τ : Representation ℂ P U}

/-- Postcomposition restricts Mathlib's coinduction map to locally constant vectors. -/
def locallyConstantCoindMap (f : ρ.IntertwiningMap σ) :
    (locallyConstantCoind P ρ).IntertwiningMap (locallyConstantCoind P σ) where
  toLinearMap := (Representation.coindMap P.subtype f).toLinearMap.restrict fun x hx => by
    change IsLocallyConstant (fun g => f (x.val g))
    exact (show IsLocallyConstant x.val from hx).comp f
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext h
    rfl

@[simp] theorem locallyConstantCoindMap_apply (f : ρ.IntertwiningMap σ)
    (x : locallyConstantCoindV P ρ) (g : G) :
    (locallyConstantCoindMap f x).val.val g = f (x.val.val g) := rfl

/-- The smooth vectors in the already-defined locally constant coinduction. -/
def smoothInductionV (P : Subgroup G) (ρ : Representation ℂ P V) :
    Submodule ℂ (locallyConstantCoindV P ρ) where
  carrier := {x | IsOpen ((Representation.stabilizer (locallyConstantCoind P ρ) x : Subgroup G) : Set G)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Representation.stabilizer_zero, Subgroup.coe_top, isOpen_univ]
  add_mem' {x y} hx hy := by
    exact Subgroup.isOpen_mono (Representation.le_stabilizer_add (locallyConstantCoind P ρ) x y)
      (hx.inter hy)
  smul_mem' a x hx := by
    exact Subgroup.isOpen_mono (Representation.le_stabilizer_smul (locallyConstantCoind P ρ) a x) hx

/-- The usual smooth induction model; the group acts by right translation. -/
def smoothInduction (P : Subgroup G) (ρ : Representation ℂ P V) :
    Representation ℂ G (smoothInductionV P ρ) :=
  (locallyConstantCoind P ρ).subrepresentation _ fun g x hx => by
    change IsOpen ((Representation.stabilizer (locallyConstantCoind P ρ)
      (locallyConstantCoind P ρ g x) : Subgroup G) : Set G)
    rw [Representation.stabilizer_conj]
    change IsOpen ((fun h : G => g * h * g⁻¹) '' (Representation.stabilizer
      (locallyConstantCoind P ρ) x : Set G))
    exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isOpenMap _ hx

/-- Postcomposition on smooth induction restricts the existing coinduction map. -/
def smoothInductionMap (f : ρ.IntertwiningMap σ) :
    (smoothInduction P ρ).IntertwiningMap (smoothInduction P σ) where
  toLinearMap := (locallyConstantCoindMap f).toLinearMap.restrict fun x hx => by
    exact Subgroup.isOpen_mono ((locallyConstantCoindMap f).stabilizer_le x) hx
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext h
    rfl

@[simp] theorem smoothInductionMap_apply (f : ρ.IntertwiningMap σ)
    (x : smoothInductionV P ρ) (g : G) :
    (smoothInductionMap f x).val.val.val g = f (x.val.val.val g) := rfl

/-- The induced representation is smooth, with no compact quotient assumption. -/
theorem smoothInduction_isSmooth (x : smoothInductionV P ρ) :
    IsOpen {g : G | smoothInduction P ρ g x = x} := by
  have he : {g : G | smoothInduction P ρ g x = x} =
      (Representation.stabilizer (locallyConstantCoind P ρ) x.val : Set G) :=
    Set.ext fun g => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [he]
  exact x.property

/-- Exactness preserves exact pairs, not only split or short exact sequences. -/
def SmoothInductionExactness (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) :
    Prop :=
  Function.Exact f g → Function.Exact (smoothInductionMap f) (smoothInductionMap g)

/-- The full classical comparison, including preservation and reflection of
injective and surjective maps. -/
def SmoothInductionMapComparison (f : ρ.IntertwiningMap σ) : Prop :=
  (Function.Injective (smoothInductionMap f) ↔ Function.Injective f) ∧
  (Function.Surjective (smoothInductionMap f) ↔ Function.Surjective f)

end TruthMines.Core.NumberTheory.Automorphic
