/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Monoid

/-! The shared locally constant subrepresentation of native
coinduction over an arbitrary commutative coefficient ring. The original
complex-coefficient definitions and postcomposition map are
generalized without changing their specializations. -/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

section Coinduction

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup V] [Module k V]

/-- The locally constant vectors in Mathlib coinduction. -/
def locallyConstantCoindV (B : Subgroup G) (σ : Representation k B V) :
    Submodule k (Representation.coindV B.subtype σ) where
  carrier := {f | IsLocallyConstant f.val}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' hf hg := hf.comp₂ hg (· + ·)
  smul_mem' a _ hf := hf.comp (a • ·)

/-- Right translation on the locally constant vectors in Mathlib coinduction. -/
def locallyConstantCoind (B : Subgroup G) (σ : Representation k B V) :
    Representation k G (locallyConstantCoindV B σ) :=
  (Representation.coind B.subtype σ).subrepresentation _ fun g _f hf =>
    hf.comp_continuous (continuous_id.mul_const g)

end Coinduction

section Maps

variable {k G V W : Type*} [CommRing k] [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {P : Subgroup G} {ρ : Representation k P V} {σ : Representation k P W}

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

end Maps

end TruthMines.Core.NumberTheory.Automorphic
