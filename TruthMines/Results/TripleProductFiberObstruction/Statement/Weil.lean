/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Artin.Euler
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A tame Weil quotient and its two-dimensional monomial parameters

At 19 the quotient with inertia of order five and Frobenius of order four has the
dicyclic presentation with inertia generator a² and Frobenius x. The inertia eigenvalues
on the induced plane are ζ and ζ⁻¹. Frobenius exchanges the two lines with scalar z.
Here z ranges over all fourth roots and the inducing character has unramified value z².
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open QuaternionGroup
open TruthMines.Core.NumberTheory

abbrev Tame := QuaternionGroup 5

scoped instance : TopologicalSpace Tame := ⊥
scoped instance : DiscreteTopology Tame := ⟨rfl⟩

def inertia : Subgroup Tame := Subgroup.zpowers (a 2)

def frob : Tame := xa 0

theorem frob_normalizes : frob ∈ Subgroup.normalizer (inertia : Set Tame) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have step (g : Tame) (hg : MulAut.conj g (a 2) = (a 2)⁻¹)
      (w : Tame) (hw : w ∈ inertia) : g * w * g⁻¹ ∈ inertia := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    change MulAut.conj g ((a 2 : Tame) ^ n) ∈ inertia
    rw [map_zpow, hg, inv_zpow]
    exact inertia.inv_mem (inertia.zpow_mem (Subgroup.mem_zpowers _) n)
  constructor
  · exact step frob (by decide) h
  · intro hh
    simpa [mul_assoc] using step frob⁻¹ (by decide) _ hh

abbrev Quartic := {z : ℂ // z ^ 4 = 1}

def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

def radial (z : Quartic) (j : ZMod (2 * 5)) : ℂ :=
  (z.val ^ 2 * zeta ^ 3) ^ j.val

theorem zeta_five : zeta ^ 5 = 1 := by
  simpa [zeta] using (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one

theorem radial_five (z : Quartic) : radial z 5 = z.val ^ 2 := by
  unfold radial
  rw [show (5 : ZMod (2 * 5)).val = 5 by decide, mul_pow, pow_right_comm zeta,
    zeta_five, one_pow, mul_one, ← pow_mul]
  rw [pow_eq_pow_mod _ z.property]

theorem radial_add (z : Quartic) (j k : ZMod (2 * 5)) :
    radial z (j + k) = radial z j * radial z k := by
  have h : (z.val ^ 2 * zeta ^ 3) ^ (2 * 5) = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_eq_pow_mod _ z.property,
      pow_eq_pow_mod _ zeta_five]
    norm_num
  unfold radial
  rw [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]

abbrev Plane := ℂ × ℂ

/-- Matrix of the two-dimensional parameter on the two inertia lines. -/
def planeAction (z : Quartic) : Tame → Module.End ℂ Plane
  | a j => LinearMap.prodMap (radial z j • LinearMap.id) (radial z (-j) • LinearMap.id)
  | xa j => (LinearMap.prod ((z.val * radial z (-j)) • LinearMap.snd ℂ ℂ ℂ)
      ((z.val * radial z j) • LinearMap.fst ℂ ℂ ℂ))

theorem plane_mul (z : Quartic) (g h : Tame) :
    planeAction z (g * h) = planeAction z g * planeAction z h := by
  have hneg : -(5 : ZMod (2 * 5)) = 5 := by decide
  have hcast : (↑(5 : ℕ) : ZMod (2 * 5)) = 5 := by decide
  rcases g with j | j <;> rcases h with k | k <;>
    apply LinearMap.ext <;> intro v <;> apply Prod.ext <;>
    simp only [a_mul_a, xa_mul_a, a_mul_xa, xa_mul_xa, planeAction, hcast, sub_eq_add_neg,
      neg_add, neg_neg, hneg, radial_add, radial_five, Module.End.mul_apply,
      LinearMap.prod_apply, Function.prod, LinearMap.prodMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul] <;> ring

def plane (z : Quartic) : Representation ℂ Tame Plane where
  toFun := planeAction z
  map_one' := by
    change planeAction z (a 0) = 1
    apply LinearMap.ext
    intro v
    simp [planeAction, radial, -QuaternionGroup.a_zero]
  map_mul' := plane_mul z

/-- The first GL₄ input, two copies of the same induced parameter. -/
def first (z : Quartic) : Artin ℂ Tame where
  V := Plane × Plane
  ρ := (plane z).prod (plane z)
  isOpen_ker := isOpen_discrete _

end TruthMines.Results.TripleProductFiberObstruction
