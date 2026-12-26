/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Artin.Euler
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A tame Weil quotient with unrestricted unramified parameter

At 19 Frobenius acts on inertia of order five by inversion. Realize the
semidirect product by retaining the Frobenius degree alongside the dihedral
action. No finite-order restriction is made on unramified twists.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open DihedralGroup
open TruthMines.Core.NumberTheory

abbrev Ambient := DihedralGroup 5 × Multiplicative ℤ

scoped instance : TopologicalSpace (DihedralGroup 5) := ⊥
scoped instance : DiscreteTopology (DihedralGroup 5) := ⟨rfl⟩

def i₀ : Ambient := (r 1, 1)
def f₀ : Ambient := (sr 0, Multiplicative.ofAdd 1)

def tameGroup : Subgroup Ambient := Subgroup.closure {i₀, f₀}

abbrev Tame := ↥tameGroup

def tau : Tame := ⟨i₀, Subgroup.subset_closure (by simp)⟩
def frob : Tame := ⟨f₀, Subgroup.subset_closure (by simp)⟩
def inertia : Subgroup Tame := Subgroup.zpowers tau

theorem frob_normalizes : frob ∈ Subgroup.normalizer (inertia : Set Tame) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have step (g : Tame) (hg : MulAut.conj g tau = tau⁻¹)
      (w : Tame) (hw : w ∈ inertia) : g * w * g⁻¹ ∈ inertia := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    change MulAut.conj g (tau ^ n) ∈ inertia
    rw [map_zpow, hg, inv_zpow]
    exact inertia.inv_mem (inertia.zpow_mem (Subgroup.mem_zpowers _) n)
  constructor
  · exact step frob (Subtype.ext (show f₀ * i₀ * f₀⁻¹ = i₀⁻¹ by decide)) h
  · intro hh
    have hi : MulAut.conj frob⁻¹ tau = tau⁻¹ :=
      Subtype.ext (show f₀⁻¹ * i₀ * (f₀⁻¹)⁻¹ = i₀⁻¹ by decide)
    simpa [mul_assoc] using step frob⁻¹ hi _ hh

abbrev Fifth := {ζ : ℂ // IsPrimitiveRoot ζ 5}

def phase (ζ : Fifth) (j : ZMod 5) : ℂ := ζ.val ^ j.val

theorem phase_add (ζ : Fifth) (j k : ZMod 5) :
    phase ζ (j+k) = phase ζ j * phase ζ k := by
  unfold phase
  rw [ZMod.val_add, ← pow_eq_pow_mod _ ζ.property.pow_eq_one, pow_add]

abbrev Plane := ℂ × ℂ

/-- The inducing line and its Frobenius conjugate. -/
def action (ζ : Fifth) : DihedralGroup 5 → Module.End ℂ Plane
  | r j => LinearMap.prodMap (phase ζ j • LinearMap.id) (phase ζ (-j) • LinearMap.id)
  | sr j => LinearMap.prod (phase ζ (-j) • LinearMap.snd ℂ ℂ ℂ)
      (phase ζ j • LinearMap.fst ℂ ℂ ℂ)

def dihedral (ζ : Fifth) : Representation ℂ (DihedralGroup 5) Plane where
  toFun := action ζ
  map_one' := by
    change action ζ (r 0) = 1
    apply LinearMap.ext
    intro v
    simp [action, phase, -r_zero]
  map_mul' := by
    rintro (j|j) (k|k) <;> apply LinearMap.ext <;> intro v <;> apply Prod.ext <;>
      simp only [r_mul_r, sr_mul_r, r_mul_sr, sr_mul_sr, action, sub_eq_add_neg,
        neg_add, neg_neg, phase_add, Module.End.mul_apply, LinearMap.prod_apply, Function.prod,
        LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, smul_eq_mul] <;> ring

def degree (g : Tame) : ℤ := g.val.2.toAdd

def unramified {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Tame V) (b : Circle) : Representation ℂ Tame V where
  toFun g := (b : ℂ) ^ degree g • ρ g
  map_one' := by rw [show degree 1 = 0 from rfl, zpow_zero, one_smul, map_one]
  map_mul' g h := by
    rw [show degree (g * h) = degree g + degree h from rfl,
      zpow_add₀ b.coe_ne_zero, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

def plane (ζ : Fifth) (b : Circle) : Representation ℂ Tame Plane :=
  unramified ((dihedral ζ).comp ((MonoidHom.fst _ _).comp tameGroup.subtype)) b

/-- Direct sum in coordinates, with the same vector space for each summand. -/
def blocks {V ι : Type} [AddCommGroup V] [Module ℂ V] (ρ : ι → Representation ℂ Tame V) :
    Representation ℂ Tame (ι → V) where
  toFun g := LinearMap.pi fun i => (ρ i g).comp (LinearMap.proj i)
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change ρ i 1 (v i) = v i
    rw [map_one, Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext i
    change ρ i (g * h) (v i) = ρ i g (ρ i h (v i))
    rw [map_mul, Module.End.mul_apply]

abbrev Twists := Fin 2 → Circle
abbrev Four := Fin 2 → Plane

def first (ζ : Fifth) (z : Twists) : Artin ℂ Tame where
  V := Four
  ρ := blocks fun i => plane ζ (z i)
  isOpen_ker := isOpen_discrete _

end TruthMines.Results.TripleProductFiberObstruction
