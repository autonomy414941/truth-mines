/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteCocycle
public import Mathlib.Algebra.Module.ZMod

/-!
# Finite Kummer images and conjugation

The actual finite Kummer coordinates restrict to a homomorphism on
each subgroup of the representation kernel. Its image is an additive
subgroup, hence a submodule over the coefficient ring ZMod. Conjugation
of kernel elements acts on their coordinates via the genuine torsion
matrix; an element normalizing the subgroup preserves its image.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence
open scoped WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- The existing image subspace is the range of the restricted additive
homomorphism, converted to a ZMod submodule by Mathlib. Its carrier is
definitionally the image of the original subgroup under the coordinates. -/
def finiteKummerImage
    {G I : Type*} [Group G] {W : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    (ρ : G →* GQ)
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (c : G → I → Fin 2 → ZMod N)
    (hc : ∀ g h i,
      c (g * h) i = c g i + (galoisTorsionRep Ψ (ρ g)).val.mulVec (c h i))
    (H : Subgroup G) (hH : ∀ {g : G}, g ∈ H → galoisTorsionRep Ψ (ρ g) = 1) :
    Submodule (ZMod N) (I → Fin 2 → ZMod N) :=
  let f : Additive H →+ (I → Fin 2 → ZMod N) := {
    toFun g := c (Additive.toMul g : H)
    map_zero' := finiteKummerVectors_one ρ Ψ c hc
    map_add' g h :=
      finiteKummerVectors_kernel_add ρ Ψ c hc (Additive.toMul h : H)
        (hH (Additive.toMul g).property) }
  AddSubgroup.toZModSubmodule N
    (f.range.copy (c '' (H : Set G)) (by
      ext w
      change (∃ g ∈ H, c g = w) ↔ ∃ g : Additive H, c (Additive.toMul g : H) = w
      constructor
      · rintro ⟨g, hg, hgw⟩
        exact ⟨Additive.ofMul ⟨g, hg⟩, hgw⟩
      · rintro ⟨g, hg⟩
        exact ⟨(Additive.toMul g : H), (Additive.toMul g).property, hg⟩))

/-- Conjugation of an element in the representation kernel acts on its
Kummer coordinates through the genuine matrix of the conjugating element. -/
theorem finiteKummerVectors_conj
    {G I : Type*} [Group G] {W : WeierstrassCurve ℚ} {N : ℕ} [NeZero N]
    (ρ : G →* GQ)
    (Ψ : (Fin 2 → ZMod N) ≃+ torsionAddSubgroup (W.toAffine⁄qbar) N)
    (c : G → I → Fin 2 → ZMod N)
    (hc : ∀ g h i,
      c (g * h) i = c g i + (galoisTorsionRep Ψ (ρ g)).val.mulVec (c h i))
    (σ : G) {h : G} (hh : galoisTorsionRep Ψ (ρ h) = 1) :
    c (σ * h * σ⁻¹) = fun i ↦ (galoisTorsionRep Ψ (ρ σ)).val.mulVec (c h i) := by
  funext i
  have hc1 := hc (σ * h) σ⁻¹ i
  have hc2 := hc σ h i
  have hh0 : (galoisTorsionRep Ψ (ρ h)).val = 1 := congrArg Units.val hh
  have hc_inv := hc σ σ⁻¹ i
  rw [mul_inv_cancel, finiteKummerVectors_one ρ Ψ c hc] at hc_inv
  have hsum0 : c σ i + (galoisTorsionRep Ψ (ρ σ)).val.mulVec (c σ⁻¹ i) = 0 :=
    hc_inv.symm
  rw [map_mul ρ, map_mul (galoisTorsionRep Ψ), Units.val_mul, hh0,
    Matrix.mul_one, hc2, add_right_comm, hsum0, zero_add] at hc1
  exact hc1

end TruthMines.Core.NumberTheory.EllipticArithmetic
