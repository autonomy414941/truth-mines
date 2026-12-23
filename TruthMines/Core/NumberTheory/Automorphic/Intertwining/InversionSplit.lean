/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionStep

/-!
# The genuine product chart and root action in a simple Weyl step

An element of the larger inversion subgroup uniquely factors as an element
of the conjugated old subgroup followed by a transvection. This is a
homeomorphism in the actual local group, with the group law expressed by
the root's conjugation action on the factor for the smaller subgroup.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {F : Type*} [Field F] {n : ℕ} {i j : Fin n}
variable (h : IsSimpleRoot i j) (w : Equiv.Perm (Fin n))
variable (ha : w.symm i < w.symm j)

local notation "s" => Equiv.swap i j
local notation "H₀" => inversionUnipotent F w
local notation "H₁" => inversionUnipotent F (s*w)
local notation "C" => simpleConjugation F i j
local notation "I" => inversionSimpleEmbedding h w ha
local notation "A" => inversionSimpleCoordinate h w
local notation "N" => inversionSimpleSection h w ha

theorem inversionSimpleEmbedding_injective :
    Function.Injective (I : H₀ → H₁) := by
  intro u u' he
  exact Subtype.ext ((simpleConjugation F i j).injective (congrArg Subtype.val he))

/-- Pull a point of the simple-coordinate kernel back to the smaller subgroup. -/
def inversionSimpleKernelPreimage (u : H₁) (hu : A u = 1) : H₀ :=
  ⟨C u.val, (simpleConjugation_mem_step_iff h w ha _).mp (by
    rw [simpleConjugation_involutive]
    exact ⟨u.property,hu⟩)⟩

theorem inversionSimpleEmbedding_kernelPreimage (u : H₁) (hu : A u = 1) :
    I (inversionSimpleKernelPreimage h w ha u hu) = u := by
  exact Subtype.ext (simpleConjugation_involutive u.val)

theorem coord_mul_section_inv (u : H₁) : A (u * (N (A u))⁻¹) = 1 := by
  rw [map_mul, map_inv, inversionSimpleCoordinate_section, mul_inv_cancel]

/-- The actual multiplication chart in the reduced Weyl step, with the
simple field coordinate first. -/
def inversionSimpleSplitEquiv : (F × H₀) ≃ H₁ where
  toFun p := I p.2 * N (Multiplicative.ofAdd p.1)
  invFun u :=
    ⟨(A u).toAdd, inversionSimpleKernelPreimage h w ha (u * (N (A u))⁻¹)
      (coord_mul_section_inv h w ha u)⟩
  left_inv := by
    rintro ⟨x,u⟩
    have hx : A (I u * N (Multiplicative.ofAdd x)) = Multiplicative.ofAdd x := by
      rw [map_mul, inversionSimpleCoordinate_embedding, inversionSimpleCoordinate_section, one_mul]
    apply Prod.ext
    · exact congrArg Multiplicative.toAdd hx
    · apply inversionSimpleEmbedding_injective h w ha
      rw [inversionSimpleEmbedding_kernelPreimage, hx, mul_assoc, mul_inv_cancel, mul_one]
  right_inv := by
    intro u
    change I (inversionSimpleKernelPreimage h w ha (u * (N (A u))⁻¹)
      (coord_mul_section_inv h w ha u)) * N (A u) = u
    rw [inversionSimpleEmbedding_kernelPreimage, mul_assoc, inv_mul_cancel, mul_one]

theorem inversionSimpleSplitEquiv_apply (x : F) (u : H₀) :
    inversionSimpleSplitEquiv h w ha (x,u) = I u * N (Multiplicative.ofAdd x) :=
  rfl

theorem coord_conj_section (x : Multiplicative F) (u : H₀) :
    A ((MulAut.conj (N x)) (I u)) = 1 := by
  change A (N x * I u * (N x)⁻¹) = 1
  rw [map_mul, map_mul, map_inv, inversionSimpleCoordinate_embedding, mul_one, mul_inv_cancel]

/-- Conjugation by the new root, restricted to the transported old subgroup. -/
def inversionSimpleAction (x : F) : H₀ ≃* H₀ := by
  let t := N (Multiplicative.ofAdd x)
  let e := MulAut.conj t
  have h₁ (u : H₀) : A (e (I u)) = 1 := coord_conj_section h w ha _ u
  have h₂ (u : H₀) : A (e.symm (I u)) = 1 := by
    change A (t⁻¹ * I u * t) = 1
    rw [map_mul,map_mul,map_inv,inversionSimpleCoordinate_embedding,mul_one,inv_mul_cancel]
  refine
    { toFun := fun u => inversionSimpleKernelPreimage h w ha (e (I u)) (h₁ u)
      invFun := fun u => inversionSimpleKernelPreimage h w ha (e.symm (I u)) (h₂ u)
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro u
    apply inversionSimpleEmbedding_injective h w ha
    rw [inversionSimpleEmbedding_kernelPreimage,inversionSimpleEmbedding_kernelPreimage,
      MulEquiv.symm_apply_apply]
  · intro u
    apply inversionSimpleEmbedding_injective h w ha
    rw [inversionSimpleEmbedding_kernelPreimage,inversionSimpleEmbedding_kernelPreimage,
      MulEquiv.apply_symm_apply]
  · intro u u'
    apply inversionSimpleEmbedding_injective h w ha
    rw [inversionSimpleEmbedding_kernelPreimage,
      map_mul I (inversionSimpleKernelPreimage h w ha (e (I u)) (h₁ u))
        (inversionSimpleKernelPreimage h w ha (e (I u')) (h₁ u')),
      inversionSimpleEmbedding_kernelPreimage,inversionSimpleEmbedding_kernelPreimage,
      map_mul I,map_mul e]

theorem inversionSimpleEmbedding_action (x : F) (u : H₀) :
    I (inversionSimpleAction h w ha x u) =
      N (Multiplicative.ofAdd x) * I u * (N (Multiplicative.ofAdd x))⁻¹ :=
  inversionSimpleEmbedding_kernelPreimage h w ha _
    (coord_conj_section h w ha (Multiplicative.ofAdd x) u)

theorem inversionSimpleSplitEquiv_mul (x y : F) (u u' : H₀) :
    inversionSimpleSplitEquiv h w ha (x,u) * inversionSimpleSplitEquiv h w ha (y,u') =
      inversionSimpleSplitEquiv h w ha (x+y,u * inversionSimpleAction h w ha x u') := by
  rw [inversionSimpleSplitEquiv_apply,inversionSimpleSplitEquiv_apply,
    inversionSimpleSplitEquiv_apply, map_mul I,inversionSimpleEmbedding_action]
  change _ = _ * N (Multiplicative.ofAdd x * Multiplicative.ofAdd y)
  rw [map_mul N]
  group

section Topology

variable [TopologicalSpace F] [IsTopologicalRing F]

private theorem continuous_inversionSimpleSection :
    Continuous (fun x : F => (N (Multiplicative.ofAdd x)).val) := by
  have hV : Continuous (fun x : F => Matrix.transvection i j x) := by
    apply continuous_matrix
    intro a b
    simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
    by_cases he : i = a ∧ j = b
    · simp only [he]
      exact continuous_const.add continuous_id
    · simp only [he,ite_false,add_zero]
      exact continuous_const
  exact Units.continuous_iff.mpr ⟨hV,hV.comp continuous_neg⟩

private theorem continuous_simpleConjugation : Continuous (C : GeneralLinearGroup (Fin n) F → _) := by
  change Continuous (fun g : GeneralLinearGroup (Fin n) F =>
    Gn.perm F s * g * (Gn.perm F s)⁻¹)
  exact (continuous_const.mul continuous_id).mul_const _

/-- The multiplication chart is a homeomorphism, with the inverse obtained by
reading off the simple root and removing its transvection. -/
def inversionSimpleSplitHomeomorph : F × H₀ ≃ₜ H₁ where
  toEquiv := inversionSimpleSplitEquiv h w ha
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : F × H₀ => C p.2.val * (N (Multiplicative.ofAdd p.1)).val)
    exact (continuous_simpleConjugation.comp (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_inversionSimpleSection h w ha).comp continuous_fst)
  continuous_invFun := by
    have hA : Continuous (fun u : H₁ => (A u).toAdd) := by
      change Continuous (fun u : H₁ => u.val.val i j)
      have hv : Continuous (fun u : H₁ => (u.val.val : Matrix (Fin n) (Fin n) F)) :=
        (Units.continuous_val : Continuous (fun g : GeneralLinearGroup (Fin n) F => g.val)).comp
          continuous_subtype_val
      exact (continuous_apply j).comp ((continuous_apply i).comp hv)
    apply hA.prodMk
    apply continuous_induced_rng.mpr
    change Continuous (fun u : H₁ => C (u.val * ((N (A u)).val)⁻¹))
    exact continuous_simpleConjugation.comp
      (continuous_subtype_val.mul (((continuous_inversionSimpleSection h w ha).comp hA).inv))

/-- The root action is an automorphism in the existing topology of the subgroup. -/
def inversionSimpleActionHomeomorph (x : F) : H₀ ≃ₜ* H₀ where
  toMulEquiv := inversionSimpleAction h w ha x
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun u : H₀ =>
      C ((N (Multiplicative.ofAdd x)).val * C u.val * ((N (Multiplicative.ofAdd x)).val)⁻¹))
    exact continuous_simpleConjugation.comp
      ((continuous_const.mul (continuous_simpleConjugation.comp continuous_subtype_val)).mul_const _)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun u : H₀ =>
      C (((N (Multiplicative.ofAdd x)).val)⁻¹ * C u.val * (N (Multiplicative.ofAdd x)).val))
    exact continuous_simpleConjugation.comp
      ((continuous_const.mul (continuous_simpleConjugation.comp continuous_subtype_val)).mul_const _)

end Topology

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
