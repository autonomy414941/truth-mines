module
public import TruthMines.Results.DistributedReadoutBarrier.FrameSpan
public import TruthMines.Results.DistributedReadoutBarrier.RootProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A boundary norm bound transfers to the entire physical operator with the same constant. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Frame

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Frame α β} {E : PortTests β} {q : ℕ}


variable {f g : Op β} {a : ℝ}

omit [DecidableEq α] [Fintype α] in
public theorem adj_distance (hf : fᴴ*f = 1) (hg : g*gᴴ = 1)
    (hp : ∀ x, vectorNormSq (f *ᵥ x - g *ᵥ x) ≤ a^2 * vectorNormSq x) (x : β → ℂ) :
    vectorNormSq (fᴴ *ᵥ x - gᴴ *ᵥ x) ≤ a^2 * vectorNormSq x := by
  have hv := hp (gᴴ *ᵥ x)
  rw [FormNorm.pulled hg,Matrix.mulVec_mulVec (M := g) (N := gᴴ),hg,Matrix.one_mulVec] at hv
  have hr (u v : β → ℂ) : vectorNormSq (u-v) = vectorNormSq (v-u) := by
    exact sum_congr rfl fun _ _ => by rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]
  have hu : vectorNormSq (f *ᵥ (fᴴ *ᵥ x - gᴴ *ᵥ x)) = vectorNormSq (fᴴ *ᵥ x - gᴴ *ᵥ x) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using FormNorm.pulled
      (U := fᴴ) (by rw [Matrix.conjTranspose_conjTranspose,hf]) (fᴴ *ᵥ x - gᴴ *ᵥ x)
  rw [← hu,Matrix.mulVec_sub, Matrix.mulVec_mulVec (M := f) (N := fᴴ),mul_eq_one_comm.mp hf,
    Matrix.one_mulVec, hr]
  exact hv

public theorem reflection_distance (h : M.valid) (hf : M.align f) (hg : M.align g)
    (hp : ∀ x, vectorNormSq (f *ᵥ x - g *ᵥ x) ≤ a^2 * vectorNormSq x) (x : α → ℂ) :
    vectorNormSq (M.reflection f *ᵥ x - M.reflection g *ᵥ x) ≤ a^2 * vectorNormSq x := by
  let L := M.reflection f - M.reflection g
  have ht : M.support * L = L := by
    unfold L
    rw [Matrix.mul_sub, inside h, inside h]
    abel
  have hid (b : Bool) (y : Fin M.symbols) :
      (M.B b y)ᴴ *ᵥ (L *ᵥ x) = (L * M.B b y)ᴴ *ᵥ x := by
    rw [Matrix.mulVec_mulVec,Matrix.conjTranspose_mul]
    unfold L
    rw [Matrix.conjTranspose_sub, (M.refl_herm f).eq,(M.refl_herm g).eq]
  have hb : energy M.support (L *ᵥ x) = vectorNormSq (L *ᵥ x) := by
    unfold energy
    rw [Matrix.mulVec_mulVec, ht,norm_self]
  rw [← Matrix.sub_mulVec]
  change vectorNormSq (L *ᵥ x) ≤ _
  rw [← hb, bessel]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((projection_effect M.support_herm (support_idem h)).2 x).2 (sq_nonneg a))
  rw [bessel, Fintype.sum_bool,Fintype.sum_bool,add_comm _ (∑ y, _),mul_add,mul_sum,mul_sum]
  apply add_le_add <;> apply sum_le_sum
  · intro y _
    rw [hid]
    unfold L
    rw [Matrix.sub_mul,exchange h,exchange h,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact adj_distance hf.1 (mul_eq_one_comm.mp hg.1) hp _
  · intro y _
    rw [hid]
    unfold L
    rw [Matrix.sub_mul,inverse_side h hf,inverse_side h hg,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    exact hp _

end Frame

end
end TruthMines.Results.DistributedReadoutBarrier
