module
public import TruthMines.Results.DistributedReadoutBarrier.PacketDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match both kernels. Only the checked code sector contributes. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {R : ChangeRow α β} {i : Option Bool} {δ : ℝ}


namespace ChangeRow

variable {ρ s t : ℂ}

private theorem mismatch (h : R.valid) (ρ s t : ℂ) (i : Option Bool) (x : β → ℂ) :
    R.unitary *ᵥ (R.dressed ρ s t false *ᵥ x) -
      R.dressed ρ s t true *ᵥ (R.route i *ᵥ x) =
    ρ • (R.tilted s t true *ᵥ (R.route none *ᵥ x - R.route i *ᵥ x)) := by
  rw [Matrix.mulVec_mulVec, dressed_swap h, ← Matrix.mulVec_mulVec, dressed,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, same_clean h, same_clean h, add_sub_add_right_eq_sub,
    Matrix.mulVec_sub, smul_sub]

public theorem change_error (h : R.valid) (ρ : ℂ) (ht : star s * s + star t * t = 1)
    (i : Option Bool) (x : β → ℂ)
    (hx : 8 * sector (R.rare i) x ≤ δ^2 * vectorNormSq x) :
    vectorNormSq (R.unitary *ᵥ (R.dressed ρ s t false *ᵥ x) -
      R.dressed ρ s t true *ᵥ (R.route i *ᵥ x)) ≤
      δ^2 * vectorNormSq (R.dressed ρ s t false *ᵥ x) := by
  rw [mismatch h, norm_scalar, tilted_norm h ht]
  have hn := mul_le_mul_of_nonneg_left (discrepancy h i x) (sq_nonneg ‖ρ‖)
  have hm := mul_le_mul_of_nonneg_left hx (sq_nonneg ‖ρ‖)
  have hl := mul_le_mul_of_nonneg_left (filter_lower h ρ ht x) (sq_nonneg δ)
  linarith

/-- One matching works in both directions, with equal norms. -/
public theorem match_both (h : R.valid) {L M : Op α} (hp : R.parent L M δ) :
    (∀ u, L *ᵥ u = 0 → ∃ v, M *ᵥ v = 0 ∧
      vectorNormSq (R.unitary *ᵥ u - v) ≤ δ^2 * vectorNormSq u) ∧
    (∀ v, M *ᵥ v = 0 → ∃ u, L *ᵥ u = 0 ∧
      vectorNormSq (R.unitary *ᵥ v - u) ≤ δ^2 * vectorNormSq v) := by
  obtain ⟨_,_,_,_,i,K,ρ,s,t,_,ht,hK,hx,hL,hM⟩ := hp
  constructor
  · intro u hu
    obtain ⟨x,hx',rfl⟩ := (hL u).mp hu
    exact ⟨_,(hM _).mpr ⟨_,hK x hx',rfl⟩,change_error h ρ ht i x (hx x hx')⟩
  · intro v hv
    obtain ⟨x,hx',rfl⟩ := (hM v).mp hv
    let y := R.route i *ᵥ x
    have hy : K y := hK x hx'
    have he : R.route i *ᵥ y = x := by
      unfold y
      rw [Matrix.mulVec_mulVec, route_self h, Matrix.one_mulVec]
    refine ⟨_,(hL _).mpr ⟨y,hy,rfl⟩,?_⟩
    have hs := same_size h ρ ht i y
    rw [he] at hs
    have hb := change_error h ρ ht i y (hx y hy)
    rw [he] at hb
    rw [← unitary_norm h (_ - _), Matrix.mulVec_sub, unitary_twice h, hs]
    have rev (a b : α → ℂ) : vectorNormSq (a-b) = vectorNormSq (b-a) := by
      unfold vectorNormSq
      exact sum_congr rfl fun _ _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
    rw [rev]
    exact hb

end ChangeRow

end
end TruthMines.Results.DistributedReadoutBarrier
