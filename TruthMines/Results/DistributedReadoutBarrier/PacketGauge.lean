module
public import TruthMines.Results.DistributedReadoutBarrier.PacketKernel
public import TruthMines.Results.DistributedReadoutBarrier.SharpAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrary physical energies, uniformly over all scales and passive terms. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {R : ChangeRow α β} {i : Option Bool} {δ : ℝ}


namespace ChangeRow

private theorem passive_commute (h : R.valid) {L : Op α} (hp : R.passive L) :
    L * R.unitary = R.unitary * L := by
  rcases hp with ⟨s,t,rfl⟩|⟨hL,hZ,A,hA,ha,hw⟩
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, phase_commute h]
  have he : L * R.difference = R.difference * A := by
    rw [difference, Matrix.mul_sub, hw, ← Matrix.mul_assoc L, hw, Matrix.mul_assoc,
      ha, Matrix.sub_mul, Matrix.mul_assoc]
  have he' : R.differenceᴴ * L = A * R.differenceᴴ := by
    have hh := congrArg Matrix.conjTranspose he
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL.eq, hA.eq] at hh
  let B := R.difference * R.differenceᴴ
  have hb : L * B = B * L := by
    unfold B
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, Matrix.mul_assoc, he']
  change L * (1 - (B + R.Z * B * R.Z)) = (1 - (B + R.Z * B * R.Z)) * L
  rw [mul_sub, mul_one, mul_add, hb, sub_mul, one_mul, add_mul,
    ← Matrix.mul_assoc L (R.Z * B), ← Matrix.mul_assoc L R.Z, hZ, Matrix.mul_assoc R.Z L,
    hb, Matrix.mul_assoc (R.Z * B), ← hZ, ← Matrix.mul_assoc (R.Z * B) L,
    Matrix.mul_assoc R.Z B L]

public theorem conjugate_bound (h : R.valid) {L M : Op α} (hL : L.IsHermitian)
    (hl : L * L = L) (hM : M.IsHermitian) (hm : M * M = M) (hd : 0 ≤ δ)
    (close : ∀ u, L *ᵥ u = 0 → ∃ v, M *ᵥ v = 0 ∧
      vectorNormSq (R.unitary *ᵥ u - v) ≤ δ^2 * vectorNormSq u) (x : α → ℂ) :
    energy M (R.unitary *ᵥ x) ≤ energy L x + δ * vectorNormSq x := by
  let B := R.unitary * M * R.unitary
  have hh : B.IsHermitian := by
    unfold Matrix.IsHermitian B
    simp [Matrix.conjTranspose_mul,(herm h).eq,hM.eq, Matrix.mul_assoc]
  have hi : B * B = B := by
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ R.unitary R.unitary,
      involution h, mul_one, Matrix.mul_assoc R.unitary M M, hm]
  have he : energy M (R.unitary *ᵥ x) = energy B x := by
    unfold energy overlap B
    rw [Matrix.star_mulVec, (herm h).eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [he]
  apply SharpAngle.compare hL hl hh hi hd _ x
  intro u hu
  obtain ⟨v,hv,hc⟩ := close u hu
  refine ⟨R.unitary *ᵥ v, ?_, ?_⟩
  · unfold B
    rw [← Matrix.mulVec_mulVec, unitary_twice h, ← Matrix.mulVec_mulVec,
      hv, Matrix.mulVec_zero]
  · rw [← unitary_norm h (_-_), Matrix.mulVec_sub, unitary_twice h]
    exact hc

public theorem term_change (h : R.valid) {L M : Op α} (hr : R.relates L M δ)
    (x : α → ℂ) :
    |energy M (R.unitary *ᵥ x) - energy L x| ≤ δ * vectorNormSq x := by
  obtain ⟨hd,hp|⟨rfl,hp⟩⟩ := hr
  · obtain ⟨hc,hc'⟩ := match_both h hp
    obtain ⟨hL,hl,hM,hm,_⟩ := hp
    have a := conjugate_bound h hL hl hM hm hd hc x
    have b := conjugate_bound h hM hm hL hl hd hc' (R.unitary *ᵥ x)
    rw [unitary_twice h, unitary_norm h] at b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have he : energy L (R.unitary *ᵥ x) = energy L x := by
      unfold energy
      rw [Matrix.mulVec_mulVec, passive_commute h hp, ← Matrix.mulVec_mulVec, unitary_overlap h]
    rw [he, sub_self, abs_zero]
    exact mul_nonneg hd (vnorm_nonneg _)

end ChangeRow

public theorem gauge_verified : Claim.packet_gauge := by
  intro α β _ _ _ _ R h
  exact ⟨ChangeRow.herm h, ChangeRow.involution h, ChangeRow.fix_clean h,
    ChangeRow.phase_commute h, ChangeRow.swap h, fun _ _ _ => ChangeRow.term_change h⟩

end
end TruthMines.Results.DistributedReadoutBarrier
