module
public import TruthMines.Results.DistributedReadoutBarrier.MeterKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A physical reflection for arbitrary simultaneous reports and arbitrary tests. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Meter α β} {f g : β → ℂ}


namespace Meter

private theorem passive_commute (hs : M.smooth f) {G : Op α} (hp : M.passive G) :
    G * M.reflection f = M.reflection f * G := by
  obtain ⟨hG,hB⟩ := hp
  rw [reflection, mul_sub, mul_one, sub_mul, one_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply sum_congr rfl
  intro y _
  obtain ⟨A,hA,ha,hw⟩ := hB y
  have he : G * M.diff f y = M.diff f y * A := by
    rw [diff, Matrix.mul_sub, hw, ← Matrix.mul_assoc G, hw, Matrix.mul_assoc,
      ha f hs.2.1, Matrix.sub_mul, Matrix.mul_assoc]
  have he' : (M.diff f y)ᴴ * G = A * (M.diff f y)ᴴ := by
    have hh := congrArg Matrix.conjTranspose he
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG.eq, hA.eq] at hh
  rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, Matrix.mul_assoc, he']

public theorem term_change (h : M.valid) (hs : M.smooth f) {G H : Op α}
    {δ : ℝ} (hr : M.relates G H δ) (v : α → ℂ) :
    |energy H (M.reflection f *ᵥ v) - energy G v| ≤ δ * vectorNormSq v := by
  have hu := M.refl_herm f
  have hh := refl_sq h hs.1
  obtain ⟨hd,hp|⟨rfl,hp⟩⟩ := hr
  · obtain ⟨hc,hc'⟩ := paired_kernels h hs hp
    obtain ⟨hG,gp,hH,hp,_⟩ := hp
    have a := SharpAngle.conjugate_bound hu hh hG gp hH hp hd hc v
    have b := SharpAngle.conjugate_bound hu hh hH hp hG gp hd hc' (M.reflection f *ᵥ v)
    rw [SharpAngle.twice hh, SharpAngle.iso hu hh] at b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have he : energy G (M.reflection f *ᵥ v) = energy G v := by
      unfold energy overlap
      rw [Matrix.mulVec_mulVec, passive_commute hs hp, ← Matrix.mulVec_mulVec,
        Matrix.star_mulVec, hu.eq, ← Matrix.dotProduct_mulVec, SharpAngle.twice hh]
    rw [he, sub_self, abs_zero]
    exact mul_nonneg hd (vnorm_nonneg _)

end Meter

public theorem meter_verified : Claim.meter_change := by
  intro α β _ _ _ _ M h
  obtain ⟨f,hf,hi,hg⟩ := SignedPorts.construct h.dist
  exact ⟨M.reflection f, f, M.refl_herm f, Meter.refl_sq h hf, Meter.refl_fix h hf,
      hf, hi, Meter.exchange h f, fun _ _ _ => Meter.term_change h ⟨hf,hi,hg⟩⟩

end
end TruthMines.Results.DistributedReadoutBarrier
