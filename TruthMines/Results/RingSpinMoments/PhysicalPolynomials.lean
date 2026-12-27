module

public import TruthMines.Results.RingSpinMoments.PhysicalFields
import Mathlib.Tactic.Ring

/-! Identify the real factorizations with the complexified physical
metric entries. The angular slope is allowed to be complex. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable (r : RingData) (v u : Local)

lemma lift_real (d : ℝ) : algebraMap ℂ Local (d:ℂ) = algebraMap ℝ Local d := rfl

lemma real_radial : algebraMap ℂ Local r.radialFactor = algebraMap ℝ Local (k r) := by
  rw [← lift_real,k,RingData.radialFactor]
  push_cast
  rfl

lemma real_G : aeval v r.G = G r v := by
  simp only [G,g,RingData.G,map_mul,map_add,map_sub,map_one,map_pow,aeval_C,aeval_X,lift_real]
  ring

lemma real_H : r.H v u = H r v u := rfl

lemma real_P : r.base v u = P r v u := by rw [RingData.base,real_H,real_radial,P]

lemma real_f : r.fStar v u = (1+u)*F r v u := by
  rw [RingData.fStar,real_radial,real_G,real_G,F,show G r u = (1+u)*g r u from rfl]
  simp only [RingData.fLeft,RingData.fRight,map_neg,map_ofNat,map_mul,map_add,map_sub,
    map_pow,map_one,aeval_C,aeval_X,lift_real]
  ring

lemma real_j : r.jStar v u = (1+v)*(1+u)*J r v u := by
  rw [RingData.jStar,real_radial,J]
  simp only [lift_real]
  ring

lemma real_lapse : r.lapseFactor v u = lapse r v u := rfl

lemma real_m (s : ℂ) : r.shiftSq s v u = algebraMap ℝ Local (mass r) *
    ((1+v)*mx r v u + algebraMap ℂ Local s * (1+u)*my r v u)^2 := by
  have he : algebraMap ℂ Local (s/(1-(r.l:ℂ)+(r.nu:ℂ))) =
      algebraMap ℂ Local s * algebraMap ℝ Local ((1-r.l+r.nu)⁻¹) := by
    rw [div_eq_mul_inv,map_mul,← lift_real]
    push_cast
    rfl
  simp only [RingData.shiftSq,he,mx,my,mass,map_mul,map_pow,map_add,map_sub,map_ofNat,
    map_one,lift_real]
  congr 2
  ring

end Chart

end TruthMines.Results.RingSpinMoments
