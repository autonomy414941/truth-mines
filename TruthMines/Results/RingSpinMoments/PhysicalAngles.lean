module

public import TruthMines.Results.RingSpinMoments.PackedAngles
public import TruthMines.Results.RingSpinMoments.PhysicalBase
import Mathlib.Tactic.LinearCombination

/-! The physical angular entries for the same smooth tetrad data. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} {q : Profiles r} {u : Radial q} (v : Components q u)

lemma angular_factors (q : Profiles r) :
    r.fStar (place (y q)) (place (x q)) = place (w*a q*F r (y q) (x q)) ∧
    r.fStar (place (x q)) (place (y q)) = place (z*b q*F r (x q) (y q)) ∧
    r.jStar (place (x q)) (place (y q)) =
      place ((w*a q)*(z*b q)*J r (x q) (y q)) := by
  rw [← x_factor,← y_factor]
  simp [real_f,real_j]

lemma physical_angle (s : ℂ) :
    AngularEntry r (metric v) (fieldX q) (fieldD q) s := by
  unfold AngularEntry
  dsimp only
  rw [field_gap]
  apply near
  obtain ⟨ef,eg,ej⟩ := angular_factors q
  have e : place (x q) - place (y q) = place (2*X*C (D q)) := by rw [← map_sub,gap]
  simp only [map_mul,map_sub,map_pow,map_ofNat,AlgHom.commutes,r.map_H,
    r.map_fStar,r.map_jStar,r.map_shiftSq,pack_X,pack_Y,pack_D,real_shift,ef,eg,ej,
    real_H,e]
  have hr : IsRegular (place (ax q*ay q)) := by
    have hd := (place_unit (den_ne q)).isRegular
    rw [den,map_mul,isRegular_mul_iff] at hd
    exact hd.2
  apply hr.left
  have h := packed_angle v s
  dsimp only at h
  simp only [den,hh,L₁,L₂,L₃,angularShift,map_add,map_sub,map_mul,map_pow,
    map_ofNat,map_H,map_F,map_J,place_C] at h ⊢
  linear_combination h

end Chart

end TruthMines.Results.RingSpinMoments
