module

public import TruthMines.Results.RingSpinMoments.ActualMetric
public import TruthMines.Results.RingSpinMoments.PhysicalPolynomials
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Pack the angular quadratic forms in the same Cartesian fields as
the two radial contractions. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} {q : Profiles r} {u : Radial q} (v : Components q u)

def angularShift (q : Profiles r) (s : ℂ) : Local :=
  place (mu (r := r)) * (place w * place (m₁ q) +
    algebraMap ℂ Local s * place z * place (m₂ q))^2

lemma real_shift (q : Profiles r) (s : ℂ) :
    r.shiftSq s (place (x q)) (place (y q)) = angularShift q s := by
  rw [real_m]
  have ex := congrArg place (x_factor q)
  have ey := congrArg place (y_factor q)
  simp only [map_add,map_one,map_mul] at ex ey
  rw [ex,ey,angularShift]
  simp only [mu,AlgHom.commutes,m₁,m₂,map_mul,map_mx,map_my]
  ring

lemma shift_entry (q : Profiles r) (s : ℂ) :
    Near (fieldD q * r.lapseFactor (fieldX q) (fieldX q - t*fieldD q) *
      r.H (fieldX q) (fieldX q - t*fieldD q) *
        evaluate (shiftField q) (angular s) (angular s))
      (r.shiftSq s (fieldX q) (fieldX q - t*fieldD q)) := by
  rw [field_gap,shiftField,square_angles]
  apply near
  rw [map_mul,map_mul,map_mul,r.map_lapseFactor,r.map_H,r.map_shiftSq,pack_X,pack_Y,pack_D,
    real_lapse,real_H,real_shift]
  have he : place (denB q) = along (D q) * lapse r (place (x q)) (place (y q)) *
      H r (place (x q)) (place (y q)) := by simp [denB]
  rw [← he]
  have ha := bcoeff_pack q (mu (r := r) * m₁ q^2)
  have hb := bcoeff_pack q (mu (r := r) * m₂ q^2)
  have hd := bcoeff_pack q (mu (r := r) * m₁ q * m₂ q)
  simp only [angularShift,map_mul,map_add,map_pow,map_ofNat,map_sub,AlgHom.commutes,
    pack_w] at ha hb hd ⊢
  have hz := pack_z
  rw [map_sub,pack_w] at hz
  rw [hz]
  linear_combination place w^2*ha + (algebraMap ℂ Local s)^2 * place z^2 * hb +
    2*algebraMap ℂ Local s * place w*place z * hd

lemma packed_angle (s : ℂ) :
    let a := algebraMap ℂ Local s
    place (den q) * pack (evaluate (full (metric v)) (angular s) (angular s)) =
      place w*place (L₁ q) - a^2*place z*place (L₂ q) -
        2*a*place w*place z*(2*place X)*place (L₃ q) := by
  dsimp only
  rw [eval_angle]
  unfold metric
  dsimp only
  rw [plane_angles]
  have h1 := congrArg place v.circ₁
  have h2 := congrArg place v.circ₂
  simp only [map_mul,map_pow,map_sub,map_add,map_ofNat,AlgHom.commutes,pack_w] at h1 h2 ⊢
  have hz := pack_z
  rw [map_sub,pack_w] at hz
  rw [hz,pack_t]
  linear_combination -place w*h1 + (algebraMap ℂ Local s)^2*place z*h2 +
    2*place X*place w*coeff_pack q v.l -
    2*place X*(algebraMap ℂ Local s)^2*place z*coeff_pack q v.h -
    4*place X*algebraMap ℂ Local s*place w*place z*coeff_pack q (L₃ q)

end Chart

end TruthMines.Results.RingSpinMoments
