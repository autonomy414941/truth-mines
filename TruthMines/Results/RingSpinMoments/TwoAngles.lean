module

public import TruthMines.Results.RingSpinMoments.AngularScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! On a signed sum of angular directions the angular numerator has one extra factor x−y. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {r : RingData} {H : SymmetricField} {B : MatFn} {x d : FieldFn} {n : Vec}

lemma RingEnd.metric_angle (h : RingEnd r H B x d) (hn : Null n) {s : ℂ} (hs : s^2 = 1) :
    Ratio (jet n x) (jet n d * (1 + jet n (evaluate H.coeffs (angular s) (angular s)))) := by
  let y := x-t*d
  let a := algebraMap ℂ FieldFn s
  let Q := evaluate H.coeffs (angular s) (angular s)
  have ha : a^2 = 1 := by unfold a; rw [← map_pow,hs,map_one]
  have hy : jet n y = jet n x := hn.other x d
  obtain ⟨D,hD,hR⟩ := r.angular_difference (jet n) hy
  have he : Near (t*d*(r.H x y*r.H y x*d*(1+Q)))
      (t*d*(r.H x y*(D-2*a*r.jStar x y) - t*d*r.shiftSq s x y)) := by
    have h₀ : Near (r.H x y * r.H y x * d^2 * evaluate (full H) (angular s) (angular s))
        (r.H x y * (r.fStar y x - a^2 * r.fStar x y - 2*a*(x-y)*r.jStar x y) -
          (x-y)^2 * r.shiftSq s x y) := h.angles s
    have hxy : x-y = t*d := by unfold y; ring
    rw [eval_angle,ha,one_mul,one_mul,hD,hxy] at h₀
    unfold Q
    convert h₀ using 1 <;> ring
  have hh := Near.cancel_jet (jet_ne_of_start h.scale n) he
  simp only [map_mul,map_sub,map_add,map_one,map_ofNat,r.map_H,r.map_jStar,hn.jet_t,
    zero_mul,sub_zero,hy] at hh
  have hk : Ratio (jet n x) (r.H (jet n x) (jet n x)) := by
    rw [r.H_diag]
    exact Ratio.polynomial _ _
  have hc : Ratio (jet n x) (2 * jet n a) := by
    simpa only [a,AlgHom.commutes,map_mul,map_ofNat] using
      Ratio.scalar (jet n x) (2*s)
  apply (hR.sub (hc.mul (r.jStar_ratio _))).remove hk (h.H_ne n)
  apply mul_left_cancel₀ (h.H_ne n)
  unfold Q at hh
  linear_combination -hh

lemma RingEnd.angle_ratio (h : RingEnd r H B x d) (hn : Null n) {s k : ℂ}
    (hs : s^2 = 1) (he : jet n (evaluate H.coeffs (angular s) (angular s)) =
      k • jet n (evaluate B (angular s) (angular s))) : Ratio (jet n x) (jet n d) := by
  have hl := h.metric_angle hn hs
  have hb := h.shift_angle hn s
  rw [he,Algebra.smul_def] at hl
  have hr := hl.sub ((Ratio.scalar _ k).mul hb)
  convert hr using 1
  ring

end Kelvin

end TruthMines.Results.RingSpinMoments
