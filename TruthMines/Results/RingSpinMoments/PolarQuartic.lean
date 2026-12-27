module

public import TruthMines.Results.RingSpinMoments.SecondOrder
import Mathlib.Tactic.Ring

/-! The second-order terms of the two quartics agree. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


def g2 (r : RingData) (u v e : R) : R :=
  let l := algebraMap ℝ R r.l
  let n := algebraMap ℝ R r.nu
  (1-u^2)*(l*e+n*(2*u*e+v^2))-2*u*v*(l*v+n*(2*u*v))-
    (2*u*e+v^2)*(1+l*u+n*u^2)

lemma quartic_two (r : RingData) {p : Pol} {u v e : R} (h : Taylor2 p u v e) :
    Taylor2 (G r p) (G r u) (Gp r u*v) (g2 r u v e) := by
  let l := algebraMap ℝ R r.l
  let n := algebraMap ℝ R r.nu
  have hp := h.mul h
  have one := constant2 1
  have he : G r p = (C 1 - p*p) * (C 1 + C l*p + C n*(p*p)) := by
    rw [G,g,map_one]
    change (1+p) * ((1-p)*(1+C l*p+C n*p^2)) = _
    ring
  rw [he]
  convert (one.sub hp).mul ((one.add ((constant2 l).mul h)).add
    ((constant2 n).mul hp)) using 1 <;> simp only [G,g,Gp,g2,l,n] <;> ring

variable {r : RingData} (q : Profiles r)

lemma GX : Taylor2 (G r (x q)) (G r (U q)) (Gp r (U q) * D q)
    (g2 r (U q) (D q) (B q)) := by
  apply quartic_two
  simp [Taylor2,x,coeff_C,coeff_X_pow]

lemma GY : Taylor2 (G r (y q)) (G r (U q)) (-(Gp r (U q) * D q))
    (g2 r (U q) (D q) (B q)) := by
  have hy : Taylor2 (y q) (U q) (-D q) (B q) := by
    simp [Taylor2,y,coeff_C,coeff_X_pow]
  convert quartic_two r hy using 1
  · ring
  · unfold g2
    ring

end Chart

end TruthMines.Results.RingSpinMoments
