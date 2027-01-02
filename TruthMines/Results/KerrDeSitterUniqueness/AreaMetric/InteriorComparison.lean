module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ChengYauBarrier
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.FlatBochner
import Mathlib.Tactic

/-! # Energy estimate at contact with a smooth distance support -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

/-- At a positive maximum of (R²−s)²e, the genuine drift differential
inequality for e and the comparison estimates for s imply the universal
bound 24 R². Equality at a zero of e poses no strictness issue. -/
theorem energy_at_contact {F : Fields} {e s : OrbitPlane→ℝ} {p : OrbitPlane} {R μ : ℝ}
    (hR : 0<R) (hsR : s p<R^2) (hs : ContDiffAt ℝ 2 s p) (he : ContDiffAt ℝ 2 e p)
    (hΔ : drift μ (orbitRadius F) s p/areaScale F p≤6)
    (hD : conformalDot μ s s p/areaScale F p≤4*s p)
    (hE : e p^2 ≤ drift μ (orbitRadius F) e p/areaScale F p)
    (hmax : IsLocalMax (fun z=>(R^2-s z)^2*e z) p) :
    (R^2-s p)^2*e p≤24*R^2 := by
  by_contra! gt
  let B:ℝ:=(R^2-s p)^2*e p/(24*R^2)
  have h24 : 0<(24:ℝ)*R^2:=by positivity
  have Bgt : 1<B := (lt_div_iff₀ h24).2 (by simpa using gt)
  have den: 0<R^2-s p:=sub_pos.mpr hsR
  have rbpos : 0<radialBarrier R (s p):=div_pos h24 (sq_pos_of_pos den)
  have eq : e p=B*radialBarrier R (s p):=by dsimp [B,radialBarrier]; field_simp [hR.ne',den.ne']
  have hb : ContDiffAt ℝ 2 (fun z=>radialBarrier R (s z)) p :=
    contDiffAt_const.div ((contDiffAt_const.sub hs).pow 2) (pow_ne_zero 2 den.ne')
  have mx : IsLocalMax (fun z=>(-B)*radialBarrier R (s z)+e z) p := by
    have ev := hs.continuousAt.tendsto.eventually (gt_mem_nhds hsR)
    filter_upwards [ev,hmax] with z hz mz
    change (R^2-s z)^2*e z ≤ (R^2-s p)^2*e p at mz
    have D:=sq_pos_of_pos (sub_pos.mpr hz)
    have L : e z≤B*radialBarrier R (s z) := by
      dsimp [B,radialBarrier]
      calc e z ≤ ((R^2-s p)^2*e p)/(R^2-s z)^2 := (le_div_iff₀ D).2 (by simpa [mul_comm] using mz)
           _ = _ := by field_simp [D.ne',hR.ne']
    change -B*radialBarrier R (s z)+e z ≤ -B*radialBarrier R (s p)+e p
    linarith only [eq,L]
  have hF:=drift_nonpos_at_localMax μ (orbitRadius F) (((contDiffAt_const.mul hb).add he)) mx
  rw [drift_linear μ (-B) (orbitRadius F) hb he] at hF
  have cmp:=radialBarrier_super (F:=F) hsR hs hΔ hD
  have posA : 0<areaScale F p:=Real.exp_pos _
  have hle : drift μ (orbitRadius F) e p/areaScale F p ≤
      B*(drift μ (orbitRadius F) (fun z=>radialBarrier R (s z)) p/areaScale F p) := by
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right posA]
    linarith only [hF]
  have q:=hE.trans (hle.trans (mul_le_mul_of_nonneg_left cmp (by linarith : 0≤B)))
  rw [eq] at q
  nlinarith only [q,mul_pos (mul_pos (by linarith : 0<B) (sub_pos.mpr Bgt)) (sq_pos_of_pos rbpos)]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
