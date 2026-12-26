module

public import TruthMines.Results.WeakStationaryEnd.Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # Normalized limit of the flux divergence -/

variable {ι : Type*} {l : Filter ι} {s : Scale l} {g : Sym2Field4} {a R : ℝ}
    {θ e d : ι → ℝ} {t b v w : ℝ}

namespace Mode
variable (z : Mode s g d b v) (h : End g R a)
    (ht : Tendsto θ l (𝓝 t)) (he : Tendsto (fun i => e i / d i) l (𝓝 w))
include h z

theorem uxLim : Tendsto (fun i => ux g (s.r i) (s.p i) / d i) l (𝓝 0) := by
  simpa only [Ratio, pow_one] using! z.grad h 3

omit h in
theorem vyLim : Tendsto (fun i => vy g (s.r i) (s.p i) / d i) l (𝓝 v) := by
  simpa only [Ratio, pow_one] using! z.twist

theorem normSq : Tendsto (fun i => -X g (s.p i) / (d i)^2) l (𝓝 (b^2)) := by
  apply (z.root.pow 2).congr'
  filter_upwards [End.inside z.far R] with i hi
  rw [div_pow, Real.sq_sqrt (neg_pos.mpr (h.sign _ hi)).le]

include ht he

theorem loLim :
    Tendsto (fun i => lo g (s.r i) (θ i) (s.p i) (e i) / d i) l (𝓝 0) := by
  have hr := limRad ht (show Tendsto _ _ _ from z.residualOne h)
    (show Tendsto _ _ _ from z.residualTwo h)
  have hz := ((h.mbLim z.far ht).mul he).mul ((h.metricPart z.far 3 0).slope 2)
  have hh := hr.sub hz
  rw [show rad t 0 0 - -1 * w * 0 = 0 by simp [rad]] at hh
  apply hh.congr
  intro i
  unfold lo rad Xd X
  ring

theorem upLim :
    Tendsto (fun i => up g (s.r i) (θ i) (s.p i) (e i) / d i) l (𝓝 0) := by
  have hr := limAng ht (show Tendsto _ _ _ from z.residualOne h)
    (show Tendsto _ _ _ from z.residualTwo h)
  have hz := he.mul (((h.vertical z.far).slope 2).add
    ((h.maLim z.far ht).mul ((h.metricPart z.far 3 0).slope 2)))
  have hh := hr.add hz
  rw [show ang t 0 0 + w*(0+0*0) = 0 by simp [ang]] at hh
  apply hh.congr
  intro i
  unfold up ang Xd X
  ring

theorem errorLim :
    Tendsto (fun i => errorT g (s.r i) (θ i) (s.p i) (e i) / d i) l (𝓝 (-w - v)) := by
  have hx : Tendsto (fun i => s.r i * curvature g (s.p i) / d i) l (𝓝 v) := by
    simpa only [Ratio,pow_one] using z.bracket h
  have hh := (he.neg.sub hx).add ((h.speedLim z.far ht).mul he)
  rw [zero_mul, add_zero] at hh
  apply hh.congr
  intro i
  unfold errorT
  ring

private lemma partNorm (q : ℝ) : Tendsto (fun i =>
    (q * mc g (θ i) (s.p i) + mCt g (s.r i) (θ i) (s.p i) -
      (mAy g (s.r i) (θ i) (s.p i) + e i*mAz g (s.r i) (θ i) (s.p i)) -
      coeff g (s.r i) (θ i) (s.p i)) * (-X g (s.p i)) / (d i)^2 +
    e i * (vy g (s.r i) (s.p i) + ma g (θ i) (s.p i)*ux g (s.r i) (s.p i)) / (d i)^2)
    l (𝓝 (q*b^2 + w*v)) := by
  have hs := z.far
  have hn : Tendsto (fun i => X g (s.p i) / d i) l (𝓝 0) := by
    simpa only [Ratio,pow_zero,one_mul] using z.norm h
  have h1 := (((((h.mcLim hs ht).const_mul q).add (h.ctLim hs ht)).sub
    (h.ayLim hs ht)).sub (h.coeffLim hs ht)).mul (z.normSq h)
  have h2 := ((h.azLim hs ht).mul he).mul hn
  have h3 := he.mul (z.vyLim.add ((h.maLim hs ht).mul (z.uxLim h)))
  have hh := (h1.add h2).add h3
  simp only [mul_one, add_zero, sub_zero, mul_zero] at hh
  apply hh.congr
  intro i
  ring

private lemma partSpin (q : ℝ) : Tendsto (fun i =>
    ((2+q) * quadratic (ma g (θ i) (s.p i)) (ux g (s.r i) (s.p i)) (vy g (s.r i) (s.p i))
     + 2*(vy g (s.r i) (s.p i) - ma g (θ i) (s.p i)*ux g (s.r i) (s.p i)) *
       lo g (s.r i) (θ i) (s.p i) (e i)
     - 2*mb g (θ i) (s.p i)*ux g (s.r i) (s.p i)*up g (s.r i) (θ i) (s.p i) (e i)
     - 2*(mAt g (s.r i) (θ i) (s.p i) + (mBy g (s.r i) (θ i) (s.p i) +
       e i*mBz g (s.r i) (θ i) (s.p i)))*ux g (s.r i) (s.p i)*vy g (s.r i) (s.p i)) / (d i)^2)
    l (𝓝 ((2+q)*v^2)) := by
  have hs := z.far
  have hv := z.vyLim
  have hu := z.uxLim h
  have ha := h.maLim hs ht
  have h1 := (((hv.pow 2).sub (((ha.const_mul 2).mul hu).mul hv)).sub (hu.pow 2)).const_mul (2+q)
  have h2 := ((hv.sub (ha.mul hu)).const_mul 2).mul (z.loLim h ht he)
  have h3 := (((h.mbLim hs ht).const_mul 2).mul hu).mul (z.upLim h ht he)
  have h4 := ((((h.atLim hs ht).add (h.byLim hs ht)).const_mul 2).mul hu).mul hv
  have h5 := ((((h.bzLim hs ht).const_mul 2).mul he).mul hu).mul (h.vertical hs).val1
  have hh := ((((h1.add h2).sub h3).sub h4).sub h5)
  simp only [zero_mul, add_zero, sub_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hh
  apply hh.congr
  intro i
  unfold quadratic vy
  ring

theorem balanceLim (q : ℝ) :
    Tendsto (fun i => balance g q (s.r i) (θ i) (s.p i) (e i) / (d i)^2) l
      (𝓝 (q*b^2 + w*v + 8*((2+q)*v^2) - 4*w*(-w-v) - 2*q*w^2)) := by
  have hh := (((partNorm z h ht he q).add ((partSpin z h ht he q).const_mul 8)).sub
    ((he.const_mul 4).mul (z.errorLim h ht he))).sub ((he.pow 2).const_mul (2*q))
  apply hh.congr
  intro i
  unfold balance
  ring

end Mode
end TruthMines.Results.WeakStationaryEnd
