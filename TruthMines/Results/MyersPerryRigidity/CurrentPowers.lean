module
public import TruthMines.Results.MyersPerryRigidity.SmoothPowers
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Ring

/-! Exact orders of the singular multiplier currents and squared sources.
All statements refer to a fixed integer weight. No quotient estimates
uniform in that integer are required. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

namespace Horizon
open HasPower

variable {m : Sym2Field5} {V U : Set Vec5} {s u v f : Scalar} {L : VecField5}

/-- After conjugation v = s³q suffices. The worst terms in the wave
current have order three even without using g⁻¹(ds,ds) = s f. -/
theorem current_power (h : Side m V U s) (hf : ContDiffOn ℝ ∞ f V)
    (hv : HasPower V U s 3 v) (l : ℝ) (i : I) :
    HasPower V U s 3 (fun x => current m s (sigma s l) (psi m s f l)
      (massTerm s f l) v x i) := by
  have hs := HasPower.single V U s
  have hσ : HasPower V U s (-1) (sigma s l) := quotient contDiffOn_const
  have hψ : HasPower V U s (-1) (psi m s f l) :=
    quotient (contDiffOn_const.mul (cd_coeff h.metric h.smooth hf))
  have hM : HasPower V U s (-1) (massTerm s f l) := quotient (contDiffOn_const.mul hf)
  have hvv : HasPower V U s 6 (fun x => v x * v x) := hv.mul hv h
  have hy : HasPower V U s 1 (momentum m s (sigma s l) (psi m s f l) v) :=
    ((hσ.mul (hs.paired hv h) h).scale (contDiffOn_const (c := (4:ℝ)))).sub
      (((hψ.mul hv h).scale (contDiffOn_const (c := (2:ℝ)))).lower h (by decide))
  have hn : HasPower V U s 3 (normalCoeff m (sigma s l) (massTerm s f l) v) := by
    have ha : HasPower V U s 4 (fun x => massTerm s f l x * (v x * v x)) :=
      (hM.mul hvv h).lower h (by decide)
    exact (hσ.mul (ha.sub (hv.paired hv h)) h).scale (contDiffOn_const (c := (2:ℝ)))
  exact ((hy.current_slot hv h i).add (hn.current_slot hs h i)).add
    ((hvv.current_slot hψ h i).lower h (by decide))

theorem transport_power (h : Side m V U s) (hl : ContDiffOn ℝ ∞ L V)
    (hv : HasPower V U s 3 v) (l : ℝ) (i : I) :
    HasPower V U s 5 (fun x => transportCurrent m L s (sigma s l) v x i) := by
  have hσ : HasPower V U s (-1) (sigma s l) := quotient contDiffOn_const
  have hd : HasPower V U s (-1) (drift L s (sigma s l)) :=
    hσ.mul ((HasPower.single V U s).with_drift h hl) h
  have ha := hd.scale (nativeMetricDensity_smooth5 h.metric.hg h.metric.hd)
  have hb := smooth (V := V) (U := U) (s := s) (smoothComponent5 hl i)
  exact (hv.mul hv h).mul (ha.mul hb h) h

theorem conjugated_power (h : Side m V U s) {n : ℕ} (hu : HasPower V U s (n+3) u) :
    HasPower V U s 3 (fun x => logPower s n x * u x) := by
  have hp := (log_power V U s n).mul hu h
  rwa [show -(n:ℤ) + (n+3) = 3 by omega] at hp

theorem source_powers (h : Side m V U s) (hl : ContDiffOn ℝ ∞ L V) {n : ℕ}
    (hu : HasPower V U s (n+3) u) :
    HasPower V U s 2 (waveSource m (logPower s n) u) ∧
    HasPower V U s 4 (transportSource L (logPower s n) u) := by
  have hw := log_power V U s n
  have ha := hw.mul (hu.box h) h
  have hb := hw.mul (hu.with_drift h hl) h
  rw [show -(n:ℤ) + (n+3-1-1) = 1 by omega] at ha
  rw [show -(n:ℤ) + (n+3-1) = 2 by omega] at hb
  constructor
  · change HasPower V U s 2 (fun x => (logPower s n x * scalarBox m u x)^2)
    simp only [sq]
    exact ha.mul ha h
  · change HasPower V U s 4 (fun x => (logPower s n x * along L u x)^2)
    simp only [sq]
    exact hb.mul hb h

end Horizon

end Multiplier

end TruthMines.Results.MyersPerryRigidity
