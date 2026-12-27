module

public import TruthMines.Results.RingSpinHolonomy.MixedDerivatives
public import TruthMines.Results.RingSpinHolonomy.PolarLift
public import TruthMines.Results.RingSpinHolonomy.CurvaturePolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Shape law for the two mixed curvatures at constant central lapse. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate Set
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

namespace PS

namespace Ring

variable {q : Ring}

theorem Regular.pair (h : Regular q) (s : ℝ) :
    (q.polar s).conformalPair =
      s^2 • (4*q.l * (q.l * (1+q.n) - 4*q.n) / q.P^3,
        -8*q.l*q.z*q.Q / q.P^3) := by
  have hg := h.gap
  have hp := h.P
  have hq := h.Q
  simp only [Polar.conformalPair, polar, h.Av, h.Bu, h.A₀, h.B₀, h.cross₀,
    Prod.smul_mk, smul_eq_mul]
  congr 1
  · field_simp
    unfold hᵤ hᵥ Ring.P Ring.Q Ring.gap
    ring
  · field_simp
    ring

lemma ric_scale (q : Ring) (s : ℝ) : (q.polar s).ric = s^2 * (q.polar 1).ric := by
  simp only [Polar.ric, polar]
  ring

end Ring

def amplitude (t : ℝ) := 4*t / (1+t)^3
def pitch (t : ℝ) := -2*t * Real.sqrt (1-t^2) / (1+t)^3

variable {t z : ℝ}

lemma pos_amp (ht : 0 < t) : 0 < amplitude t := by unfold amplitude; positivity

lemma regular (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ico (0:ℝ) 1) :
    (ring t z).Regular := by
  have ht₀ := ht.1
  constructor
  · change 0 < 1-z^2
    nlinarith [hz.1,hz.2]
  · change 0 < 1+z^2+t*(1+z^2)
    positivity
  · change 0 < 1+z^2-t*(1+z^2)
    nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1+z^2 by positivity)]

lemma root_eq (t z : ℝ) : (ring t z).root = (1+z^2) * Real.sqrt (1-t^2) := by
  change Real.sqrt ((1+z^2)^2-(t*(1+z^2))^2) = _
  have hp : 0 < 1+z^2 := by positivity
  rw [show (1+z^2)^2-(t*(1+z^2))^2 = (1+z^2)^2*(1-t^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]

lemma shape_rates (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ico (0:ℝ) 1) (s : ℝ) :
    (ring t z).rates s = s • (ratio z * pitch t, pitch t) := by
  have ht₀ := ht.1
  rw [(regular ht hz).rates, root_eq]
  simp only [Ring.P, Ring.n, ring, ratio, pitch, Prod.smul_mk, smul_eq_mul]
  rw [show 1+z^2+t*(1+z^2) = (1+z^2)*(1+t) by ring]
  congr 1 <;> field_simp
  ring

lemma shape_pair (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ico (0:ℝ) 1) (s : ℝ) :
    ((ring t z).polar s).conformalPair = s^2 • shape t (amplitude t) (ratio z) := by
  have ht₀ := ht.1
  rw [(regular ht hz).pair]
  apply congrArg ((s^2) • ·)
  simp only [shape, Ring.P, Ring.Q, Ring.n, ring, ratio, amplitude]
  rw [show 1+z^2+t*(1+z^2) = (1+z^2)*(1+t) by ring]
  congr 1 <;> field_simp <;> ring

end PS

end TruthMines.Results.RingSpinHolonomy
