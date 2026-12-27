module

public import TruthMines.Results.RingSpinHolonomy.Shape
public import TruthMines.Results.RingSpinHolonomy.FourExceptions
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The four-exception obstruction for the mixed spin curvatures of the ring. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate Set Filter
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

namespace PS

variable {n : ℕ} {t z : ℝ} {A : Law n}

def higher (r : ℝ → Extra n × Extra n) (s : ℝ) : Test n := (0, r s)

lemma scale_eq (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ico (0:ℝ) 1)
    (r : ℝ → Extra n × Extra n) (s : ℝ) :
    let q := ring t z
    ((q.rates s, (q.polar s).ric, (q.polar s).conformalPair), s^3 • r s) =
      arc (rates n (ratio z * pitch t, pitch t))
        (bare n (0,(q.polar 1).ric,shape t (amplitude t) (ratio z))) (higher r) s := by
  dsimp only
  rw [shape_rates ht hz, shape_pair ht hz, Ring.ric_scale]
  simp [arc, bare, rates, higher, smul_smul, pow_succ, mul_assoc]

theorem line_obstruction (h : Natural A) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ B : Finset ℝ, B.card ≤ 4 ∧
      ∀ z ∈ Ico (0:ℝ) 1, ratio z ∉ B →
      ∀ r : ℝ → Extra n × Extra n, ContDiff ℝ 2 r →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ¬Compatible (ring t z) A r s := by
  obtain ⟨B, hB, hF⟩ := h.exceptions ht.1 (pos_amp ht.1) (pitch t)
  refine ⟨B, hB, fun z hz hx r hr => ?_⟩
  have hh : ContDiff ℝ 2 (higher r) := by unfold higher; fun_prop
  have hf := hF (ratio z) hx (((ring t z).polar 1).ric) (higher r) hh
  filter_upwards [hf] with s hs
  intro hc
  apply hs
  have he := scale_eq ht hz r s
  dsimp only at he
  rw [← he]
  unfold Compatible at hc
  dsimp only at hc
  rw [Polar.reduce _ _ _ A |>.1, Polar.reduce _ _ _ A |>.2] at hc
  exact hc

end PS

end TruthMines.Results.RingSpinHolonomy
