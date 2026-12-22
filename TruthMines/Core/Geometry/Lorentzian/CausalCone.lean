module

public import TruthMines.Core.Geometry.Lorentzian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native causal cones of a smooth index-one metric

Time-orienting observers in the same timelike cone define the same future
causal vectors. Tensor energy and the Cauchy-curve interface use this same
sign convention: timelike vectors have negative square.
-/
@[expose] public section
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {x : M}
local notation "V" => TangentSpace I x

namespace ObserverFrame

/-- A nonzero vector perpendicular to a timelike direction is spacelike. -/
theorem positive_perpendicular (g : LorentzianMetric I M) {t u : V} (ht : g.form x t t < 0)
    (hu : u ≠ 0) (horth : g.form x t u = 0) :
    0 < g.form x u u := by
  obtain ⟨a, _, ha⟩ := g.index_one x
  have ht0 : t ≠ 0 := by
    intro hz
    simp [hz] at ht
  have hta : g.form x a t ≠ 0 := fun hz ↦ (not_lt_of_gt ht) (ha t hz ht0)
  let c := g.form x a u / g.form x a t
  have hc : c * g.form x a t = g.form x a u := div_mul_cancel₀ _ hta
  let w : V := u - c • t
  have haw : g.form x a w = 0 := by
    simp [w, smul_eq_mul, hc]
  have htw : g.form x t w = -(c * g.form x t t) := by simp [w, horth, smul_eq_mul]
  have hw : w ≠ 0 := by
    intro hw0
    rw [hw0, map_zero, eq_comm, neg_eq_zero] at htw
    have hc0 := (mul_eq_zero.mp htw).resolve_right ht.ne
    exact hu (by simpa [w, hc0] using hw0)
  have hww : g.form x w w = g.form x u u + c^2 * g.form x t t := by
    simp [w, smul_eq_mul, horth, g.symmetric x u t]
    ring
  have hpos := ha w haw hw
  rw [hww] at hpos
  have hsmall := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) ht.le
  linarith

end ObserverFrame

namespace LorentzianMetric

/-- The closed causal cone selected by a timelike reference vector on the same tangent fibre.
The zero vector is included. -/
def FutureCausalAt (g : LorentzianMetric I M) (t v : V) : Prop :=
  g.form x v v ≤ 0 ∧ g.form x t v ≤ 0

/-- Move a closed-cone vector into the timelike interior along its unit reference observer. -/
theorem FutureCausalAt.timelike_perturbation (g : LorentzianMetric I M) {t v : V}
    (ht : g.form x t t = -1) (hv : g.FutureCausalAt t v)
    {ε : ℝ} (hε : 0 < ε) :
    g.form x (v + ε • t) (v + ε • t) < 0 ∧
      g.FutureCausalAt t (v + ε • t) := by
  have htime : g.form x (v + ε • t) (v + ε • t) =
      g.form x v v + 2 * ε * g.form x t v - ε ^ 2 := by
    simp [ht, smul_eq_mul, g.symmetric x v t]
    ring
  have hcross := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ε) hv.2
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hgood : g.form x (v + ε • t) (v + ε • t) < 0 := by rw [htime]; linarith [hv.1]
  refine ⟨hgood, hgood.le, ?_⟩
  simp [ht, smul_eq_mul]
  linarith [hv.2]

/-- Closed future causal vectors selected by the same timelike observer have nonpositive pairing. -/
theorem future_pair_nonpos (g : LorentzianMetric I M) {t u v : V}
    (ht : g.form x t t < 0)
    (hu : g.FutureCausalAt t u) (hv : g.FutureCausalAt t v) :
    g.form x u v ≤ 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hv0 : v = 0
  · simp [hv0]
  let a := -g.form x t u
  let b := -g.form x t v
  have ha : 0 < a := neg_pos.mpr (lt_of_le_of_ne hu.2
    fun hl ↦ (not_lt_of_ge hu.1) (ObserverFrame.positive_perpendicular g ht hu0 hl))
  have hb : 0 < b := neg_pos.mpr (lt_of_le_of_ne hv.2
    fun hl ↦ (not_lt_of_ge hv.1) (ObserverFrame.positive_perpendicular g ht hv0 hl))
  let y := b • u - a • v
  have hy : g.form x t y = 0 := by
    simp [y, a, b, smul_eq_mul]
    ring
  have hz : 0 ≤ g.form x y y := by
    by_cases h0 : y = 0
    · simp [h0]
    · exact (ObserverFrame.positive_perpendicular g ht h0 hy).le
  have hformula : g.form x y y =
      b ^ 2 * g.form x u u + a ^ 2 * g.form x v v - (2 * a * b) * g.form x u v := by
    simp [y, smul_eq_mul, g.symmetric x v u]
    ring
  rw [hformula] at hz
  have hleft := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hu.1
  have hright := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hv.1
  by_contra! hpos
  have hmix : 0 < (2 * a * b) * g.form x u v := mul_pos (by positivity) hpos
  linarith only [hz, hleft, hright, hmix]

/-- A nonzero future causal vector pairs strictly negatively with every
future timelike observer. -/
theorem pair_neg_of_future (g : LorentzianMetric I M) {t u v : V}
    (tt : g.form x t t < 0) (ut : g.form x u u < 0) (tu : g.form x t u < 0)
    (hv : g.FutureCausalAt t v) (nz : v ≠ 0) : g.form x u v < 0 :=
  lt_of_le_of_ne (g.future_pair_nonpos tt ⟨ut.le,tu.le⟩ hv)
    (fun zero => (ObserverFrame.positive_perpendicular g ut nz zero).not_ge hv.1)

end LorentzianMetric
end TruthMines.Core.Geometry.Lorentzian
