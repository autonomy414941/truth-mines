module
public import TruthMines.Results.WilsonAdjointEdge.Cylinder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Simultaneous cap tests for fixed unit directions on arbitrary sets of links. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Gibbs

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def tests (s : Finset (Link4D L)) (u v : Link4D L → Spin) (r : ℝ) : Set (GaugeConfig 2 L) :=
  Set.pi (s : Set (Link4D L)) (fun e => cap (u e) (v e) r)

variable {s : Finset (Link4D L)} {u v : Link4D L → Spin} {r : ℝ}

omit [∀ i, NeZero (L i)] in
theorem mem_tests {U : GaugeConfig 2 L} :
    U ∈ tests s u v r ↔ ∀ e ∈ s, dist (u e) (rot (U e) (v e)) < r := Iff.rfl

omit [∀ i, NeZero (L i)] in
theorem tests_meas (s : Finset (Link4D L)) (u v : Link4D L → Spin) (r : ℝ) :
    MeasurableSet (tests s u v r) :=
  MeasurableSet.pi s.countable_toSet fun _ _ => cap_meas _ _ _

omit [∀ i, NeZero (L i)] in
theorem tests_uses (s : Finset (Link4D L)) (u v : Link4D L → Spin) (r : ℝ) :
    Uses s (tests s u v r) := by
  intro U V he
  rw [mem_tests, mem_tests]
  exact ⟨fun h e he' => by rw [← he e he']; exact h e he',
    fun h e he' => by rw [he e he']; exact h e he'⟩

theorem haar_tests (s : Finset (Link4D L)) (u v : Link4D L → Spin) (r : ℝ) :
    (configHaar 2 L).real (tests s u v r) =
      ∏ e ∈ s, (sunHaar 2).real (cap (u e) (v e) r) := by
  simp only [Measure.real, configHaar, tests, Measure.pi_pi_finset, ENNReal.toReal_prod]

theorem haar_bounds (hu : ∀ e ∈ s, ‖u e‖ = 1) (hv : ∀ e ∈ s, ‖v e‖ = 1)
    (hr : 0 < r) (hr' : r ≤ 1) :
    (r^2 / 32)^s.card ≤ (configHaar 2 L).real (tests s u v r) ∧
    (configHaar 2 L).real (tests s u v r) ≤ (3*r^2)^s.card := by
  rw [haar_tests, ← Finset.prod_const, ← Finset.prod_const]
  constructor
  · exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun e he => (cap_bounds hr hr' (hu e he) (hv e he)).1)
  · exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
      (fun e he => (cap_bounds hr hr' (hu e he) (hv e he)).2)

theorem wilson_bounds (hu : ∀ e ∈ s, ‖u e‖ = 1) (hv : ∀ e ∈ s, ‖v e‖ = 1)
    (hr : 0 < r) (hr' : r ≤ 1) {β B : ℝ} (hb : β ∈ Icc 0 B) :
    (Real.exp (-(12*B)) * (r^2 / 32))^s.card ≤
      (wilsonMeasure 2 L β).real (tests s u v r) ∧
    (wilsonMeasure 2 L β).real (tests s u v r) ≤
      (Real.exp (12*B) * (3*r^2))^s.card := by
  obtain ⟨h1,h2⟩ := cylinder hb (tests_meas s u v r) (tests_uses s u v r)
  obtain ⟨h3,h4⟩ := haar_bounds hu hv hr hr'
  rw [mul_comm (12*B) _, Real.exp_nat_mul] at h1 h2
  rw [mul_pow, mul_pow, Real.exp_neg, inv_pow]
  exact ⟨(inv_mul_le_iff₀ (by positivity)).mpr (h3.trans h2),
    h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))⟩

end Gibbs

end
end
end TruthMines.Results.WilsonAdjointEdge
