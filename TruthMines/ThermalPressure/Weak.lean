module

public import TruthMines.ThermalPressure.Fast
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Decay

/-!
# A low-energy thermal band at weak coupling
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.YangMills4DPlaquetteCorrelationLength
open Filter Topology

private theorem rate_test {A : ℕ → ℝ} {M a β B : ℝ}
    (hβ : 0 < β) (ha : Tendsto A atTop (𝓝 a)) (hp : ∀ n, a < A n)
    (hm : Tendsto (fun n : ℕ => -Real.log (A n - a) / n) atTop (𝓝 M))
    (h : ∀ n k : ℕ, A (n+1) - A (n+1+k) ≤ β^2 * Real.exp (-B)^(n+1)) :
    B ≤ M := by
  have h0 (i : ℕ) : A (i+1) - a ≤ β^2 * Real.exp (-B)^(i+1) := by
    have ht : Tendsto (fun k : ℕ => i+1+k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_add_left k (i+1)) tendsto_id
    exact le_of_tendsto ((ha.comp ht).const_sub (A (i+1)))
      (Filter.Eventually.of_forall (h i))
  have ht : Tendsto (fun n : ℕ => B - Real.log (β^2) / (n:ℝ)) atTop (𝓝 B) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := Real.log (β^2))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub B
  apply le_of_tendsto_of_tendsto ht hm
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hz := Real.log_le_log (sub_pos.mpr (hp (i+1))) (h0 i)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (Real.exp (-B)), Real.log_exp] at hz
  have hi : (0:ℝ) < (↑(i+1:ℕ):ℝ) := by positivity
  change B - Real.log (β^2) / (↑(i+1:ℕ):ℝ) ≤ -Real.log (A (i+1) - a) / (↑(i+1:ℕ):ℝ)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hi]
  linarith

/-- A bound on the nonstationary rate in every periodic limit produces
a single compact thermal band on every sufficiently large torus. -/
theorem slow_band {β c a B : ℝ} (hβ : 0 < β) (ha : a < B)
    (h : ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig 2)}, IsEvenTimePeriodicLimit 2 β μ →
      Mesoscopic.DecayBound β μ c a) :
    ∃ q δ : ℝ, 0 < q ∧ q < 1 ∧ 0 < δ ∧ ∃ N : ℕ,
      ∀ (L : ℕ) [NeZero L] (m : ℕ), N ≤ L → N ≤ m →
        δ * L^3 ≤ magneticMass L hβ.le (2*m) (Real.exp (-B)) q := by
  by_contra h0
  obtain ⟨μ,hμ,hf⟩ := fast_limit hβ.le (Real.exp_pos _).le h0
  obtain ⟨_,_,_,_,ht,hp,_,_,hle,hm⟩ := h hμ
  exact ha.not_ge ((rate_test hβ ht hp hm hf).trans hle)

theorem weak_band :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop, ∀ (hβ : 0 < β),
      0 < K * Mesoscopic.inverseScale β ∧
      ∃ q δ : ℝ, 0 < q ∧ q < 1 ∧ 0 < δ ∧ ∃ N : ℕ,
        ∀ (L : ℕ) [NeZero L] (m : ℕ), N ≤ L → N ≤ m →
          δ * L^3 ≤ magneticMass L hβ.le (2*m) (Real.exp (-(K * Mesoscopic.inverseScale β))) q := by
  obtain ⟨c,K,_,hk,h⟩ := Mesoscopic.nonstationary_rate (N := 2) (by decide)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (Real.exp 1)] with β hb h1
  intro hβ
  have hi : 0 < Mesoscopic.inverseScale β := Real.rpow_pos_of_pos
    (Mesoscopic.rate_positive h1) _
  exact ⟨by positivity, slow_band hβ (by linarith [mul_pos hk hi] :
    K * Mesoscopic.inverseScale β < 2*K * Mesoscopic.inverseScale β) hb⟩

end TruthMines.ThermalPressure
