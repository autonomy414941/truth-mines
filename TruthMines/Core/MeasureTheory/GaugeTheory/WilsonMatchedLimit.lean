module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMatchedAspect

/-!
# Matched thresholds, compact windows and thermodynamic limits

A pointwise choice of scale suffices for a compact interval. An
explicit common rate uses the stronger, uniform bound on the chosen
scales. The final statement only requires convergence of the measured
covariance along the given net.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect

open WilsonShapeTwo WilsonThermal WilsonSlabExit WilsonBallBridge.Geometry
open BalancedSeam Filter
open scoped Topology

variable {N s : ℕ} [NeZero s] {β r f : ℝ} {Q : Pair}

theorem Test.of_perturbed_ratio (hm : Match (triple.pair N β s) Q f)
    (hr : Q.small^2 / Q.big ≤ 1.004819^2) (hf : f ≤ 0.00030) : Test N β s := by
  apply Test.of_match hm hr
  have hx := (Real.exp_le_exp.mpr hf).trans
    (Real.exp_bound' (x := 0.00030) (by norm_num) (by norm_num) (n := 3) (by decide))
  apply (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem Test.of_perturbed_gates {X : Type*} [MeasurableSpace X] {μ : _root_.MeasureTheory.Measure X}
    {F G F' G' : X → ℝ} {c d : ℝ} (hm : Match (triple.pair N β s) Q f)
    (h : Four μ F G F' G' (Q.small^2) Q.big) (hc : 0 < c) (hd : 0 < d)
    (hcov : relative μ F G (gate F F' c) (gate G G' d) ≤ 0.004819)
    (hf : f ≤ 0.00028) : Test N β s := by
  apply Test.of_gates hm h hc hd (by norm_num) hcov
  have hx := (Real.exp_le_exp.mpr hf).trans
    (Real.exp_bound' (x := 0.00028) (by norm_num) (by norm_num) (n := 3) (by decide))
  apply (mul_le_mul_of_nonneg_left hx
    (by norm_num : (0:ℝ) ≤ (1+0.004819)/(1-0.004819))).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem Test.propagates (h : Test N β s) (hβ : 0 ≤ β) : Propagates N hβ := by
  apply triple.propagates hβ valid_triple (s := s)
  exact Real.log_le_log (ratio_pos N β (3*s) (4*s) (4*s) (4*s)) h

/-- Membership of the original Wilson law in a successful finite
test can be established on a different scale at each coupling. -/
theorem window {K : Set ℝ} (hK : IsCompact K)
    (hb : ∀ β ∈ K, 0 ≤ β) (h : ∀ β ∈ K, ∃ s : ℕ, ∃ hs : NeZero s, @Test N β s hs) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ, ∀ β, ∀ hβ : β ∈ K, ∀ L : ℕ, [NeZero L] →
      M ≤ L → Anchor N (hb β hβ) L (Real.exp (-r)) := by
  apply compact_rate hK hb
  intro b hbk
  obtain ⟨s, hs, ht⟩ := h b hbk
  exact ht.propagates (hb b hbk)

theorem infinite_covariance {I : Type*} {l : Filter I} [l.NeBot]
    {L p w s : I → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (p i)] [∀ i, NeZero (s i)]
    {b : I → ℝ} {C : ℝ} {n : ℕ} (X : ∀ i, SpatialTest (axes (L i) (L i) (L i)) N (w i))
    (hr : 0 < r)
    (h : ∀ᶠ i in l, 0 ≤ b i ∧ Test N (b i) (s i) ∧ r*↑(s i) ≤ 0.00552 ∧
      6*s i ≤ L i ∧ L i ≤ p i ∧ 4*w i < p i ∧ (X i).cap ≤ C)
    (hp : Tendsto p l atTop)
    {z : ℂ} (hz : Tendsto (fun i => (X i).connectedMoment (b i) (p i) n) l (𝓝 z)) :
    ‖z‖ ≤ 7*Real.exp (-r*n)*C^2 := by
  apply le_of_tendsto hz.norm
  filter_upwards [h, hp.eventually (eventually_ge_atTop (4*n))] with i hi hpi
  obtain ⟨hb, ht, hs, hL, hfit, hw, hC⟩ := hi
  exact (ht.covariance hb hr.le hs hL hfit hw (by omega : 2*w i+2*n < p i) hpi
    (X i)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (X i).cap_nonneg hC _) (by positivity))

end TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect
