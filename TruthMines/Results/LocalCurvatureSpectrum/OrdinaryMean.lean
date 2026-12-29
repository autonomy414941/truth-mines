module

public import TruthMines.Core.RingTheory.LocalHomological.BettiMean

@[expose] public noncomputable section

namespace TruthMines.Results.LocalCurvatureSpectrum

open TruthMines.Core.RingTheory.LocalHomological Filter
open scoped Topology

/-- The normalized sequence is not eventually exponentially small. -/
def SubexpLower (v : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ K : ℕ, ∃ N ≥ K, η^N ≤ v N

/-- There are normalized centers with arbitrarily small starting-boundary
mass, even when no positive polynomial moment can be annihilated. -/
theorem exists_center_first {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r t ε : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1) (hε : 0 < ε)
    (hg : SubexpUpper (normalized b r)) (hl : SubexpLower (normalized b r)) :
    ∃ N : ℕ, coefficient b r t N 0 * b 0 ≤ ε := by
  let η := (1+t)/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hη' : η < 1 := by dsimp [η]; linarith
  have htη : t < η := by dsimp [η]; linarith
  have hratio : t/η < 1 := (div_lt_one hη).mpr htη
  have hlim : Tendsto (fun n : ℕ => b 0 * (t/η)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg ht.le hη.le) hratio).const_mul (b 0)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨N,hNK,hN⟩ := hl η hη hη' K
  refine ⟨N, ?_⟩
  have hp := mass_pos hb hr ht ht' hg N
  have hmass := (hN.trans (mass_ge_center (fun n => (hb n).le) hr ht ht' hg N))
  rw [coefficient_mul hr, normalized, pow_zero, div_one, window, Nat.dist_zero_left]
  calc
    _ ≤ (b 0 * t^N) / η^N :=
      div_le_div_of_nonneg_left (mul_nonneg (hb 0).le (pow_nonneg ht.le _)) (pow_pos hη _) hmass
    _ = b 0 * (t/η)^N := by
      have h : (t/η)^N = t^N/η^N := div_pow _ _ _
      rw [h, mul_div_assoc]
    _ ≤ ε := le_of_lt (hK N hNK)

theorem exists_rateMean {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r : ℝ} (hr : 0 < r) (hg : SubexpUpper (normalized b r))
    (hl : SubexpLower (normalized b r)) : Nonempty (RateMean b r) := by
  choose center hcenter using fun j => exists_center_first hb hr (aperture_pos j)
    (aperture_lt_one j) (tolerance_pos j) hg hl
  exact ⟨buildRateMean hb hr hg center hcenter⟩

theorem envelope_SubexpLower {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (hr : 0 < r) (hg : SubexpUpper (normalized b r))
    (hl : SubexpLower (normalized b r)) : SubexpLower (normalized (envelope b r) r) := by
  intro η hη hη' K
  obtain ⟨N,hNK,hN⟩ := hl η hη hη' K
  exact ⟨N,hNK,hN.trans (normalized_envelope_dominates hb hr hg N)⟩

/-- An exact exponential growth rate yields a single normalized positive
mean, without requiring an unbounded polynomial moment. -/
theorem exists_envelopeRateMean {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r : ℝ} (hr : 0 < r) (hu : SubexpUpper (normalized b r))
    (hl : SubexpLower (normalized b r)) :
    Nonempty (RateMean (envelope b r) r) :=
  exists_rateMean (envelope_pos hb hr hu) hr
    (envelope_SubexpUpper (fun n => (hb n).le) hr hu)
    (envelope_SubexpLower (fun n => (hb n).le) hr hu hl)

end TruthMines.Results.LocalCurvatureSpectrum
