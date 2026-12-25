module

public import TruthMines.Results.RepeatedFrameMinimizers.OrthogonalPadding
public import TruthMines.Results.RepeatedFrameMinimizers.PlanarCompetitor

/-!
# Uniform transition bounds for balanced repetitions

For every `k ≥ 1` and every `0 < r < d`, the distance from the transition
exponent at cardinality `kd + r` to two is in `(1/(3k), 2/(k+1)]`.
This establishes a uniform rate for the limit in Glazyrin–Park Conjecture 5.1,
including when dimension and remainder vary with the quotient.
-/

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

variable {d N k r : ℕ}

/-- The interval of optimality is closed at its upper endpoint for all `N ≥ d > 0`. -/
theorem optimalitySet_eq_interval_aux (𝕜 : Type*) [RCLike 𝕜] (hd : 0 < d) (hk : 0 < k)
    (hl : k * d ≤ N) (hu : N ≤ (k + 1) * d) :
    optimalitySet 𝕜 d N = Set.Ioc 0 (transitionExponent 𝕜 d N) := by
  have ht := transitionExponent_mem 𝕜 hd hk hl hu
  have hbdd : BddAbove (optimalitySet 𝕜 d N) := ⟨2, fun _ h ↦ h.2.1⟩
  ext p
  constructor
  · intro hp
    exact ⟨hp.1, le_csSup hbdd hp⟩
  · rintro ⟨hp, hpt⟩
    exact ⟨hp, hpt.trans ht.2.1, fun X hX ↦
      (ht.2.2 X hX).trans (framePotential_antitoneOn hX hp ht.1 hpt)⟩

/-- Strictly below the threshold every minimizer is a balanced repetition. -/
theorem unique_below_transition_aux {𝕜 : Type*} [RCLike 𝕜] (hd : 0 < d) (hk : 0 < k)
    (hl : k * d ≤ N) (hu : N ≤ (k + 1) * d) {p : ℝ} (hp : 0 < p)
    (hpt : p < transitionExponent 𝕜 d N)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X) := by
  have hb := (transitionExponent_mem 𝕜 hd hk hl hu).2.2 X hX
  rw [framePotential_eq_sum_sqOverlap_rpow] at hb
  refine optimality_of_strict_minorant hd hp hX
    (f := fun t ↦ t ^ (transitionExponent 𝕜 d N / 2)) hb ?_ ?_
  · intro t ht ht'
    rcases ht.eq_or_lt with hz | hpos
    · rw [← hz, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_ge hpos ht' (by linarith)
  · exact fun _ ht ht' ↦ Real.rpow_lt_rpow_of_exponent_gt ht ht' (by linarith)

/-- At odd planar cardinalities the tilt family bounds the threshold strictly from above. -/
theorem transitionExponent_planar_lt_aux (𝕜 : Type*) [RCLike 𝕜] (hk : 0 < k) :
    transitionExponent 𝕜 2 (2 * k + 1) < 2 - 1 / (3 * (k : ℝ)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let p := 2 - 1 / (3 * (k : ℝ))
  have hp : 0 < p := by
    have h : 1 / (3 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    unfold p
    linarith
  have hp' : p < 2 := sub_lt_self _ (by positivity)
  have hl : k * 2 ≤ 2 * k + 1 := by omega
  have hu : 2 * k + 1 ≤ (k + 1) * 2 := by omega
  by_contra! h
  have hm : p ∈ optimalitySet 𝕜 2 (2 * k + 1) := by
    rw [optimalitySet_eq_interval_aux 𝕜 (by decide) hk hl hu]
    exact ⟨hp, h⟩
  obtain ⟨X, hX, hE⟩ := planar_tilt_improves 𝕜 hk le_rfl hp'
  have hb := hm.2.2 X hX
  rw [balancedEnergy_linear (by decide) hl hu] at hb
  push_cast at hb
  linarith

/-- Uniform two-sided estimate over every dimension, nonzero remainder and scalar field. -/
theorem uniform_transition_gap_aux (𝕜 : Type*) [RCLike 𝕜] (hk : 0 < k)
    (hr : 0 < r) (hrd : r < d) :
    1 / (3 * (k : ℝ)) < 2 - transitionExponent 𝕜 d (k * d + r) ∧
    2 - transitionExponent 𝕜 d (k * d + r) ≤ 2 / ((k : ℝ) + 1) := by
  have hd : 0 < d := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : k * d ≤ k * d + r := by omega
  have hu : k * d + r ≤ (k + 1) * d := by rw [add_mul, one_mul]; omega
  constructor
  · have h := transitionExponent_le_planar 𝕜 hk (show 0 < d - r by omega) hr
    rw [Nat.sub_add_cancel hrd.le] at h
    linarith only [h, transitionExponent_planar_lt_aux 𝕜 hk]
  · have hm : 2 * (k : ℝ) / (k + 1) ∈ optimalitySet 𝕜 d (k * d + r) := by
      refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), fun X hX ↦ ?_⟩
      exact (repeated_basis_optimality_of_quotient_aux hd hk hl hu (by positivity) le_rfl hX).1
    rw [optimalitySet_eq_interval_aux 𝕜 hd hk hl hu] at hm
    have hid : 2 * (k : ℝ) / (k + 1) + 2 / (k + 1 : ℝ) = 2 := by
      field_simp
    linarith only [hid, hm.2]

/-- The quotient needed for a prescribed accuracy is independent of dimension, nonzero
remainder and field. -/
theorem uniform_transition_limit_aux {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ d r : ℕ, 0 < r → r < d → ∀ (𝕜 : Type*) [RCLike 𝕜],
      |transitionExponent 𝕜 d (k * d + r) - 2| < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨K, fun k hk d r hr hrd 𝕜 _ ↦ ?_⟩
  have hk' : 2 / ε < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
  have hk0 : 0 < (k : ℝ) := lt_trans (by positivity) hk'
  obtain ⟨hlo, hhi⟩ := uniform_transition_gap_aux 𝕜 (by exact_mod_cast hk0 : 0 < k) hr hrd
  rw [abs_sub_comm, abs_of_pos (lt_trans (by positivity) hlo)]
  refine lt_of_le_of_lt hhi ((div_lt_iff₀ (by positivity)).mpr ?_)
  linarith [(div_lt_iff₀ hε).mp hk']

end TruthMines.Results.RepeatedFrameMinimizers
