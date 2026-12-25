module

public import TruthMines.Results.WeakRelay.Statement
import TruthMines.Results.WeakRelay.Witness

/-!
# Proofs for the Three-Quarter Power Law in the Gaussian Relay Channel
-/

noncomputable section

open Filter Topology

namespace TruthMines.Results.WeakRelay

private theorem small_amplitude {s : ℝ} (hs : 0 < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      (∃ D : Code, D.feasible s (u ^ 4) ∧ 0 < D.fresh ∧ Outer s (u ^ 4) D.rate ∧
        direct s + c * u ^ 3 ≤ D.rate) ∧
      ∀ R, Outer s (u ^ 4) R → R ≤ direct s + C * u ^ 3 := by
  obtain ⟨F, h⟩ := Profile.exists_profile hs
  have ha := h.a_pos
  have hc := h.c_pos
  have hlim : 0 < F.a * F.c / (1 + s) := by positivity
  have ho : 0 ≤ outerCoeff s 0 := by unfold outerCoeff; positivity
  refine ⟨F.a * F.c / (1 + s) / 2, outerCoeff s 0 + 1, by positivity, by positivity, ?_⟩
  filter_upwards [near_pos, F.eventually_joint hs h, F.consistent hs h,
    (F.fresh_near hs).filter_mono nhdsWithin_le_nhds,
    (F.gain_limit hs h).eventually (lt_mem_nhds (half_lt_self hlim)),
    ((outer_cont s).continuousAt.eventually (gt_mem_nhds
      (show outerCoeff s 0 < outerCoeff s 0 + 1 by linarith))).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ u in 𝓝 (0 : ℝ), u < 1).filter_mono
      nhdsWithin_le_nhds] with u hu hf hw hp hl hb hu1
  constructor
  · refine ⟨F.design s u, hf.1, ?_, hw, ?_⟩
    · change 0 < Real.sqrt (F.freshPower s u / 2)
      positivity
    linarith only [(lt_div_iff₀ (pow_pos hu 3)).mp hl]
  intro R hR
  linarith only [outer_bound hs hu hu1.le hR,
    mul_le_mul_of_nonneg_left (le_of_lt hb) (show 0 ≤ u ^ 3 from by positivity)]

private def fourth (t : ℝ) := Real.sqrt (Real.sqrt t)

private theorem fourth_limit : Tendsto fourth (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous fourth := by unfold fourth; fun_prop
    have hz : fourth 0 = 0 := by simp [fourth]
    simpa only [hz] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds
      (s := Set.Ioi (0 : ℝ)))
  filter_upwards [near_pos] with t ht
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht)

private theorem fourth_id {t : ℝ} (ht : 0 < t) :
    fourth t ^ 4 = t ∧ fourth t ^ 3 = t ^ ((3 : ℝ) / 4) := by
  unfold fourth
  constructor
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ht.le]
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
  norm_num

public theorem three_quarters : Claim.three_quarters := by
  intro s hs
  obtain ⟨c, C, hc, hC, h⟩ := small_amplitude hs
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [near_pos, fourth_limit.eventually h] with t ht hh
  simpa only [(fourth_id ht).1, (fourth_id ht).2] using hh

end TruthMines.Results.WeakRelay
