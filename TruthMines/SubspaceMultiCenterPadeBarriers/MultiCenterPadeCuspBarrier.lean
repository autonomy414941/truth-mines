import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Placewise `{0, 1, ∞}` Cusp Disjointness, Multi-Center Jet Additivity, and Conditional Saddle-Point Inequality

Establishes placewise `{0, 1, ∞}` cusp disjointness, Chinese-Remainder jet-multiplicity degree
additivity across distinct centers `z₁, ..., zₖ`, and a conditional numerical `Ω(W / log W)`
saddle-point lower bound under partitioned gain and additive exponential row-budget hypotheses:

1. **Placewise `{0, 1, ∞}` Cusp Disjointness (`cusp_proximity_pairwise_disjoint_nonarch`,
   `cusp_proximity_pairwise_disjoint_arch`)**:
   At every non-archimedean place (`v x < 1`, `v (1 - x) < 1`, `1 < v x`) and every archimedean
   place (`w x < 1 / 2`, `w (1 - x) < 1 / 2`, `2 < w x`), the three cusp-proximity regimes are
   pairwise disjoint; hence each place contributes valuation decay to at most one cusp.
2. **Chinese-Remainder Multi-Center Jet-Dimension Additivity (`multicenter_coprime_jet_dvd`)**:
   Over any field `K`, if `z : Fin k → K` is injective and `(X - C (z j)) ^ (M j) ∣ P` for every
   `j : Fin k`, then `(∏ j : Fin k, (X - C (z j)) ^ (M j)) ∣ P`, forcing `∑ j, M j ≤ P.natDegree`
   whenever `P ≠ 0`.
3. **Conditional Multi-Center Numerical Saddle-Point Inequality
   (`multicenter_hermite_pade_saddle_point_barrier`)**:
   Combining partitioned valuation gains `∑ j, G j ≤ G_net` with additive row budgets
   `∑ j, (α j / 4) * exp (α j * m / 3) ≤ rowRatio` forces `min (1 / 6) (c₀ / 4) * (W / log W) ≤ G_net`
   uniformly across every number of centers `k ≥ 1`, dimension `m ≥ 1`, and weight profile `α j ∈ (0, 1]`.
-/

set_option autoImplicit false

namespace TruthMines.SubspaceMultiCenterPadeBarriers

open scoped BigOperators Polynomial

/-- **Non-Archimedean `{0, 1, ∞}` Cusp Disjointness**:
For any non-archimedean absolute value `v` on a field `K` and any `x ∈ K`, the three strict
cusp-proximity conditions `v x < 1` (near `0`), `v (1 - x) < 1` (near `1`), and `1 < v x` (near `∞`)
are pairwise mutually exclusive. -/
theorem cusp_proximity_pairwise_disjoint_nonarch {K : Type*} [Field K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (x : K) :
    ¬ (v x < 1 ∧ v (1 - x) < 1) ∧
    ¬ (v x < 1 ∧ 1 < v x) ∧
    ¬ (v (1 - x) < 1 ∧ 1 < v x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hx, h1x⟩
    have h1 : (1 : ℝ) ≤ max (v (1 - x)) (v x) := by
      calc
        (1 : ℝ) = v 1 := (map_one v).symm
        _ = v ((1 - x) + x) := by ring_nf
        _ ≤ max (v (1 - x)) (v x) := hv (1 - x) x
    have hlt : (1 : ℝ) < 1 := lt_of_le_of_lt h1 (max_lt h1x hx)
    linarith
  · rintro ⟨hx, hinf⟩
    linarith
  · rintro ⟨h1x, hinf⟩
    have hle : v x ≤ max (v (1 - x)) (v 1) := by
      calc
        v x = v (-(1 - x) + 1) := by ring_nf
        _ ≤ max (v (-(1 - x))) (v 1) := hv (-(1 - x)) 1
        _ = max (v (1 - x)) (v 1) := by rw [map_neg_eq_map]
    rw [map_one] at hle
    have hmax1 : max (v (1 - x)) 1 = 1 := max_eq_right h1x.le
    linarith

/-- **Archimedean `{0, 1, ∞}` Cusp Disjointness**:
For any absolute value `w` on a field `K` and any `x ∈ K`, the three archimedean cusp neighborhoods
`w x < 1 / 2`, `w (1 - x) < 1 / 2`, and `2 < w x` are pairwise mutually exclusive. -/
theorem cusp_proximity_pairwise_disjoint_arch {K : Type*} [Field K]
    (w : AbsoluteValue K ℝ) (x : K) :
    ¬ (w x < 1 / 2 ∧ w (1 - x) < 1 / 2) ∧
    ¬ (w x < 1 / 2 ∧ 2 < w x) ∧
    ¬ (w (1 - x) < 1 / 2 ∧ 2 < w x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hx, h1x⟩
    have h1 : (1 : ℝ) ≤ w (1 - x) + w x := by
      calc
        (1 : ℝ) = w 1 := (map_one w).symm
        _ = w ((1 - x) + x) := by ring_nf
        _ ≤ w (1 - x) + w x := w.add_le (1 - x) x
    linarith
  · rintro ⟨hx, hinf⟩
    linarith
  · rintro ⟨h1x, hinf⟩
    have hle : w x ≤ w (1 - x) + 1 := by
      calc
        w x = w (1 - (1 - x)) := by ring_nf
        _ ≤ w 1 + w (-(1 - x)) := by
          simpa [sub_eq_add_neg] using w.add_le 1 (-(1 - x))
        _ = w (1 - x) + 1 := by rw [map_one, map_neg_eq_map]; ring
    linarith

/-- **Chinese-Remainder Multi-Center Jet Divisibility and Degree Additivity**:
Over any field `K`, if `z : Fin k → K` is injective and `(X - C (z j)) ^ (M j) ∣ P` at every center
`j : Fin k`, then `∏ j : Fin k, (X - C (z j)) ^ (M j) ∣ P`, and any nonzero `P` satisfies
`∑ j : Fin k, M j ≤ P.natDegree`. -/
theorem multicenter_coprime_jet_dvd {K : Type*} [Field K] {k : ℕ}
    {z : Fin k → K} (hz : Function.Injective z) (M : Fin k → ℕ)
    {P : K[X]} (hdvd : ∀ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (M j) ∣ P) :
    (∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (M j)) ∣ P ∧
      (P ≠ 0 → ∑ j : Fin k, M j ≤ P.natDegree) := by
  have hcop :
      Set.Pairwise (↑(Finset.univ : Finset (Fin k))) fun i j =>
        IsCoprime ((Polynomial.X - Polynomial.C (z i)) ^ (M i))
                  ((Polynomial.X - Polynomial.C (z j)) ^ (M j)) := by
    intro i _ j _ hij
    have hne : z i ≠ z j := fun h => hij (hz h)
    have hsub_ne : z j - z i ≠ 0 := sub_ne_zero.mpr hne.symm
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (z i))
                          (Polynomial.X - Polynomial.C (z j)) := by
      refine ⟨Polynomial.C ((z j - z i)⁻¹), -Polynomial.C ((z j - z i)⁻¹), ?_⟩
      have hid :
          Polynomial.C ((z j - z i)⁻¹) * (Polynomial.X - Polynomial.C (z i)) +
            -Polynomial.C ((z j - z i)⁻¹) * (Polynomial.X - Polynomial.C (z j)) =
          Polynomial.C ((z j - z i)⁻¹) * (Polynomial.C (z j) - Polynomial.C (z i)) := by
        ring
      rw [hid, ← Polynomial.C_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hsub_ne, Polynomial.C_1]
    exact hlin.pow
  have hprod_dvd :
      (∏ j ∈ (Finset.univ : Finset (Fin k)), (Polynomial.X - Polynomial.C (z j)) ^ (M j)) ∣ P :=
    Finset.prod_dvd_of_coprime hcop fun j _ => hdvd j
  refine ⟨hprod_dvd, fun hP => ?_⟩
  have hdeg_prod :
      (∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (M j)).natDegree = ∑ j : Fin k, M j := by
    rw [Polynomial.natDegree_prod _ _ fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [← hdeg_prod]
  exact Polynomial.natDegree_le_of_dvd hprod_dvd hP

/-- **Conditional Multi-Center Numerical Saddle-Point `Ω(W / log W)` Inequality**:
Across any number of distinct centers `k ≥ 1` (`Fin k`), if placewise cusp disjointness partitions
the valuation gain (`∀ j, 0 ≤ G j` and `∑ j, G j ≤ G_net`) while center `j` has average valuation
gain `α j ∈ (0, 1]` and additive Taylor-cone row ratio
`∑ j : Fin k, (α j / 4) * Real.exp (α j * (m : ℝ) / 3) ≤ rowRatio`, then any determinantal
contradiction balance `(t + G_net) / (m + 1) + c₀ * rowRatio ≤ ∑ j : Fin k, α j * G j`
with `W ≤ t + G_net` (`16 ≤ W`, `0 < c₀`, `0 ≤ t`, `0 < G_net`, `1 ≤ m`) forces
`min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_net`. -/
theorem multicenter_hermite_pade_saddle_point_barrier
    {c₀ W t G_net rowRatio : ℝ} (hc₀ : 0 < c₀) (hW : 16 ≤ W) (_ht : 0 ≤ t) (hG_pos : 0 < G_net)
    (hW_tot : W ≤ t + G_net)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (α G : Fin k → ℝ)
    (hα_pos : ∀ j : Fin k, 0 < α j) (hα_le1 : ∀ j : Fin k, α j ≤ 1)
    (hG_nn : ∀ j : Fin k, 0 ≤ G j) (hG_sum : ∑ j : Fin k, G j ≤ G_net)
    (hrow_add : ∑ j : Fin k, (α j / 4) * Real.exp (α j * (m : ℝ) / 3) ≤ rowRatio)
    (hcontra : (t + G_net) / ((m : ℝ) + 1) + c₀ * rowRatio ≤ ∑ j : Fin k, α j * G j) :
    min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤ G_net := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ α hne
  set α_max := α j_max
  have hαm_pos : 0 < α_max := hα_pos j_max
  have hαm_le1 : α_max ≤ 1 := hα_le1 j_max
  have hgain_le : ∑ j : Fin k, α j * G j ≤ α_max * G_net := by
    calc
      ∑ j : Fin k, α j * G j
        ≤ ∑ j : Fin k, α_max * G j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hj_max j hj) (hG_nn j)
      _ = α_max * ∑ j : Fin k, G j := (Finset.mul_sum _ _ _).symm
      _ ≤ α_max * G_net := mul_le_mul_of_nonneg_left hG_sum hαm_pos.le
  have hrow_ge : (α_max / 4) * Real.exp (α_max * (m : ℝ) / 3) ≤ rowRatio := by
    refine le_trans ?_ hrow_add
    exact Finset.single_le_sum (f := fun j : Fin k => (α j / 4) * Real.exp (α j * (m : ℝ) / 3))
      (fun j _ => mul_nonneg (by linarith [hα_pos j]) (Real.exp_pos _).le)
      (Finset.mem_univ j_max)
  have hsingle :
      (t + G_net) / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) ≤
        α_max * G_net := by
    linarith [mul_le_mul_of_nonneg_left hrow_ge hc₀.le, hcontra, hgain_le]
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  by_cases hcase : α_max * ((m : ℝ) + 1) ≤ 6 * Real.log W
  · have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : W / ((m : ℝ) + 1) ≤ α_max * G_net := by
      have hw_div : W / ((m : ℝ) + 1) ≤ (t + G_net) / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right hW_tot hm1_pos.le
      have hterm_nn : 0 ≤ c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) :=
        mul_nonneg hc₀.le (mul_nonneg (by linarith) (Real.exp_pos _).le)
      linarith
    have h2 : (1 / 6 : ℝ) * (W / Real.log W) ≤ G_net := by
      rw [div_le_iff₀ hm1_pos] at h1
      rw [mul_div_assoc', div_le_iff₀ hlogW_pos]
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg (by linarith) hlogW_pos.le)) h2
  · replace hcase : 6 * Real.log W < α_max * ((m : ℝ) + 1) := lt_of_not_ge hcase
    -- Since m ≥ 1, m + 1 ≤ 2 * m, so α_max * m / 3 ≥ (α_max * (m + 1)) / 6 > log W
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp_gt : W ≤ Real.exp (α_max * (m : ℝ) / 3) := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < W)]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hlogW_ge1 : (1 : ℝ) ≤ Real.log W := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        calc
          (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
          _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
            mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
          _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      have hexp1_le4 : Real.exp 1 ≤ 4 := by
        rw [Real.exp_neg] at hquarter
        have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have hmul := mul_le_mul_of_nonneg_right hquarter he1_pos.le
        rw [inv_mul_cancel₀ he1_pos.ne'] at hmul
        linarith
      exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
    have h2 : (c₀ / 4) * (W / Real.log W) ≤ G_net := by
      have hc_le : c₀ * ((α_max / 4) * W) ≤ α_max * G_net := by
        have hpos_t : 0 ≤ (t + G_net) / ((m : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
        have hmul_w : c₀ * ((α_max / 4) * W) ≤ c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_gt (by linarith)) hc₀.le
        linarith
      have hcancel : (c₀ / 4) * W ≤ G_net := by
        nlinarith [hαm_pos, hc_le]
      calc
        (c₀ / 4) * (W / Real.log W)
          ≤ (c₀ / 4) * W :=
            mul_le_mul_of_nonneg_left (div_le_self (by linarith) hlogW_ge1) (by linarith)
        _ ≤ G_net := hcancel
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (by linarith) hlogW_pos.le)) h2

end TruthMines.SubspaceMultiCenterPadeBarriers
