import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multivariate Roth–Dyson Index Concentration and Polylogarithmic-in-Degree Variable Threshold

Explains and machine-verifies the structural phase transition between:
- **Single-variable (`m = 1`) Galois trap** (`SinglePointGaloisSiegelBarrier.lean`), where imposing
  vanishing of order `M` at a degree-`e` algebraic number `α` forces `e * M ≤ D` (trapping the
  approximation exponent at Liouville's `e`), and
- **Multivariate (`m ≥ 2`) polylogarithmic-in-degree threshold** (`EffectiveRoth.lean`, where
  `rothExplicitThreshold e n = 2 ^ (2^64 * (n+1)^6 * (log₂(e*(n+1)) + 2)^5)` depends on the degree
  `e = f.natDegree` only through `log₂(e * (n + 1))`):

1. **`cosh_le_exp_two_sq`**:
   Elementary pure-kernel proof (via `Real.add_one_le_exp` alone, zero power-series truncation) that
   `(exp u + exp (-u)) / 2 ≤ exp (2 * u ^ 2)` for all `|u| ≤ 1 / 2`.
2. **`card_subthreshold_multiIndices_le`**:
   Across the `m`-dimensional degree box `Fin m → Fin (D + 1)` (`D ≥ 1`), for every `0 ≤ ϑ < 1 / 2`,
   `#{j | ∑ i, (j i : ℝ) ≤ ϑ * m * D} ≤ (D + 1) ^ m * exp (-(m : ℝ) * (1 / 2 - ϑ) ^ 2 / 2)`.
3. **`multivariate_siegel_beats_galois_degree`**:
   For every degree `e ≥ 1` and `0 ≤ ϑ < 1 / 2`, as soon as `(2 * log e) / (1 / 2 - ϑ) ^ 2 < m`
   (i.e., `m = Θ((n + 1)^2 * log e)` at `1 / 2 - ϑ ≍ 1 / (n + 1)`), the Galois-multiplied constraint
   count satisfies `e * #{j | ∑ i, (j i : ℝ) ≤ ϑ * m * D} < (D + 1) ^ m`.
-/

set_option autoImplicit false

namespace TruthMines.SubspaceMultiCenterPadeBarriers

open scoped BigOperators Classical

/-- Elementary hyperbolic cosine Gaussian upper bound on `[-1/2, 1/2]` using only `1 + x ≤ exp x`. -/
lemma cosh_le_exp_two_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (2 * u ^ 2) := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
  have h1_sub_pos : 0 < 1 - u := by linarith
  have h1_add_pos : 0 < 1 + u := by linarith
  have hexp_pos_le : Real.exp u ≤ 1 / (1 - u) := by
    have h := Real.add_one_le_exp (-u)
    rw [show -u + 1 = 1 - u by ring, Real.exp_neg] at h
    have hmul : (1 - u) * Real.exp u ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
      rwa [inv_mul_cancel₀ (Real.exp_pos u).ne'] at this
    exact (le_div_iff₀ h1_sub_pos).mpr (by linarith)
  have hexp_neg_le : Real.exp (-u) ≤ 1 / (1 + u) := by
    have h := Real.add_one_le_exp u
    rw [add_comm] at h
    rw [Real.exp_neg]
    have hmul : (1 + u) * (Real.exp u)⁻¹ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Real.exp_pos u).le)
      rwa [mul_inv_cancel₀ (Real.exp_pos u).ne'] at this
    exact (le_div_iff₀ h1_add_pos).mpr (by linarith)
  have h1_u2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have hsum_rat : (1 / (1 - u) + 1 / (1 + u)) / 2 = 1 / (1 - u ^ 2) := by
    field_simp [h1_sub_pos.ne', h1_add_pos.ne', h1_u2_pos.ne']
    ring
  have hrat_le : 1 / (1 - u ^ 2) ≤ 1 + 2 * u ^ 2 := by
    rw [div_le_iff₀ h1_u2_pos]
    have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  calc
    (Real.exp u + Real.exp (-u)) / 2
      ≤ (1 / (1 - u) + 1 / (1 + u)) / 2 := by linarith
    _ = 1 / (1 - u ^ 2) := hsum_rat
    _ ≤ 1 + 2 * u ^ 2 := hrat_le
    _ ≤ Real.exp (2 * u ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * u ^ 2)

/-- Centered coordinate `((a : ℕ) - D / 2) / D ∈ [-1/2, 1/2]` on `Fin (D + 1)`. -/
noncomputable def centeredCoord (D : ℕ) (a : Fin (D + 1)) : ℝ :=
  (((a : ℕ) : ℝ) - (D : ℝ) / 2) / (D : ℝ)

lemma abs_centeredCoord_le_half {D : ℕ} (hD : 1 ≤ D) (a : Fin (D + 1)) :
    |centeredCoord D a| ≤ 1 / 2 := by
  unfold centeredCoord
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hD)
  have ha_le : ((a : ℕ) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp a.isLt
  have ha_nn : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, abs_le]
  constructor <;> linarith

lemma centeredCoord_rev {D : ℕ} (hD : 1 ≤ D) (a : Fin (D + 1)) :
    centeredCoord D (Fin.rev a) = -centeredCoord D a := by
  unfold centeredCoord
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hD)
  have ha_le : (a : ℕ) ≤ D := Nat.lt_succ_iff.mp a.isLt
  have hrev : ((Fin.rev a : ℕ) : ℝ) = (D : ℝ) - ((a : ℕ) : ℝ) := by
    rw [Fin.val_rev]
    have : D + 1 - (a + 1) = D - a := Nat.succ_sub_succ D a
    rw [this, Nat.cast_sub ha_le]
  rw [hrev]
  field_simp [hD_pos.ne']
  ring

lemma sum_exp_centeredCoord_le {D : ℕ} (hD : 1 ≤ D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ a : Fin (D + 1), Real.exp (-t * centeredCoord D a)) ≤
      ((D : ℝ) + 1) * Real.exp (t ^ 2 / 2) := by
  set S := ∑ a : Fin (D + 1), Real.exp (-t * centeredCoord D a)
  have hrev_sum :
      (∑ a : Fin (D + 1), Real.exp (-t * centeredCoord D (Fin.rev a))) = S :=
    Equiv.sum_comp Fin.revPerm (fun a => Real.exp (-t * centeredCoord D a))
  have h2S :
      2 * S = ∑ a : Fin (D + 1),
        (Real.exp (-t * centeredCoord D a) + Real.exp (t * centeredCoord D a)) := by
    calc
      2 * S = S + ∑ a : Fin (D + 1), Real.exp (-t * centeredCoord D (Fin.rev a)) := by
        rw [hrev_sum]; ring
      _ = ∑ a : Fin (D + 1),
            (Real.exp (-t * centeredCoord D a) + Real.exp (-t * centeredCoord D (Fin.rev a))) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ a : Fin (D + 1),
            (Real.exp (-t * centeredCoord D a) + Real.exp (t * centeredCoord D a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [centeredCoord_rev hD a]
        congr 1; congr 1; ring
  have hterm : ∀ a : Fin (D + 1),
      Real.exp (-t * centeredCoord D a) + Real.exp (t * centeredCoord D a) ≤
        2 * Real.exp (t ^ 2 / 2) := by
    intro a
    have hxc := abs_centeredCoord_le_half hD a
    have hu : |t * centeredCoord D a| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc
        t * |centeredCoord D a| ≤ 1 * (1 / 2) :=
          mul_le_mul ht1 hxc (abs_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have hc := cosh_le_exp_two_sq hu
    have h2u2 : 2 * (t * centeredCoord D a) ^ 2 ≤ t ^ 2 / 2 := by
      have hsq : (centeredCoord D a) ^ 2 ≤ 1 / 4 := by
        rw [abs_le] at hxc
        nlinarith [hxc.1, hxc.2]
      nlinarith
    have hexp_le : Real.exp (2 * (t * centeredCoord D a) ^ 2) ≤ Real.exp (t ^ 2 / 2) :=
      Real.exp_le_exp.mpr h2u2
    have hneg : -t * centeredCoord D a = -(t * centeredCoord D a) := by ring
    rw [hneg]
    linarith
  have hsum_le :
      2 * S ≤ ∑ _a : Fin (D + 1), (2 * Real.exp (t ^ 2 / 2)) := by
    rw [h2S]
    exact Finset.sum_le_sum fun a _ => hterm a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum_le
  linarith

/-- Sub-threshold multi-index subset `{j : Fin m → Fin (D + 1) | ∑ i, (j i : ℝ) ≤ ϑ * m * D}`. -/
noncomputable def subthresholdBox (m D : ℕ) (ϑ : ℝ) : Finset (Fin m → Fin (D + 1)) :=
  Finset.univ.filter fun j => (∑ i : Fin m, ((j i : ℕ) : ℝ)) ≤ ϑ * (m : ℝ) * (D : ℝ)

/-- **Exponential Index Concentration on the Multivariate Degree Box**:
For every `m ≥ 1`, `D ≥ 1`, and `0 ≤ ϑ < 1 / 2`,
`((subthresholdBox m D ϑ).card : ℝ) ≤ ((D : ℝ) + 1) ^ m * exp (-(m : ℝ) * (1 / 2 - ϑ) ^ 2 / 2)`. -/
theorem card_subthresholdBox_le {m D : ℕ} (hD : 1 ≤ D) {ϑ : ℝ}
    (hϑ0 : 0 ≤ ϑ) (hϑ_half : ϑ < 1 / 2) :
    ((subthresholdBox m D ϑ).card : ℝ) ≤
      ((D : ℝ) + 1) ^ m * Real.exp (-(m : ℝ) * (1 / 2 - ϑ) ^ 2 / 2) := by
  set t : ℝ := 1 / 2 - ϑ
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_le1 : t ≤ 1 := by dsimp [t]; linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hD)
  let g : Fin (D + 1) → ℝ := fun a => Real.exp (-t * centeredCoord D a)
  have hprod_fact :
      (∑ j : Fin m → Fin (D + 1), ∏ i : Fin m, g (j i)) =
        (∑ a : Fin (D + 1), g a) ^ m := by
    have h1 := (Fintype.prod_sum (fun (_ : Fin m) (a : Fin (D + 1)) => g a)).symm
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hupper :
      (∑ j : Fin m → Fin (D + 1), ∏ i : Fin m, g (j i)) ≤
        ((D : ℝ) + 1) ^ m * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
    rw [hprod_fact]
    have h1d := sum_exp_centeredCoord_le hD ht_pos.le ht_le1
    have h1d_nn : 0 ≤ ∑ a : Fin (D + 1), g a :=
      Finset.sum_nonneg fun a _ => (Real.exp_pos _).le
    calc
      (∑ a : Fin (D + 1), g a) ^ m
        ≤ (((D : ℝ) + 1) * Real.exp (t ^ 2 / 2)) ^ m := pow_le_pow_left₀ h1d_nn h1d m
      _ = ((D : ℝ) + 1) ^ m * (Real.exp (t ^ 2 / 2)) ^ m := mul_pow _ _ m
      _ = ((D : ℝ) + 1) ^ m * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring
  have hlower_each : ∀ j ∈ subthresholdBox m D ϑ,
      Real.exp ((m : ℝ) * t ^ 2) ≤ ∏ i : Fin m, g (j i) := by
    intro j hj
    rw [subthresholdBox, Finset.mem_filter] at hj
    have hsum_j : (∑ i : Fin m, ((j i : ℕ) : ℝ)) ≤ ϑ * (m : ℝ) * (D : ℝ) := hj.2
    have hprod_exp : (∏ i : Fin m, g (j i)) =
        Real.exp (∑ i : Fin m, (-t * centeredCoord D (j i))) :=
      (Real.exp_sum Finset.univ _).symm
    rw [hprod_exp]
    refine Real.exp_le_exp.mpr ?_
    have hsum_coord :
        (∑ i : Fin m, centeredCoord D (j i)) =
          ((∑ i : Fin m, ((j i : ℕ) : ℝ)) - (m : ℝ) * ((D : ℝ) / 2)) / (D : ℝ) := by
      unfold centeredCoord
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_neg :
        (∑ i : Fin m, (-t * centeredCoord D (j i))) =
          -t * (∑ i : Fin m, centeredCoord D (j i)) :=
      (Finset.mul_sum Finset.univ _ (-t)).symm
    rw [hsum_neg, hsum_coord]
    have hsub_le :
        (∑ i : Fin m, ((j i : ℕ) : ℝ)) - (m : ℝ) * ((D : ℝ) / 2) ≤ -(m : ℝ) * t * (D : ℝ) := by
      dsimp [t]
      nlinarith
    have hdiv_le :
        ((∑ i : Fin m, ((j i : ℕ) : ℝ)) - (m : ℝ) * ((D : ℝ) / 2)) / (D : ℝ) ≤ -(m : ℝ) * t := by
      rw [div_le_iff₀ hD_pos]
      linarith
    nlinarith [ht_pos, hdiv_le]
  have hmarkov :
      ((subthresholdBox m D ϑ).card : ℝ) * Real.exp ((m : ℝ) * t ^ 2) ≤
        ((D : ℝ) + 1) ^ m * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
    calc
      ((subthresholdBox m D ϑ).card : ℝ) * Real.exp ((m : ℝ) * t ^ 2)
        = ∑ _j ∈ subthresholdBox m D ϑ, Real.exp ((m : ℝ) * t ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ subthresholdBox m D ϑ, ∏ i : Fin m, g (j i) :=
          Finset.sum_le_sum hlower_each
      _ ≤ ∑ j : Fin m → Fin (D + 1), ∏ i : Fin m, g (j i) :=
          Finset.sum_le_univ_sum_of_nonneg fun j =>
            Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
      _ ≤ ((D : ℝ) + 1) ^ m * Real.exp ((m : ℝ) * t ^ 2 / 2) := hupper
  have hexp_pos : 0 < Real.exp ((m : ℝ) * t ^ 2) := Real.exp_pos _
  rw [← le_div_iff₀ hexp_pos] at hmarkov
  refine hmarkov.trans (le_of_eq ?_)
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  dsimp [t]
  ring

/-- **Logarithmic-in-Degree Variable Threshold for Breaking the Galois Factor `e`**:
For every degree `e ≥ 1`, box bound `D ≥ 1`, and `0 ≤ ϑ < 1 / 2`, as soon as
`(2 * Real.log (e : ℝ)) / (1 / 2 - ϑ) ^ 2 < (m : ℝ)`, the Galois-multiplied sub-threshold constraint
count satisfies `(e : ℝ) * ((subthresholdBox m D ϑ).card : ℝ) < ((D : ℝ) + 1) ^ m`. -/
theorem multivariate_siegel_beats_galois_degree
    {e m D : ℕ} (he : 1 ≤ e) (hD : 1 ≤ D) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ_half : ϑ < 1 / 2)
    (hm_gt : (2 * Real.log (e : ℝ)) / (1 / 2 - ϑ) ^ 2 < (m : ℝ)) :
    (e : ℝ) * ((subthresholdBox m D ϑ).card : ℝ) < ((D : ℝ) + 1) ^ m := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp he)
  have hD1_pos : (0 : ℝ) < ((D : ℝ) + 1) ^ m := pow_pos (by positivity) m
  have hδ_pos : 0 < (1 / 2 - ϑ) ^ 2 := sq_pos_of_pos (by linarith)
  have hlog_lt : Real.log (e : ℝ) < (m : ℝ) * (1 / 2 - ϑ) ^ 2 / 2 := by
    have := (div_lt_iff₀ hδ_pos).mp hm_gt
    linarith
  have he_exp_lt : (e : ℝ) * Real.exp (-(m : ℝ) * (1 / 2 - ϑ) ^ 2 / 2) < 1 := by
    rw [← Real.exp_log he_pos, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  calc
    (e : ℝ) * ((subthresholdBox m D ϑ).card : ℝ)
      ≤ (e : ℝ) * (((D : ℝ) + 1) ^ m * Real.exp (-(m : ℝ) * (1 / 2 - ϑ) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (card_subthresholdBox_le hD hϑ0 hϑ_half) he_pos.le
    _ = ((D : ℝ) + 1) ^ m * ((e : ℝ) * Real.exp (-(m : ℝ) * (1 / 2 - ϑ) ^ 2 / 2)) := by ring
    _ < ((D : ℝ) + 1) ^ m * 1 := mul_lt_mul_of_pos_left he_exp_lt hD1_pos
    _ = ((D : ℝ) + 1) ^ m := mul_one _

end TruthMines.SubspaceMultiCenterPadeBarriers
