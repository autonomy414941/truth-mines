module

public import TruthMines.Results.TotallyRealFiniteFold.PairHeight

/-!
# Comparable sizes at all real places

The coordinate ideal can be bounded independently of a projective point.
Multiplication by a unit balances the sizes, and a single integer factor
makes each of them at least one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Ideal Height Real

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

theorem volume_unit (u : (𝓞 K)ˣ) (a b : 𝓞 K) :
    volume (u.val * a) (u.val * b) = volume a b := by
  simp only [volume, sqSize_mul, ← sq_abs (ev _ u.val), Finset.prod_mul_distrib,
    Finset.prod_pow, prod_ev_unit, one_pow, one_mul]

theorem volume_upper {a b : 𝓞 K} {T : ℝ} (ht : ∀ v, sqSize a b v ≤ T) :
    volume a b ≤ T ^ places K := by
  simpa only [Finset.prod_const, Finset.card_univ, places, volume] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => sqSize_nonneg a b v) (fun v _ => ht v)

theorem volume_constant {a b : 𝓞 K} {T : ℝ} (ht : ∀ v, sqSize a b v = T) :
    volume a b = T ^ places K := by
  simp only [volume, ht, Finset.prod_const, Finset.card_univ, places]

theorem le_volume {a b : 𝓞 K} (h : ∀ v, 1 ≤ sqSize a b v) (v : InfinitePlace K) :
    sqSize a b v ≤ volume a b :=
  by
    classical
    simpa only [Finset.prod_singleton, volume] using Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.subset_univ ({v} : Finset _)) (fun w _ => sqSize_nonneg a b w) (fun w _ _ => h w)

private lemma balance_pair {a b : 𝓞 K} (h : pair a b ≠ 0) {C : ℝ} (hc : 1 ≤ C)
    (hu : ∀ v w, sqSize a b v ≤ C * sqSize a b w) (v : InfinitePlace K) :
    1 ≤ C * sqSize a b v ∧ sqSize a b v ^ places K ≤ C ^ places K * volume a b := by
  have hp := sqSize_nonneg a b v
  have hc' : 0 < C := by linarith
  constructor
  · apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) (places_pos K).ne').mp
    rw [one_pow]
    exact (one_le_exp_iff.mpr (mul_nonneg (by norm_num) (logHeight_nonneg _))).trans
      ((volume_bounds h).1.trans (volume_upper fun w => hu w v))
  · simpa only [Finset.prod_const, Finset.prod_mul_distrib, Finset.card_univ, volume, places] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hp) (fun w _ => hu v w)

/-- Uniform integral representatives with two-sided local bounds. -/
theorem representatives (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ x : Fin 2 → K, x ≠ 0 →
      ∃ a b : 𝓞 K, Fits a b x ∧ ∀ v, 1 ≤ sqSize a b v ∧
        sqSize a b v ^ places K ≤ U * exp (2 * logHeight x) := by
  obtain ⟨C, hc, hbal⟩ := balance K
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hn1 : (1 : ℝ) ≤ n := hc.trans hn.le
  have hns : C ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn0 : (n : 𝓞 K) ≠ 0 := by
    have : 0 < n := by exact_mod_cast zero_lt_one.trans_le hn1
    exact_mod_cast this.ne'
  obtain ⟨D, hd, hcoords⟩ := coordinate_ideal K
  let U := ((n : ℝ) ^ 2) ^ places K * (C ^ places K * (2 ^ places K * D ^ 2))
  refine ⟨U, ?_, fun x hx => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hn1))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ hd)))
  obtain ⟨a, b, hf, hi⟩ := hcoords x hx
  obtain ⟨u, hu⟩ := hbal (a ^ 2 + b ^ 2) (sqSize_pos (hf.ne hx))
  have he (v w : InfinitePlace K) :
      sqSize (u.val * a) (u.val * b) v ≤ C * sqSize (u.val * a) (u.val * b) w := by
    rw [sqSize_mul, sqSize_mul]
    simpa only [sqSize, map_mul, map_pow] using hu v w
  have hf' := hf.mul u.ne_zero
  have hv : volume a b ≤ 2 ^ places K * D ^ 2 * exp (2 * logHeight x) := by
    apply (volume_bounds (hf.ne hx)).2.trans
    rw [hf.height]
    gcongr
  refine ⟨n * (u.val * a), n * (u.val * b), hf'.mul hn0, fun v => ?_⟩
  obtain ⟨hl, hh⟩ := balance_pair (hf'.ne hx) hc he v
  rw [volume_unit] at hh
  rw [sqSize_mul (n : 𝓞 K), map_natCast, mul_pow]
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right hns (sqSize_nonneg ..)), ?_⟩
  unfold U
  rw [mul_assoc, mul_assoc (C ^ places K)]
  have hc' : 0 < C := by linarith
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
    (by positivity)

end TruthMines.Results.TotallyRealFiniteFold
