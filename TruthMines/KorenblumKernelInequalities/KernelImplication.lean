module

public import TruthMines.KorenblumKernelInequalities.SharpCircle

/-!
# Redundancy of the sharp circle inequalities

The input is a signed sequence, with no realization hypothesis on its
coefficients. Even the geometric samples specified below suffice at a
fixed radius. Throughout, t is the *square* of the circle radius.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.KorenblumKernelInequalities

def hardy (c s : ℝ) (k : ℕ) := (1 + s) * (c^2)^k / ((c^2)^k + s)

def KernelTests (c : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → 0 ≤ ∑' k, d k * hardy c s k

def CircleTests (c : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, c^2 ≤ t → t < 1 →
    (∑' k, max (-d k) 0 * t^k) ≤ beta c t * ∑' k, max (d k) 0 * t^k

def sample (c t : ℝ) (j : ℤ) := c / t * (c^2)^j

def profile (c t : ℝ) (j : ℤ) := t^j / (1 + sample c t j)

variable {c t : ℝ} {d : ℕ → ℝ}

lemma sample_pos (hc : 0 < c) (ht : 0 < t) (j : ℤ) : 0 < sample c t j :=
  mul_pos (div_pos hc ht) (zpow_pos (sq_pos_of_pos hc) _)

lemma profile_adjacent (hc : 0 < c) (ht : 0 < t) :
    adjacent c t (c^2 / t) (profile c t) := by
  intro j
  unfold profile sample
  rw [zpow_add₀ ht.ne', zpow_one, zpow_add₀ (sq_pos_of_pos hc).ne', zpow_one]
  have hq : 0 < (c^2)^j := zpow_pos (sq_pos_of_pos hc) _
  field_simp

lemma summable_profile (hc : 0 < c) (ht : c^2 < t) (ht1 : t < 1) :
    Summable (profile c t) := by
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  apply Summable.of_nat_of_neg
  · apply (summable_geometric_of_lt_one ht0.le ht1).of_norm_bounded
    intro n
    have hs := sample_pos hc ht0 n
    unfold profile
    rw [zpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  · apply ((summable_geometric_of_lt_one (by positivity : 0 ≤ c^2/t)
      ((div_lt_one ht0).mpr ht)).mul_left (t/c)).of_norm_bounded
    intro n
    have hs := sample_pos hc ht0 (-n)
    unfold profile
    rw [zpow_neg, zpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (div_le_div_of_nonneg_left (by positivity) hs (show sample c t (-n) ≤ 1 + _ by linarith)).trans
    unfold sample
    rw [zpow_neg, zpow_natCast, div_pow]
    exact le_of_eq (by field_simp)

lemma mix_profile (hc : 0 < c) (ht : 0 < t) (d : ℕ → ℝ) (j : ℤ) :
    mix (profile c t) (fun k => d k * t^k) j =
      profile c t j * ∑' k, d k * hardy c (sample c t j) k := by
  unfold mix
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  unfold profile hardy sample
  rw [zpow_sub₀ ht.ne', zpow_sub₀ (sq_pos_of_pos hc).ne', zpow_natCast, zpow_natCast]
  have hq : 0 < (c^2)^j := zpow_pos (sq_pos_of_pos hc) _
  field_simp

/-- A single geometric progression of kernel tests controls weighted total variation. -/
theorem sampled_variation (hc : 0 < c) (hc1 : c < 1) (ht : c^2 < t) (ht1 : t < 1)
    (hs : Summable (fun k => d k * t^k))
    (h : ∀ j : ℤ, 0 ≤ ∑' k, d k * hardy c (sample c t j) k) :
    sigma c t * (∑' k, |d k| * t^k) ≤ ∑' k, d k * t^k := by
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  have hp (j : ℤ) : 0 < profile c t j :=
    div_pos (zpow_pos ht0 _) (add_pos zero_lt_one (sample_pos hc ht0 j))
  have hn (j : ℤ) : 0 ≤ mix (profile c t) (fun k => d k * t^k) j := by
    rw [mix_profile hc ht0]
    exact mul_nonneg (hp j).le (h j)
  have he := gaussian_upper hc hc1 hs ht0.le ht1 (by positivity) ((div_lt_one ht0).mpr ht)
    (summable_profile hc ht ht1) (profile_adjacent hc ht0) (hp 0) hn
  have hl := gaussian_lower hc hc1 hs
  have hpos := mul_pos (phi_limit hc hc1 ht0.le ht1).2
    (phi_limit hc hc1 (by positivity) ((div_lt_one ht0).mpr ht)).2
  have hv : variation (fun k => d k * t^k) = ∑' k, |d k| * t^k := by
    unfold variation
    simp_rw [abs_mul, abs_pow, abs_of_pos ht0]
  rw [hv] at hl
  apply le_of_mul_le_mul_left _ (mass_gaussian_pos hc hc1)
  refine le_trans ?_ he
  unfold sigma
  convert mul_le_mul_of_nonneg_left hl hpos.le using 1
  ring

/-- The kernel inequalities imply the sharp circle estimate for arbitrary signed data. -/
theorem kernel_implies_sharp_circle (hc : 0 < c) (hc1 : c < 1)
    (ht : c^2 < t) (ht1 : t < 1) (hs : Summable (fun k => d k * t^k))
    (h : KernelTests c d) :
    (∑' k, max (-d k) 0 * t^k) ≤ beta c t * ∑' k, max (d k) 0 * t^k := by
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  have hv := sampled_variation hc hc1 ht ht1 hs (fun j => h _ (sample_pos hc ht0 j))
  have hp := sigma_pos hc hc1 ht ht1
  have ha : Summable (fun k => |d k| * t^k) := by
    simpa only [abs_mul, abs_pow, abs_of_pos ht0] using hs.abs
  have posPart : (∑' k, max (d k) 0 * t^k) =
      ((∑' k, |d k| * t^k) + ∑' k, d k * t^k) / 2 := by
    rw [← ha.tsum_add hs, ← tsum_div_const]
    apply tsum_congr
    intro k
    rcases le_total (d k) 0 with h' | h'
    · rw [max_eq_right h', abs_of_nonpos h']; ring
    · rw [max_eq_left h', abs_of_nonneg h']; ring
  have negPart : (∑' k, max (-d k) 0 * t^k) =
      ((∑' k, |d k| * t^k) - ∑' k, d k * t^k) / 2 := by
    rw [← ha.tsum_sub hs, ← tsum_div_const]
    apply tsum_congr
    intro k
    rcases le_total (d k) 0 with h' | h'
    · rw [max_eq_left (by linarith : 0 ≤ -d k), abs_of_nonpos h']; ring
    · rw [max_eq_right (by linarith : -d k ≤ 0), abs_of_nonneg h']; ring
  rw [posPart, negPart, beta]
  field_simp
  linarith

lemma abs_weight (ht : 0 < t) (hs : Summable (fun k => d k * t^k)) :
    Summable (fun k => |d k| * t^k) := by
  simpa only [abs_mul, abs_pow, abs_of_pos ht] using hs.abs

lemma inner_summable (ht : c^2 < t) (hs : Summable (fun k => d k * t^k)) :
    Summable (fun k => d k * (c^2)^k) := by
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  apply (abs_weight ht0 hs).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg c)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ht.le _) (abs_nonneg _)

lemma split_comparison {w : ℕ → ℝ} (h : Summable (fun k => d k * w k))
    (hw : 0 ≤ ∑' k, d k * w k) :
    (∑' k, max (-d k) 0 * w k) ≤ ∑' k, max (d k) 0 * w k := by
  have hp : Summable (fun k => max (d k) 0 * w k) := by
    apply h.abs.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs]
    rcases le_total (d k) 0 with he | he
    · rw [max_eq_right he, zero_mul, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left he]
  have he (k : ℕ) : max (-d k) 0 * w k = max (d k) 0 * w k - d k * w k := by
    rcases le_total (d k) 0 with he | he
    · rw [max_eq_right he, max_eq_left (neg_nonneg.mpr he)]; ring
    · rw [max_eq_left he, max_eq_right (neg_nonpos.mpr he)]; ring
  simp_rw [he]
  rw [hp.tsum_sub h]
  exact sub_le_self _ hw

lemma beta_inner (hc : 0 < c) : beta c (c^2) = 1 := by
  have h : phi c 1 = 0 := by
    apply tprod_of_exists_eq_zero
    exact ⟨0, by simp [chi]⟩
  simp [beta, sigma, div_self (sq_pos_of_pos hc).ne', h]

lemma kernel_inner (hc : 0 < c) (hsum : Summable (fun k => d k * (c^2)^k))
    (hd : KernelTests c d) : 0 ≤ ∑' k, d k * (c^2)^k := by
  let F := fun (a : ℝ) (k : ℕ) => d k * (c^2)^k / (1 + a*(c^2)^k)
  have hlim (k : ℕ) : Tendsto (fun a => F a k) (𝓝[>] 0) (𝓝 (d k * (c^2)^k)) := by
    have h : ContinuousAt (fun a => F a k) 0 := by unfold F; fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt, F] using h.continuousWithinAt (s := Set.Ioi 0)
  have hbound : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k, ‖F a k‖ ≤ |d k * (c^2)^k| := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : 0 < a := ha
    intro k
    unfold F
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + a*(c^2)^k)]
    exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (by positivity))
  apply ge_of_tendsto (tendsto_tsum_of_dominated_convergence hsum.abs hlim hbound)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha0 : 0 < a := ha
  have h := hd _ (inv_pos.mpr ha0)
  have he (k : ℕ) : d k * hardy c a⁻¹ k = (1+a) * F a k := by
    unfold hardy F
    field_simp
    ring
  simp_rw [he] at h
  rw [tsum_mul_left] at h
  exact nonneg_of_mul_nonneg_right h (by positivity : 0 < 1+a)

/-- Adding all sharp circle constraints, including the inner endpoint,
leaves exactly the same feasible set of signed sequences. -/
theorem kernel_iff_kernel_and_circle (hc : 0 < c) (hc1 : c < 1)
    (hs : ∀ t : ℝ, c^2 < t → t < 1 → Summable (fun k => d k * t^k)) :
    KernelTests c d ↔ KernelTests c d ∧ CircleTests c d := by
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  intro t ht ht1
  rcases ht.eq_or_lt with he | he
  · subst t
    have hq : c^2 < c := by nlinarith
    have hi := inner_summable hq (hs c hq hc1)
    rw [beta_inner hc, one_mul]
    exact split_comparison hi (kernel_inner hc hi h)
  · exact kernel_implies_sharp_circle hc hc1 he ht1 (hs t he ht1) h

end TruthMines.KorenblumKernelInequalities
