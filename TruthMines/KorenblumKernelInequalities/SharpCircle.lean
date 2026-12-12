module

public import TruthMines.KorenblumKernelInequalities.GaussianLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Sharp circle contraction from geometric samples of the Hardy kernels

Use both approximations of the discrete Gaussian. The sampled kernel
gives the upper estimate by the triangle inequality. The point mass gives
the lower estimate by the reverse triangle inequality. The four products
of the losses are exactly the factors in Wikström's circle formula.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.KorenblumKernelInequalities

def chi (a : ℝ) := (1 - a) / (1 + a)

def partialPhi (c a : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, chi (a * (c^2)^i)

def phi (c a : ℝ) : ℝ := ∏' i : ℕ, chi (a * (c^2)^i)

/-- Equation (20) in arXiv:2611.39110, with the first factor of Φ(t) included. -/
def sigma (c t : ℝ) : ℝ := phi c c ^ 2 * phi c t * phi c (c^2 / t)

def beta (c t : ℝ) : ℝ := (1 - sigma c t) / (1 + sigma c t)

variable {c t a b p : ℝ} {u : ℤ → ℝ} {x : ℕ → ℝ}

lemma chi_pos (ha : 0 ≤ a) (ha1 : a < 1) : 0 < chi a :=
  div_pos (by linarith) (by linarith)

lemma partialPhi_pos (hc : 0 < c) (hc1 : c < 1) (ha : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    0 < partialPhi c a n :=
  Finset.prod_pos fun i _ => chi_pos (by positivity) (scaled_lt_one hc hc1 ha1 i)

lemma phi_limit (hc : 0 < c) (hc1 : c < 1) (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (partialPhi c a) atTop (𝓝 (phi c a)) ∧ 0 < phi c a := by
  have hs : Summable (fun n : ℕ => chi (a * (c^2)^n) - 1) := by
    apply ((summable_geometric_of_lt_one (sq_nonneg c) (by nlinarith)).mul_left (2*a)).of_norm_bounded
    intro n
    have h : 0 ≤ a * (c^2)^n := by positivity
    have he : chi (a * (c^2)^n) - 1 = -(2*a * (c^2)^n / (1+a * (c^2)^n)) := by
      unfold chi
      field_simp
      ring
    rw [Real.norm_eq_abs, he, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  have hl : Summable (fun n : ℕ => Real.log (chi (a * (c^2)^n))) := by
    simpa using Real.summable_log_one_add_of_summable hs
  have hprod := Real.hasProd_of_hasSum_log
    (fun i : ℕ => chi_pos (by positivity) (scaled_lt_one hc hc1 ha1 i)) hl.hasSum
  unfold phi
  rw [hprod.tprod_eq]
  exact ⟨hprod.tendsto_prod_nat, Real.exp_pos _⟩

lemma sigma_pos (hc : 0 < c) (hc1 : c < 1) (ht : c^2 < t) (ht1 : t < 1) :
    0 < sigma c t := by
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  exact mul_pos (mul_pos (sq_pos_of_pos (phi_limit hc hc1 hc.le hc1).2)
    (phi_limit hc hc1 ht0.le ht1).2)
    (phi_limit hc hc1 (by positivity) ((div_lt_one ht0).mpr ht)).2

private lemma upper_step (hu : Summable u) (hx : Summable x)
    (hp : 0 ≤ p) (h : p * variation (mix u x) ≤ mass u * mass x) (r : ℤ)
    (ha : 0 ≤ a) (ha1 : a < 1) :
    p * chi a * variation (mix (diff r a u) x) ≤ mass (diff r a u) * mass x := by
  rw [mass_diff hu, mix_diff hu hx]
  have hv := (variation_diff (summable_mix hu hx) r a).2
  rw [abs_of_nonneg ha] at hv
  have he : chi a * (1+a) = 1-a := div_mul_cancel₀ _ (by linarith)
  calc
    _ ≤ p * chi a * ((1+a) * variation (mix u x)) :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg hp (chi_pos ha ha1).le)
    _ = (1-a) * (p * variation (mix u x)) := by rw [← mul_assoc, mul_assoc p, he]; ring
    _ ≤ _ := by rw [mul_assoc (1-a) (mass u)]; exact mul_le_mul_of_nonneg_left h (by linarith)

private lemma lower_step (hu : Summable u) (hx : Summable x)
    (h : p * mass u * variation x ≤ variation (mix u x)) (r : ℤ)
    (ha : 0 ≤ a) (ha1 : a < 1) :
    p * chi a * mass (diff r (-a) u) * variation x ≤ variation (mix (diff r (-a) u) x) := by
  rw [mass_diff hu, mix_diff hu hx, sub_neg_eq_add]
  have hv := (variation_diff (summable_mix hu hx) r (-a)).1
  rw [abs_neg, abs_of_nonneg ha] at hv
  have he : chi a * (1+a) = 1-a := div_mul_cancel₀ _ (by linarith)
  rw [← mul_assoc, mul_assoc p (chi a), he]
  refine le_trans ?_ hv
  convert mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-a) using 1
  ring

private lemma upper_walk (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hu : Summable u) (hx : Summable x) (h : ∀ j, 0 ≤ mix u x j) (n : ℕ) :
    partialPhi c a n * partialPhi c b n * variation (mix (walk c a b u n) x) ≤
      mass (walk c a b u n) * mass x := by
  induction n with
  | zero =>
    simp only [walk, partialPhi, Finset.range_zero, Finset.prod_empty, one_mul]
    rw [← mass_mix hu hx]
    exact le_of_eq (tsum_congr fun j => abs_of_nonneg (h j))
  | succ n ih =>
    have hs := summable_walk hu c a b n
    have hp := mul_pos (partialPhi_pos hc hc1 ha ha1 n) (partialPhi_pos hc hc1 hb hb1 n)
    have h₁ := upper_step hs hx hp.le ih 1
      (by positivity) (scaled_lt_one hc hc1 hb1 n)
    have h₂ := upper_step (summable_diff hs _ _) hx
      (mul_pos hp (chi_pos (by positivity) (scaled_lt_one hc hc1 hb1 n))).le h₁ (-1)
      (by positivity) (scaled_lt_one hc hc1 ha1 n)
    rw [walk]
    simp only [partialPhi, Finset.prod_range_succ] at h₂ ⊢
    convert h₂ using 1
    ring

private lemma lower_walk (hc : 0 < c) (hc1 : c < 1) (hx : Summable x) (n : ℕ) :
    partialPhi c c n ^ 2 * mass (walk c (-c) (-c) spike n) * variation x ≤
      variation (mix (walk c (-c) (-c) spike n) x) := by
  induction n with
  | zero => simp [walk, partialPhi, mass_spike, variation_mix_spike hx]
  | succ n ih =>
    have hs := summable_walk summable_spike c (-c) (-c) n
    have h₁ := lower_step hs hx ih 1 (by positivity) (scaled_lt_one hc hc1 hc1 n)
    have h₂ := lower_step (summable_diff hs _ _) hx h₁ (-1)
      (by positivity) (scaled_lt_one hc hc1 hc1 n)
    rw [walk, neg_mul]
    simp only [partialPhi, Finset.prod_range_succ] at h₂ ⊢
    convert h₂ using 1
    ring

private lemma center_limits (hc : 0 < c) (hc1 : c < 1) (hx : Summable x)
    (h : adjacent c a b u) (ha : -c ≤ a) (ha1 : a < 1)
    (hb : -c ≤ b) (hb1 : b < 1) (hu : 0 < u 0) :
    Tendsto (fun n => mass (centered c a b u n)) atTop (𝓝 (mass (gaussian c))) ∧
    Tendsto (fun n => variation (mix (centered c a b u n) x)) atTop
      (𝓝 (variation (mix (gaussian c) x))) := by
  obtain ⟨hl,hd⟩ := centered_limit h hc hc1 ha ha1 hb hb1 hu
  exact ⟨tendsto_tsum_of_dominated_convergence (summable_bound hc hc1) hl hd,
    tendsto_variation_mix hx (summable_bound hc hc1) hl hd⟩

lemma gaussian_lower (hc : 0 < c) (hc1 : c < 1) (hx : Summable x) :
    phi c c ^ 2 * mass (gaussian c) * variation x ≤ variation (mix (gaussian c) x) := by
  have h : adjacent c (-c) (-c) spike := by
    intro j
    by_cases h₁ : j + 1 = 0
    · have hj : j = -1 := by omega
      simp [spike, hj]
      field_simp
      ring
    by_cases h₀ : j = 0
    · simp [h₀, spike]
    simp only [spike, ite_eq_right h₁, ite_eq_right h₀, mul_zero]
  have ht : -c < 1 := by linarith
  have h0 : 0 < spike 0 := by simp [spike]
  obtain ⟨hm,hv⟩ := center_limits hc hc1 hx h le_rfl ht le_rfl ht h0
  apply le_of_tendsto_of_tendsto' ((((phi_limit hc hc1 hc.le hc1).1.pow 2).mul hm).mul_const
    (variation x)) hv
  intro n
  have hp := inv_pos.mpr (walk_center_pos h hc hc1 le_rfl ht le_rfl ht h0 n)
  unfold centered
  rw [variation_mix_scale _ _ hp.le, mass_scale]
  convert mul_le_mul_of_nonneg_left (lower_walk hc hc1 hx n) hp.le using 1
  ring

lemma gaussian_upper (hc : 0 < c) (hc1 : c < 1) (hx : Summable x)
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hs : Summable u) (h : adjacent c a b u) (hu : 0 < u 0) (hn : ∀ j, 0 ≤ mix u x j) :
    phi c a * phi c b * variation (mix (gaussian c) x) ≤ mass (gaussian c) * mass x := by
  have ha' : -c ≤ a := by linarith
  have hb' : -c ≤ b := by linarith
  obtain ⟨hm,hv⟩ := center_limits hc hc1 hx h ha' ha1 hb' hb1 hu
  apply le_of_tendsto_of_tendsto'
    (((phi_limit hc hc1 ha ha1).1.mul (phi_limit hc hc1 hb hb1).1).mul hv)
    (hm.mul_const (mass x))
  intro n
  have hp := inv_pos.mpr (walk_center_pos h hc hc1 ha' ha1 hb' hb1 hu n)
  unfold centered
  rw [variation_mix_scale _ _ hp.le, mass_scale]
  convert mul_le_mul_of_nonneg_left (upper_walk hc hc1 ha ha1 hb hb1 hs hx hn n) hp.le using 1 <;>
    ring

end TruthMines.KorenblumKernelInequalities
