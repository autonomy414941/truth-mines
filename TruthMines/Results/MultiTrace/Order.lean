module

public import TruthMines.Results.MultiTrace.Mixture
public import TruthMines.Results.MultiTrace.Disjoint
public import TruthMines.Results.MultiTrace.Alignment

/-!
# Passing the one-step order bounds to the entropy rate
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

open Filter Topology

variable {t : ℕ}

lemma log_succ_small :
    Tendsto (fun n : ℕ => log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have he := (hh.comp ht).mul ((tendsto_const_nhds (x := (1:ℝ))).add hc)
  rw [zero_mul] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def]
  field_simp

namespace Parameter

variable (p : Parameter)

lemma alignment_cap {r c : ℝ}
    (h : ∀ n : ℕ, entropy (p.skeleton t n) ≤ n*r + log ((n:ℝ)+1) + c) :
    p.alignmentRate t ≤ r := by
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop c
  have hh := ((tendsto_const_nhds (x := r)).add log_succ_small).add hc
  rw [add_zero,add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (p.alignment_bounds t hn).2.trans
  calc
    _ ≤ _ := div_le_div_of_nonneg_right (h n) (by positivity : 0 ≤ (n:ℝ))
    _ = _ := by
      rw [add_div,add_div,mul_comm (n:ℝ),mul_div_cancel_right₀ _ (by positivity)]

lemma alignment_floor {r : ℝ} (h : ∀ n : ℕ, n * r ≤ entropy (p.skeleton t n)) :
    r ≤ p.alignmentRate t := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,← Nat.cast_succ]
  exact h _

lemma rate_bounds (ht : 0 < t) :
    let A := p.active ht
    (1-p.d^t) * (entropy A - log 2 * (pairChance A + second A / (1-p.d))) ≤
      p.alignmentRate t ∧
    p.alignmentRate t ≤ (1-p.d^t) * (entropy A - log 2 * pairChance A) := by
  intro A
  constructor
  · apply p.alignment_floor
    intro n
    apply le_trans _ (p.active_sandwich ht n).1
    rw [← mul_assoc,← expected_live p,← emul_right]
    exact Experiment.mono _ fun w => shapes_lower A (p.active_blank ht) p.lt
      (p.misses_bound ht) (live w)
  apply p.alignment_cap (c := log 2 * pairChance A)
  intro n
  apply (p.active_sandwich ht n).2.trans
  have hh := (p.masks t n).mono fun w => shapes_upper A (p.active_blank ht) (live w)
  rw [Experiment.add,Experiment.const,emul_right,expected_live] at hh
  dsimp only [A] at hh ⊢
  linarith only [hh]

def adjacent (t : ℕ) := (p.base^t - 2*p.d^t + (p.d^t)^2) / (1-p.d^t)

theorem loss_bounds (ht : 0 < t) :
    -noise (p.d^t) + log 2 * p.adjacent t ≤ p.loss t ∧
    p.loss t ≤ -noise (p.d^t) + log 2 * (p.adjacent t + p.remainder^t / (1-p.d)) := by
  have he : p.adjacent t = (1-p.d^t) * pairChance (p.active ht) := by
    rw [adjacent,← p.active_pair ht,div_eq_iff (p.survives ht).ne']
    ring
  obtain ⟨hl,hu⟩ := p.rate_bounds ht
  have hh := p.active_entropy ht
  have hm := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (p.active_second ht) (sub_nonneg.mpr p.lt.le))
    (show 0 ≤ log 2 from log_nonneg (by norm_num))
  rw [loss,he]
  simp only [div_eq_mul_inv] at hl hm ⊢
  constructor <;> linarith only [hl,hu,hh,hm]

end Parameter

end

end TruthMines.Results.MultiTrace
