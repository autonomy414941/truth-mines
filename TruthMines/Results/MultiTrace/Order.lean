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

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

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
    (h : ∀ n : ℕ, entropy ((Parameter.skeleton p) t n) ≤ n*r + log ((n:ℝ)+1) + c) :
    (Parameter.alignmentRate p) t ≤ r := by
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop c
  have hh := ((tendsto_const_nhds (x := r)).add log_succ_small).add hc
  rw [add_zero,add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply ((Parameter.alignment_bounds p) t hn).2.trans
  calc
    _ ≤ _ := div_le_div_of_nonneg_right (h n) (by positivity : 0 ≤ (n:ℝ))
    _ = _ := by
      rw [add_div,add_div,mul_comm (n:ℝ),mul_div_cancel_right₀ _ (by positivity)]

lemma alignment_floor {r : ℝ} (h : ∀ n : ℕ, n * r ≤ entropy ((Parameter.skeleton p) t n)) :
    r ≤ (Parameter.alignmentRate p) t := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,← Nat.cast_succ]
  exact h _

lemma rate_bounds (ht : 0 < t) :
    let A := (Parameter.active p) ht
    (1-p.d^t) * (entropy A - log 2 * (pairChance A + second A / (1-p.d))) ≤
      (Parameter.alignmentRate p) t ∧
    (Parameter.alignmentRate p) t ≤ (1-p.d^t) * (entropy A - log 2 * pairChance A) := by
  intro A
  constructor
  · apply (Parameter.alignment_floor p)
    intro n
    apply le_trans _ ((Parameter.active_sandwich p) ht n).1
    rw [← mul_assoc,← expected_live p,← emul_right]
    exact Experiment.mono _ fun w => shapes_lower A ((Parameter.active_blank p) ht) p.lt
      ((Parameter.misses_bound p) ht) (live w)
  apply Parameter.alignment_cap (c := log 2 * pairChance A) p
  intro n
  apply ((Parameter.active_sandwich p) ht n).2.trans
  have hh := ((Parameter.masks p) t n).mono fun w => shapes_upper A ((Parameter.active_blank p) ht) (live w)
  rw [Experiment.add,Experiment.const,emul_right,expected_live] at hh
  dsimp only [A] at hh ⊢
  linarith only [hh]

def adjacent (t : ℕ) := ((Parameter.base p)^t - 2*p.d^t + (p.d^t)^2) / (1-p.d^t)

theorem loss_bounds (ht : 0 < t) :
    -noise (p.d^t) + log 2 * (Parameter.adjacent p) t ≤ (Parameter.loss p) t ∧
    (Parameter.loss p) t ≤ -noise (p.d^t) + log 2 * ((Parameter.adjacent p) t + (Parameter.remainder p)^t / (1-p.d)) := by
  have he : (Parameter.adjacent p) t = (1-p.d^t) * pairChance ((Parameter.active p) ht) := by
    rw [adjacent,← (Parameter.active_pair p) ht,div_eq_iff ((Parameter.survives p) ht).ne']
    ring
  obtain ⟨hl,hu⟩ := (Parameter.rate_bounds p) ht
  have hh := (Parameter.active_entropy p) ht
  have hm := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ((Parameter.active_second p) ht) (sub_nonneg.mpr p.lt.le))
    (show 0 ≤ log 2 from log_nonneg (by norm_num))
  rw [loss,he]
  simp only [div_eq_mul_inv] at hl hm ⊢
  constructor <;> linarith only [hl,hu,hh,hm]

end Parameter

end

end TruthMines.Results.MultiTrace
