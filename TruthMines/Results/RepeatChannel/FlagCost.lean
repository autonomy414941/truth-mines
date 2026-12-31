module

public import TruthMines.Results.RepeatChannel.Pairs

/-!
# The cost of guessing the first flag from the collapsed trace
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q : ℕ} {d : ℝ}

def first (d : ℝ) (b : Option (Fin q)) (x : Word q) := avg d x (near 0 b)

def close (d : ℝ) (b : Option (Fin q)) (x : Word q) := avg d x (near (1/2) b)

def factor (d : ℝ) := 1 + log 4 + |log (1-d)| + 2 * |d * log d / (1-d)|

lemma factor_pos (d : ℝ) : 0 < factor d := by
  have ht := log_pos (show (1:ℝ) < 4 by norm_num)
  unfold factor
  positivity

@[simp] lemma avg_none (x : Word q) (r : ℝ) : avg d x (near r none) = 0 := by
  simp only [funext (near_none (q := q) r), avg_const]

lemma first_some (a : Fin q) (x : Word q) : first d (some a) x = prob d a 0 x := by
  simp only [first, prob, funext (near_zero a)]

lemma first_bounds (hd : 0 < d) (hd' : d < 1) (b : Option (Fin q)) (x : Word q) :
    0 ≤ first d b x ∧ first d b x ≤ 1 := by
  cases b with
  | none => simp [first]
  | some a =>
    rw [first_some]
    exact ⟨prob_nonneg hd hd' _ _ _, prob_le_one hd hd' _ _ _⟩

lemma close_nn (hd : 0 < d) (hd' : d < 1) (b : Option (Fin q)) (x : Word q) :
    0 ≤ close d b x :=
  (thin hd hd' x).nonneg (fun _ => near_nonneg (by norm_num) _ _)

lemma first_cost (hd : 0 < d) (hd' : d < 1) (b : Option (Fin q)) (x : Word q)
    {u : ℝ} (hu : 0 < u) (hp : first d b x ≤ 4*u) :
    first d b x * (1 - log u) ≤ factor d * close d b x := by
  cases b with
  | none => simp [first, close]
  | some a =>
    rw [first_some] at hp ⊢
    let p := prob d a 0 x
    let t := prob d a 1 x
    have hp0 : 0 ≤ p := prob_nonneg hd hd' _ _ _
    have ht0 : 0 ≤ t := prob_nonneg hd hd' _ _ _
    have hl : phi p ≤ p*(log 4 + log u) := by
      rcases hp0.eq_or_lt with h|h
      · simp [← h]
      rw [← log_mul (by norm_num) hu.ne']
      exact mul_le_mul_of_nonneg_left (log_le_log h hp) hp0
    have hlog : p * log (1-d) + (d * log d / (1-d)) * t ≤ phi p :=
      prob_log hd hd' _ _
    have he : p + 1/2 * t ≤ close d (some a) x := prob_near hd hd' _ _
    change p * (1 - log u) ≤ _
    apply le_trans _ (mul_le_mul_of_nonneg_left he (factor_pos d).le)
    unfold factor
    have hh := log_pos (show (1:ℝ) < 4 by norm_num)
    nlinarith only [hl,hlog,
      mul_le_mul_of_nonneg_right (neg_le_abs (log (1-d))) hp0,
      mul_le_mul_of_nonneg_right (neg_le_abs (d*log d / (1-d))) ht0,
      mul_nonneg (abs_nonneg (d*log d / (1-d))) hp0,
      mul_nonneg (by positivity : 0 ≤ 1 + log 4 + |log (1-d)|) ht0]

/-- Allocate a fraction u of every matching cell to a deleted first letter. -/
theorem split_cost (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (a : Fin q)
    (b : Option (Fin q)) (x : Word q) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      -(d * (first d (some a) x + first d b x) * log u + (1-d)*log (1-u)) ≤
        factor d * (close d (some a) x + close d b x) + (q:ℝ)⁻¹ := by
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have he : 0 < (q:ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have he' := inv_le_one_of_one_le₀ hqr
  obtain ⟨ha, ha'⟩ := first_bounds hd hd' (some a) x
  obtain ⟨hb, hb'⟩ := first_bounds hd hd' b x
  let v := first d (some a) x + first d b x
  let u := (v + (q:ℝ)⁻¹)/4
  have hv : 0 ≤ v := add_nonneg ha hb
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 3/4 := by unfold u v; linarith
  refine ⟨u, hu, by linarith, ?_⟩
  have hl := log_nonpos hu.le (by linarith)
  have hg : 0 < 1-u := by linarith
  have hg' := log_nonpos hg.le (by linarith)
  have hb₁ := log_le_sub_one_of_pos (inv_pos.mpr hg)
  rw [log_inv] at hb₁
  have hb₂ : (1-u)⁻¹ ≤ 4*u+1 := by
    rw [inv_le_iff_one_le_mul₀ hg]
    nlinarith
  have hc := first_cost hd hd' (some a) x hu (by unfold u v; linarith)
  have hf := first_cost hd hd' b x hu (by unfold u v; linarith)
  have hx := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hd'.le) hv) hl
  have hy := mul_nonpos_of_nonneg_of_nonpos hd.le hg'
  have hu₁ : 4*u = v + (q:ℝ)⁻¹ := by unfold u; ring
  unfold v at hx hu₁
  linarith only [hb₁,hb₂,hc,hf,hx,hy,hu₁]

end

end TruthMines.Results.RepeatChannel
