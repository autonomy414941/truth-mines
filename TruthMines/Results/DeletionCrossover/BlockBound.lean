module

public import TruthMines.Results.DeletionCrossover.Alignments
public import TruthMines.Results.DeletionCrossover.RepeatScore

/-!
# A finite-block converse for every input distribution
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

variable {s : ℝ}

/-- The output distribution is compared to the same subprobability
regardless of the input. -/
lemma information_le_avg (hd : 0 < d) (hd' : d < 1) (P : Law q n) (f : Word q → ℝ)
    (hf : ∑ y ∈ traces q n, exp (f y) ≤ 1) {U : ℝ}
    (hu : ∀ x ∈ words q n, row d x - avg d x f ≤ U) : information d P ≤ U := by
  have point (y : Word q) : marginal d P y * (f y - log (marginal d P y)) ≤
      exp (f y) - marginal d P y := by
    have nonneg : 0 ≤ marginal d P y := sum_nonneg fun x hx =>
      mul_nonneg (P.nonneg x hx) (channel_nonneg hd hd' x y)
    simpa only [log_exp] using log_loss nonneg (exp_pos (f y))
  have h := sum_le_sum (s := traces q n) (fun y _ => point y)
  simp only [mul_sub, sum_sub_distrib, marginal_sum] at h
  have b := sum_le_sum (s := words q n) (fun x hx =>
    mul_le_mul_of_nonneg_left (hu x hx) (P.nonneg x hx))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, P.total, one_mul] at b
  rw [marginal_avg] at b
  change (∑ x ∈ words q n, P.p x * (row d x -
    avg d x (fun y => log (marginal d P y)))) ≤ _
  simp only [mul_sub, sum_sub_distrib]
  rw [marginal_avg]
  linarith only [hf, h, b]

/-- Costs paid for normalizing the reference distribution. -/
def overhead (s d M : ℝ) : ℝ := s*M + s^2*(M^2+d*M) + log ((1+s)/s)

/-- A bound on the benefit of any single multiplicity suffices. -/
lemma row_bound (hd : 0 < d) (hd' : d < 1) {U : ℝ} (x : Word q)
    (bound : ∀ k : ℕ, k ≤ x.length →
      log k * ((1-d)*k) - tariff q s * ((1-d)*k - (1 - d^k)) ≤ U * ((1-d)*k)) :
    row d x - avg d x (reference s) ≤
      x.length * (benchmark q d + (1-d)*U) + overhead s d ((1-d)*x.length) := by
  have h := sum_le_sum (s := univ) (fun a _ => bound (x.count a) (List.count_le_length ..))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, count_sum] at h
  rw [reference_avg, overhead]
  apply (sub_le_sub (row_multiplicities hd hd' x) le_rfl).trans
  unfold benchmark noise phi
  linarith only [h]

theorem finite_converse (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hs : 0 < s)
    (hn : 0 < n) {U : ℝ}
    (bound : ∀ k : ℕ, k ≤ n →
      log k * ((1-d)*k) - tariff q s * ((1-d)*k - (1 - d^k)) ≤ U * ((1-d)*k)) :
    (capacity q d - benchmark q d)/(1-d) ≤
      U + overhead s d ((1-d)*n) / ((1-d)*n) := by
  have hq' : 0 < q := by omega
  have hp := sub_pos.mpr hd'
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have b : capacity q d ≤ block q d n := by
    cases n with
    | zero => omega
    | succ n => exact capacity_le_block hq hd hd' n
  rw [div_le_iff₀ hp, sub_le_iff_le_add]
  apply b.trans
  apply csSup_le
  · exact ⟨_, uniformLaw hq' n, rfl⟩
  rintro _ ⟨P, rfl⟩
  rw [div_le_iff₀ nr]
  apply information_le_avg hd hd' P _ (reference_sum hq' hs n)
  intro x hx
  have he := (mem_words _ _).mp hx
  apply (row_bound (s := s) hd hd' (U := U) x (by rw [he]; exact bound)).trans
  rw [he]
  field_simp
  exact le_of_eq (by ring)

end

end TruthMines.Results.DeletionCrossover
