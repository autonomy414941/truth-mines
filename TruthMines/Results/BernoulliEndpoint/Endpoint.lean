module

public import TruthMines.Results.BernoulliEndpoint.Finite

/-!
# A universal order-zero to min-entropy bound for weighted fair bits
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G ι : Type} [AddCommGroup G] [DecidableEq G]

omit [DecidableEq G] in
lemma fair_floor (b : G) : (Law.coin b).Floor (1/2) := by
  intro t ht
  have hp := (Law.coin b).pos ht
  have he := Law.p_step Law.unit b t
  rw [Law.plus_unit] at he
  simp only [Law.unit] at he
  split_ifs at he <;> linarith

lemma subset_law (s : Finset ι) (w : ι → G) :
    ∃ ps : List (Law G), (∀ q ∈ ps, q.Floor (1/2)) ∧ ∀ t,
      (Law.roll ps).p t =
        ((s.powerset.filter fun A ↦ (∑ i ∈ A, w i) = t).card : ℝ) / s.powerset.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, fun t ↦ ?_⟩
    rw [← sum_boole]
    by_cases h : t = 0 <;> simp [-sum_boole, Law.roll, Law.unit, eq_comm, h]
  | @insert a s ha ih =>
    obtain ⟨ps,hp,he⟩ := ih
    refine ⟨Law.coin (w a) :: ps, ?_, fun t ↦ ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact fair_floor _
      · exact hp q h
    rw [Law.roll, Law.p_step, he, he, ← sum_boole, ← sum_boole, ← sum_boole,
      sum_powerset_insert ha, card_powerset, card_powerset, card_insert_of_notMem ha]
    have hh (A : Finset ι) (hA : A ∈ s.powerset) :
        (if (∑ i ∈ insert a A, w i) = t then (1:ℝ) else 0) =
        if (∑ i ∈ A, w i) = t - w a then 1 else 0 := by
      rw [sum_insert (show a ∉ A from fun h ↦ ha (mem_powerset.mp hA h)),
        add_comm]
      simp only [← eq_sub_iff_add_eq]
    rw [sum_congr rfl hh]
    push_cast
    rw [pow_succ]
    ring

/-- The order-zero entropy of an independent fair sum is at most 512
times the surprise of any attained value, in particular the mode. -/
theorem endpoint_log_proof (s : Finset ι) (w : ι → G) (t : G)
    (hf : 0 < (s.powerset.filter fun A ↦ (∑ i ∈ A, w i) = t).card) :
    log (s.powerset.image fun A ↦ ∑ i ∈ A, w i).card ≤ 512 *
      (log s.powerset.card - log (s.powerset.filter fun A ↦ (∑ i ∈ A, w i) = t).card) := by
  obtain ⟨ps,hp,he⟩ := subset_law s w
  have ht : (0:ℝ) < s.powerset.card := by exact_mod_cast card_pos.mpr (powerset_nonempty s)
  have hc : (Law.roll ps).s = s.powerset.image fun A ↦ ∑ i ∈ A, w i := by
    ext x
    rw [Law.mem, he, div_pos_iff_of_pos_right ht, Nat.cast_pos, card_pos, mem_image]
    simp only [Finset.Nonempty, mem_filter]
  have h := support_minEntropy_proof ps (by norm_num : (0:ℝ) < 1/2) le_rfl hp
  rw [hc, Law.Hinf, show (256:ℝ)/(1/2) = 512 by norm_num] at h
  have hf' : (0:ℝ) < (s.powerset.filter fun A ↦ (∑ i ∈ A, w i) = t).card := by
    exact_mod_cast hf
  have ha := (Law.roll ps).maximum.choose_spec.2 t
  rw [he t] at ha
  have hl := log_le_log (div_pos hf' ht) ha
  rw [log_div hf'.ne' ht.ne'] at hl
  linarith

lemma count_of_log {N F T : ℕ} (k : ℕ) (hn : 0 < N) (ht : 0 < T)
    (hf : 0 < F → log N ≤ k * (log T - log F)) (hk : 0 < k) :
    N * F ^ k ≤ T ^ k := by
  by_cases h : 0 < F
  · have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
    have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
    have hf' : 0 < (F:ℝ) := by exact_mod_cast h
    have he : (N:ℝ) * (F:ℝ)^k ≤ (T:ℝ)^k := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul hn'.ne' (pow_pos hf' k).ne', log_pow, log_pow]
      linarith [hf h]
    exact_mod_cast he
  · simp [Nat.eq_zero_of_not_pos h, hk.ne']

/-- If ρ is the largest mass of the weighted subset sum, then
the number of distinct sums times ρ^512 is at most one.
Here the denominator is cleared and the fiber can be arbitrary. -/
theorem endpoint_proof (s : Finset ι) (w : ι → G) (t : G) :
    (s.powerset.image fun A ↦ ∑ i ∈ A, w i).card *
      (s.powerset.filter fun A ↦ (∑ i ∈ A, w i) = t).card ^ 512 ≤
      (2 ^ s.card) ^ 512 := by
  refine count_of_log 512 (card_pos.mpr ((powerset_nonempty s).image _))
    (by positivity) ?_ (by decide)
  intro h
  have he := endpoint_log_proof s w t h
  rw [card_powerset] at he
  exact_mod_cast he

end TruthMines.Results.BernoulliEndpoint
