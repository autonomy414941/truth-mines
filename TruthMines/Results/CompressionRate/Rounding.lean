module

public import TruthMines.Results.CompressionRate.Basic

/-!
# Rounding to one decoder

Minimize a sum that gives each input weight one until it is covered,
then halves that weight for each covering message. At a minimum no
single table entry can improve this objective. This yields a cover
once the weighted bound exceeds a logarithmic threshold.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

noncomputable section

variable {S T G : Type*} [Fintype S] [Fintype T] [Fintype G] [Nonempty G]
    [DecidableEq T] (R : S → T → G → Prop) [∀ s t g, Decidable (R s t g)]

private def countHits (D : T → G) (s : S) : ℝ :=
  ∑ t, if R s t (D t) then (1 : ℝ) else 0

private def penalty (D : T → G) (s : S) : ℝ :=
  exp (-log 2 * countHits R D s)

omit [Fintype S] [Fintype G] [Nonempty G] in
private theorem penalty_update (D : T → G) (s : S) (t : T) (g : G) :
    penalty R (Function.update D t g) s ≤ penalty R D s +
      (if R s t (D t) then penalty R D s else 0) -
      (if R s t g then penalty R D s else 0) / 2 := by
  let f := fun (D : T → G) (u : T) => if R s u (D u) then (1 : ℝ) else 0
  have he : countHits R (Function.update D t g) s =
      countHits R D s - (if R s t (D t) then (1 : ℝ) else 0) +
        (if R s t g then (1 : ℝ) else 0) := by
    unfold countHits
    rw [← sum_erase_add _ (f (Function.update D t g)) (mem_univ t),
      ← sum_erase_add _ (f D) (mem_univ t)]
    have hh : ∑ u ∈ univ.erase t, f (Function.update D t g) u =
        ∑ u ∈ univ.erase t, f D u := by
      apply sum_congr rfl
      intro u hu
      simp only [f, Function.update_of_ne (mem_erase.1 hu).1]
    rw [hh]
    simp [f]
  unfold penalty
  rw [he, mul_add, mul_sub, exp_add, exp_sub]
  have hp := exp_pos (-log 2 * countHits R D s)
  rw [neg_mul, exp_neg] at hp
  by_cases h : R s t (D t) <;> by_cases k : R s t g <;>
    simp [h, k, exp_neg, exp_log] <;> norm_num <;> linarith

omit [Fintype G] [Nonempty G] in
private theorem response_bound (D : T → G)
    (best : ∀ D' : T → G, ∑ s, penalty R D s ≤ ∑ s, penalty R D' s) (A : T → G) :
    (∑ t, ∑ s, if R s t (A t) then penalty R D s else 0) ≤
      2 * ∑ s, countHits R D s * penalty R D s := by
  have step (t : T) :
      (∑ s, if R s t (A t) then penalty R D s else 0) ≤
        2 * ∑ s, if R s t (D t) then penalty R D s else 0 := by
    have h := (best _).trans (sum_le_sum fun s _ => penalty_update R D s t (A t))
    simp only [sum_sub_distrib, sum_add_distrib, div_eq_mul_inv, ← sum_mul] at h
    rw [← div_eq_mul_inv] at h
    linarith
  apply (sum_le_sum (s := univ) (fun t _ => step t)).trans
  rw [← mul_sum, sum_comm]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro s _
  rw [countHits, sum_mul]
  simp only [ite_mul, one_mul, zero_mul]

omit [Fintype G] [Nonempty G] [DecidableEq T] in
private theorem capped_sum (D : T → G) (b : ℝ) (hb' : 0 ≤ b)
    (hb : (Fintype.card S : ℝ) * Fintype.card T ≤ exp (log 2 * b)) :
    (∑ s, countHits R D s * penalty R D s) ≤ b * (∑ s, penalty R D s) + 1 := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have tail : (∑ _ : S, (Fintype.card T : ℝ) * exp (-(log 2 * b))) ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc, exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (exp_pos _)).2 hb
  rw [mul_sum]
  refine le_trans ?_ (add_le_add (le_refl _) tail)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  by_cases h : countHits R D s ≤ b
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right h (exp_pos _).le) (by positivity)
  have hcard : countHits R D s ≤ Fintype.card T := by
    simp only [countHits, sum_boole]
    exact_mod_cast card_le_univ _
  have hw : penalty R D s ≤ exp (-(log 2 * b)) := by
    unfold penalty
    rw [neg_mul]
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_not_ge h) hl))
  exact le_add_of_nonneg_of_le (mul_nonneg hb' (exp_pos _).le)
    (mul_le_mul hcard hw (exp_pos _).le (by positivity))

/-- Each weighted test may use its own table. A sufficiently large
lower bound forces a single table covering every input. -/
theorem round_table (b : ℝ) (hb' : 0 ≤ b)
    (hb : (Fintype.card S : ℝ) * Fintype.card T ≤ exp (log 2 * b))
    (h : ∀ w : S → ℝ, (∀ s, 0 ≤ w s) → ∃ A : T → G,
      (2 * b + 3) * (∑ s, w s) ≤ ∑ t, ∑ s, if R s t (A t) then w s else 0) :
    ∃ D : T → G, ∀ s, ∃ t, R s t (D t) := by
  classical
  obtain ⟨D, _, hd⟩ := univ.exists_min_image (fun D => ∑ s, penalty R D s) univ_nonempty
  refine ⟨D, fun s => ?_⟩
  by_contra! hmiss
  have hw (a) : 0 ≤ penalty R D a := (exp_pos _).le
  have h1 : 1 ≤ ∑ a, penalty R D a := by
    apply le_trans _ (single_le_sum (fun a _ => hw a) (mem_univ s))
    simp [penalty, countHits, hmiss]
  obtain ⟨A, ha⟩ := h (penalty R D) hw
  have hh := ha.trans (response_bound R D (fun D' => hd D' (mem_univ _)) A)
  linarith [capped_sum R D b hb' hb]

end

end TruthMines.Results.CompressionRate
