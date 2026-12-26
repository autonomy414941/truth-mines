module

public import TruthMines.Results.CompressionRate.Discount
public import TruthMines.Results.CompressionRate.Markers

/-!
# A uniform one-block gain

At positive prices bounded away from zero, a small increase in the rate
gives a strict margin. At low prices use the extra successes supplied by
a missing trace. The weights may come from arbitrary repetitions of the
same observation in a larger experiment.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

noncomputable section

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {F : Finset (Finset X)} {r a c : ℝ}

/-- The one-copy estimate with a positive bonus on large domains. -/
def Margin (F : Finset (Finset X)) (a c : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ w : Obs F → ℝ, (∀ s, 0 ≤ w s) →
    ∃ D, ∑ s, w s * exp (-t * a + bonus c s) ≤ ∑ s, w s * score t s D

theorem Test.margin (h : Test F r) (hF : F.Nonempty) (hr : F.vcDim ≤ r) (ha : r < a) :
    ∃ c : ℝ, 0 < c ∧ Margin F a c := by
  let N := (Fintype.card (Obs F) : ℝ)
  let m := (Fintype.card X : ℝ)
  have hn : 0 < N := obs_pos hF
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let b := log (1 + 1 / N) / (1 + m)
  have hb : 0 < b := div_pos (log_pos (by simp [hn])) (by positivity)
  let c := min b (b * (a - r))
  have hc : 0 < c := lt_min hb (mul_pos hb (sub_pos.2 ha))
  refine ⟨c, hc, fun t ht w hw => ?_⟩
  rcases le_total b t with hbt | htb
  · obtain ⟨D, hd⟩ := h t ht w hw
    rw [sum_score, mul_sum] at hd
    refine ⟨D, le_trans ?_ hd⟩
    apply sum_le_sum
    intro s _
    rw [mul_comm (exp _) (w s)]
    apply mul_le_mul_of_nonneg_left _ (hw s)
    have hbonus := (bonus_le hc.le s).trans
      ((min_le_right b _).trans (mul_le_mul_of_nonneg_right hbt (sub_pos.2 ha).le))
    exact exp_le_exp.2 (by linarith)
  · apply score_small_price hF (hr.trans ha.le) ht _ w hw
    have hh : c + t * m ≤ log (1 + 1 / N) := by
      calc
        _ ≤ b + b * m := add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right htb hm)
        _ = b * (1 + m) := by ring
        _ = _ := div_mul_cancel₀ _ (by positivity)
    have h' := exp_le_exp.2 hh
    rw [exp_log (by positivity)] at h'
    exact (mul_le_mul_of_nonneg_right h' hn.le).trans_eq
      (by change (1 + 1 / N) * N = N + 1; field_simp)

/-- Collect weights of all inputs with the same current observation. -/
private theorem aggregate (s : Z → Obs F) (w : Z → ℝ) (f : Obs F → ℝ) :
    (∑ o, (∑ z, if s z = o then w z else 0) * f o) = ∑ z, w z * f (s z) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem Margin.reindex (h : Margin F a c) {t : ℝ} (ht : 0 ≤ t)
    (s : Z → Obs F) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ D, ∑ z, w z * exp (-t * a + bonus c (s z)) ≤ ∑ z, w z * score t (s z) D := by
  obtain ⟨D, hd⟩ := h t ht (fun o => ∑ z, if s z = o then w z else 0)
    (fun _ => sum_nonneg fun _ _ => by split <;> simp [hw])
  rw [aggregate, aggregate] at hd
  exact ⟨D, hd⟩

/-- Discounted hits compatible with one additional local restriction. -/
def allowedScore (t : ℝ) (s : Obs F) (p : Option (Finset X))
    (D : Finset X → Finset X) : ℝ :=
  ∑ T, if Accept s p T (D T) then exp (-t * T.card) else 0

theorem allowedScore_nonneg (t : ℝ) (s : Obs F) (p : Option (Finset X))
    (D : Finset X → Finset X) : 0 ≤ allowedScore t s p D :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem Margin.unforced (h : Margin F a c) {t : ℝ} (ht : 0 ≤ t)
    (s : Z → Obs F) (p : Z → Option (Finset X)) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ D, ∑ z, (if p z = none then w z * exp (-t * a + bonus c (s z)) else 0) ≤
      ∑ z, w z * allowedScore t (s z) (p z) D := by
  obtain ⟨D, hd⟩ := h.reindex ht s (fun z => if p z = none then w z else 0)
    (fun _ => by split <;> simp [hw])
  simp only [ite_mul, zero_mul] at hd
  refine ⟨D, hd.trans ?_⟩
  apply sum_le_sum
  intro z _
  by_cases hp : p z = none
  · simp [hp, allowedScore, score, Accept, Allowed]
  · rw [ite_eq_right hp]
    exact mul_nonneg (hw _) (allowedScore_nonneg _ _ _ _)

end

end TruthMines.Results.CompressionRate
