module

public import TruthMines.Results.FiveBody.FastCharge

/-!
# Visits without a fast reference point

The momentum p uses any choice of closest pair at each time, so it
need not be continuous. The triple spin P is independent of that choice.
One visit carrying an important time then costs a fixed positive amount.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {a b c U K : ℝ} {p P : ℝ → Space}

lemma slow_spin (hc : c ∈ Icc a b) (hU : 0 < U) (hK : 0 ≤ K)
    (htorque : ∀ t ∈ Icc a b, ‖P t-P c‖ ≤ K/U)
    (hsmall : 1+‖p c‖ < U → ‖P c‖ ≤ K/U)
    (hslow : ∀ t ∈ Icc a b, U ≤ 1+‖p t‖ → (1+‖p t‖)*‖P t‖ ≤ K) :
    ∀ t ∈ Icc a b, ‖P t‖ ≤ 2*K/U ∧ (1+‖p t‖)*‖P t‖ ≤ 2*K := by
  have he : ‖P c‖ ≤ K/U := by
    rcases lt_or_ge (1+‖p c‖) U with h|h
    · exact hsmall h
    · rw [le_div_iff₀' hU]
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (hslow c hc h)
  intro t ht
  have hl : ‖P t‖ ≤ 2*K/U := by
    have := (norm_sub_norm_le (P t) (P c)).trans (htorque t ht)
    rw [mul_div_assoc]
    linarith
  refine ⟨hl,?_⟩
  rcases le_total U (1+‖p t‖) with h|h
  · linarith [hslow t ht h]
  · exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ((le_div_iff₀' hU).mp hl)

lemma slow_visit {S Q d : ℝ → ℝ} {q : ℝ} {g : ℝ → ENNReal}
    (hc : c ∈ Icc a b) (hU : 0 < U) (hK : 0 ≤ K) (hq : 0 < q)
    (htorque : ∀ t ∈ Icc a b, ‖P t-P c‖ ≤ K/U)
    (hsmall : 1+‖p c‖ < U → ‖P c‖ ≤ K/U)
    (hslow : ∀ t ∈ Icc a b, U ≤ 1+‖p t‖ → (1+‖p t‖)*‖P t‖ ≤ K)
    (hs : ∀ t ∈ Icc a b, HasDerivAt S (d t) t) (hd : ContinuousOn d (Icc a b))
    (hentry : S a = 2 ∨ Q a = q) (hsc : S c ≤ 1) (hqc : 2*q ≤ Q c)
    (hin : ∀ t ∈ Icc a b, ‖P t‖ ≤ 2*K/U → 1 ≤ S t → d t < 0 →
      ENNReal.ofReal (incomingWeight (p t) ‖P t‖ * (-d t)) ≤ g t)
    (hout : Q a = q → ∃ R u : ℝ → ℝ, R a = Q a ∧
      (∀ t ∈ Icc a b, Q t ≤ R t) ∧ (∀ t ∈ Icc a b, HasDerivAt R (u t) t) ∧
      ContinuousOn u (Icc a b) ∧ ∀ t ∈ Icc a b, ‖P t‖ ≤ 2*K/U →
        Q t ≤ 2*q → 0 < u t → ENNReal.ofReal (u t / q) ≤ g t) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ ∫⁻ t in Icc a b, g t := by
  have h := slow_spin hc hU hK htorque hsmall hslow
  rcases hentry with ha|ha
  · apply unit_slab_cost (by positivity) g hc hs hd ha hsc
    intro t ht h₁ h₂
    have hw : 1/(1+2*K)^3 ≤ incomingWeight (p t) ‖P t‖ := by
      unfold incomingWeight
      have := (h t ht).2
      gcongr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw (by linarith))).trans
      (hin t ht (h t ht).1 h₁ h₂)
  · obtain ⟨R,u,hr,hu,h₁,h₂,h₃⟩ := hout ha
    refine le_trans (b := 1) ?_ (exterior_slab_cost hq g hc h₁ h₂ (hr.trans ha)
      (hqc.trans (hu c hc)) (fun t ht hd' => h₃ t ht (h t ht).1 ((hu t ht).trans hd')))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀
      (one_le_pow₀ (by linarith)) (by positivity))

end TruthMines.FiveBody
