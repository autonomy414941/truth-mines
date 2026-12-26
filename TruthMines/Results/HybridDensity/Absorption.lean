module

public import TruthMines.Results.HybridDensity.Criterion
public import TruthMines.Results.HybridDensity.Lengths

/-!
# Closing the reflection inequality

Take the infimum over all constants controlling the same family of
translated first moments. A positive power saving in T halves the
coefficient of this unknown constant, independently of the translation.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

variable {d k : ℕ} {F : Family d} {S : Finset Mark}
variable {α L B C R A T η ε σ₀ σ : ℝ}

theorem momentBound.mono (h : momentBound F S α B) (h' : B ≤ L) :
    momentBound F S α L :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right h' (by positivity))

private theorem halve (hL : 0 ≤ L) (h0 : ∃ B : ℝ, 0 ≤ B ∧ momentBound F S α B)
    (h : ∀ B : ℝ, 0 ≤ B → momentBound F S α B → momentBound F S α (L + B / 2)) :
    momentBound F S α (2 * L) := by
  let U := {B : ℝ | 0 ≤ B ∧ momentBound F S α B}
  have hne : U.Nonempty := h0
  have hb : BddBelow U := ⟨0, fun _ h' => h'.1⟩
  have hl : 0 ≤ sInf U := le_csInf hne (fun _ h' => h'.1)
  have hm : momentBound F S α (sInf U) := by
    intro v
    have hp : 0 < (1 + |v|) ^ (2 * d) := by positivity
    rw [← div_le_iff₀ hp]
    exact le_csInf hne fun B hB => (div_le_iff₀ hp).mpr (hB.2 v)
  have hstep : L + sInf U / 2 ∈ U := ⟨by positivity, h _ hl hm⟩
  exact hm.mono (by linarith [csInf_le hb hstep])

private theorem ordinary_polynomial (hp : Margins d η σ₀ ε) (h : Sample F S T σ)
    (hσ : σ₀ ≤ σ) (hJ : T ^ densityExp d σ ε ≤ (S.card : ℝ))
    (hc : bandCriterion F k η C) (v : ℝ) :
    bandSum S (fun _ => auxiliary η) v F.a k 1 ((T * (1 + |v|)) ^ lengthExp d η) ≤
      C * S.card * (T ^ momentExp d σ η * (1 + |v|) ^ (2 * d)) := by
  have ht : 1 ≤ T := by linarith [h.height]
  have hv : 1 ≤ 1 + |v| := by simp
  have htv := one_le_mul_of_one_le_of_one_le ht hv
  have hy : 1 ≤ (T * (1 + |v|)) ^ lengthExp d η :=
    Real.one_le_rpow htv (by linarith [hp.length_lower])
  exact hc S T σ h (hp.gap.trans hσ) _ (auxiliary η) _ _ _ _ _ le_rfl
    (fun _ _ => ⟨le_rfl, by linarith [hp.alpha_upper]⟩) le_rfl hy (by positivity)
    (.inl rfl) (hp.ordinary_band_line ht hσ hv) (hp.ordinary_band_residue ht hσ hv hJ)

theorem Sample.absorbed (h : Sample F S T σ) (hf : F.Admissible) (hp : Margins d η σ₀ ε)
    (hσ : σ₀ ≤ σ) (hJ : T ^ densityExp d σ ε ≤ (S.card : ℝ))
    (hg : hasGrowth F A) (hA : 1 ≤ A) (hr : reflects F R) (hR : 1 ≤ R)
    (hc : bandCriterion F k η C) (hC : 1 ≤ C) (hk : 3 * d + 5 ≤ k)
    (hT : smoothingConstant k * R * T ^ (-saving η) ≤ 1 / 2) :
    momentBound F S (auxiliary η) (2 * (C * S.card * T ^ momentExp d σ η)) := by
  have ht : 1 ≤ T := by linarith [h.height]
  have hh := smoothingConstant_nonneg k
  refine halve (by positivity) (h.initial hg hA hp.alpha_lower hp.alpha_upper) ?_
  intro B hB hm v
  have hv : 1 ≤ 1 + |v| := by simp
  let Y := (T * (1 + |v|)) ^ lengthExp d η
  have hy : 1 ≤ Y := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le ht hv)
    (by linarith [hp.length_lower])
  refine (h.ordinary hf hg hA hr hR hm hp.alpha_lower hp.alpha_upper hk v hy).trans ?_
  rw [add_mul, mul_assoc (C * S.card)]
  refine add_le_add (ordinary_polynomial hp h hσ hJ hc v) ?_
  have hdec : smoothingConstant k * R *
      (Y ^ (1 - 2 * auxiliary η) * (T * (1 + |v|)) ^ reflectPower d (auxiliary η)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hp.shift_contraction ht hv) (by positivity)).trans hT
  calc
    _ = (smoothingConstant k * R *
        (Y ^ (1 - 2 * auxiliary η) * (T * (1 + |v|)) ^ reflectPower d (auxiliary η))) *
        (B * (1 + |v|) ^ (2 * d)) := by ring
    _ ≤ 1 / 2 * (B * (1 + |v|) ^ (2 * d)) :=
      mul_le_mul_of_nonneg_right hdec (by positivity)
    _ = _ := by ring

end TruthMines.Results.HybridDensity
