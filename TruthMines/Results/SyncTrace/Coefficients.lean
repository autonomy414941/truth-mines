module

public import TruthMines.Results.SyncTrace.Drive

/-!
# Control of the two-by-two response matrix
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}

lemma drive_error (hz : Near ε z) (hq : Near ε q) (b : Sym) (w : Bits) :
    ‖drive z q (basis b) w - (w.count b:ℂ)‖ ≤ (w.length:ℝ)^2*ε := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    have he : ((w++[j]).count b:ℂ) = (w.count b:ℂ) + basis b j := by
      by_cases hj : j = b
      · subst j; simp [basis]
      simp [basis,hj]
    rw [drive_snoc,he,List.length_append,List.length_singleton,Nat.cast_succ,
      show z*drive z q (basis b) w + q^w.length*basis b j -
        (w.count b+basis b j) = (drive z q (basis b) w - w.count b) -
          ((1-z)*drive z q (basis b) w+(1-q^w.length)*basis b j) by ring]
    have hb : ‖basis b j‖ ≤ 1 := by unfold basis; split <;> simp
    refine (norm_sub_le _ _).trans ((add_le_add ih ((norm_add_le _ _).trans ?_)).trans
      (b := (w.length:ℝ)^2*ε + (ε*w.length + w.length*ε)) ?_)
    · rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hz.close (drive_bound hz hq b w) (norm_nonneg _) hz.nonneg)
        ((mul_le_of_le_one_right (norm_nonneg _) hb).trans (hq.power w.length))
    linarith [hz.nonneg]

lemma Regular.coeff_le (hC : Regular C H n) (hz : Near ε z) (hq : Near ε q) (b j : Sym) :
    ‖coeff C z q b j‖ ≤ H :=
  (cm_norm _ _).trans (((C b).mono (drive_bound hz hq j)).trans (hC.mean_le b))

lemma Regular.coeff_close (hC : Regular C H n) (hz : Near ε z) (hq : Near ε q) (b j : Sym) :
    ‖coeff C z q b j - (countMean (C b) j:ℂ)‖ ≤ H*ε := by
  have he : (countMean (C b) j:ℂ) = cm (C b) (fun w => (w.count j:ℂ)) := by
    simpa only [countMean,Complex.ofReal_natCast] using
      (cm_real (C b) (fun w => (w.count j:ℝ))).symm
  rw [coeff,he,← cm_sub]
  exact cm_second (drive_error hz hq j) (hC.moment b) hz.nonneg

lemma Regular.coeff_prod (hC : Regular C H n) (hz : Near ε z) (hq : Near ε q) (j k : Sym) :
    ‖coeff C z q 0 j*coeff C z q 1 k-(countMean (C 0) j:ℂ)*(countMean (C 1) k:ℂ)‖ ≤
      2*H^2*ε := by
  have hh (a b c d : ℂ) : a*b-c*d = a*(b-d)+(a-c)*d := by ring
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (count_nonneg _ _)]
  have he := hz.nonneg
  have hp := hC.pos
  exact (add_le_add (mul_le_mul (hC.coeff_le hz hq _ _) (hC.coeff_close hz hq _ _)
      (norm_nonneg _) hp.le)
    (mul_le_mul (hC.coeff_close hz hq _ _) (hC.counts _ _) (count_nonneg _ _) (by positivity))).trans_eq
    (by ring)

end

end TruthMines.Results.SyncTrace
