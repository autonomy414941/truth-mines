module

public import TruthMines.Results.MatrixTrace.Layer

/-!
# Products of triangular states sharing a mask

Closure must account for two row updates at the same letter. Their
cross term is a product evaluated on one column list, so it consumes
the sum of the two column budgets.
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace

variable {ι κ : Type} {Γ : Grades κ}
variable {D T r s : ℕ} {δ ε : ℝ} {α β γ z v : ℂ}

namespace Layer

variable {A B C : Surface ι κ}

lemma add3 (hA : Layer Γ δ ε D r A) (hB : Layer Γ δ ε D r B) (hC : Layer Γ δ ε D r C)
    (hu : ‖α‖ ≤ 1/4) (hv : ‖β‖ ≤ 1/4) (hw : ‖γ‖ ≤ 1/4) :
    Layer Γ δ ε D r (fun U I => α*A U I + β*B U I + γ*C U I) := by
  have ha : ‖2*α‖+‖2*β‖ ≤ 1 := by rw [norm_mul,norm_mul]; norm_num; linarith
  have hb : ‖(1/2:ℂ)‖+‖γ‖ ≤ 1 := by norm_num; linarith
  convert (hA.mix hB ha).mix hC hb using 1
  funext U I
  ring

private lemma joint (hz : Disk 0 δ (r+1) z) (hv : Disk 0 δ (s+1) v)
    (hδ : 0 ≤ δ) (he : 0 ≤ ε) (h0 : ∀ I, A [] I = 0)
    (h₁ : ∀ x, Layer Γ δ ε D (r+(s+1)) (fun U I =>
      (A (U++[x]) I - z*A U I)/4^r * B U I))
    (h₂ : ∀ x, Layer Γ δ ε D (r+1+s) (fun U I =>
      A U I * ((B (U++[x]) I - v*B U I)/4^s)))
    (h₃ : ∀ x, Layer Γ δ ε D (r+s) (fun U I =>
      (A (U++[x]) I - z*A U I)/4^r * ((B (U++[x]) I - v*B U I)/4^s))) :
    Layer Γ δ ε D (r+1+(s+1)) (fun U I => A U I*B U I) := by
  have hh := hz.mul hv le_rfl hδ
  rw [show r+1+(s+1)=r+s+1+1 by omega] at hh ⊢
  refine step hh (by simp [h0]) fun x => ?_
  have h := add3 ((h₁ x).widen hδ he le_rfl (show r+(s+1) ≤ r+s+1 by omega))
    ((h₂ x).widen hδ he le_rfl (show r+1+s ≤ r+s+1 by omega))
    ((h₃ x).widen hδ he le_rfl (show r+s ≤ r+s+1 by omega))
    (State.coefficient (hv.unit le_rfl) s) (State.coefficient (hz.unit le_rfl) r)
    (by norm_num : ‖(1/4:ℂ)‖ ≤ 1/4)
  convert h using 1
  funext U I
  rw [pow_succ,pow_add,pow_succ,pow_succ]
  field_simp
  ring

lemma mul (hA : Layer Γ δ ε D r A) (hB : Layer Γ δ ε T s B) (hδ : 0 ≤ δ) (he : 0 ≤ ε) :
    Layer Γ δ ε (D+T) (r+s) (fun U I => A U I*B U I) := by
  induction hA generalizing s B with
  | @coeff r u hu =>
    exact (coeff_mul hu hB he).widen hδ he le_rfl (Nat.le_add_left _ r)
  | mix _ _ h ihA ihB =>
    simp_rw [add_mul,mul_assoc]
    exact (ihA hB).mix (ihB hB) h
  | @step r A z hz h0 hs ih =>
    have h := step hz h0 hs
    induction hB with
    | @coeff s u hu =>
      simp_rw [mul_comm _ (u _),add_comm D T]
      exact (coeff_mul hu h he).widen hδ he le_rfl (Nat.le_add_right _ s)
    | @mix s B C α β _ _ hm ih₁ ih₂ =>
      simp_rw [mul_add,mul_left_comm _ α,mul_left_comm _ β]
      exact ih₁.mix ih₂ hm
    | @step s B v hv g0 gs ig =>
      exact joint hz hv hδ he h0 (fun x => ih x (step hv g0 gs))
        ig (fun x => ih x (gs x))

end Layer

end

end TruthMines.Results.MatrixTrace
