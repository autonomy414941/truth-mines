module

public import TruthMines.Results.AverageTrace.State

/-!
# Closure under pointwise products
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {ι : Type} {x y w : List ι} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List ι → ℂ} {α β γ : ℂ}

namespace State

lemma coefficient (hz : ‖z‖ ≤ 1) (r : ℕ) : ‖z/4^(r+1)‖ ≤ 1/4 := by
  rw [norm_div,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
  exact div_le_div₀ zero_le_one hz (by norm_num)
    (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 1 ≤ r+1))

private lemma two_steps (hz : Disk a δ (r+1) z) (hv : Disk a δ (s+1) v)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hf : f [] = 0)
    (h₁ : ∀ b : ι, State a δ (r+(s+1)) (fun x => (f (x++[b])-z*f x)/4^r * g x))
    (h₂ : ∀ b : ι, State a δ (r+1+s) (fun x => f x * ((g (x++[b])-v*g x)/4^s)))
    (h₃ : ∀ b : ι, State a δ (r+s) (fun x =>
      (f (x++[b])-z*f x)/4^r * ((g (x++[b])-v*g x)/4^s))) :
    State a δ (r+1+(s+1)) (fun x => f x*g x) := by
  have hh := hz.mul hv ha hδ
  rw [show r+1+(s+1)=r+s+1+1 by omega] at hh ⊢
  refine step hh (by simp [hf]) fun b => ?_
  have h := add3 ((h₁ b).weaken ha le_rfl hδ (show r+(s+1) ≤ r+s+1 by omega))
    ((h₂ b).weaken ha le_rfl hδ (show r+1+s ≤ r+s+1 by omega))
    ((h₃ b).weaken ha le_rfl hδ (show r+s ≤ r+s+1 by omega))
    (coefficient (hv.unit ha) s) (coefficient (hz.unit ha) r)
    (by norm_num : ‖(1/4:ℂ)‖ ≤ 1/4)
  convert h using 1
  funext x
  rw [pow_succ,pow_add,pow_succ,pow_succ]
  field_simp
  ring

lemma mul (hf : State a δ r f) (hg : State a δ s g) (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    State a δ (r+s) (fun x => f x*g x) := by
  induction hf generalizing s g with
  | @scalar r c hc => exact (hg.weaken ha le_rfl hδ (Nat.le_add_left _ r)).scale hc
  | mix _ _ hm ih₁ ih₂ =>
    simp_rw [add_mul,mul_assoc]
    exact (ih₁ hg).mix (ih₂ hg) hm
  | @step r f z hz h0 hs ih =>
    have h := step hz h0 hs
    induction hg with
    | @scalar s c hc =>
      simp_rw [mul_comm _ c]
      exact (h.weaken ha le_rfl hδ (Nat.le_add_right _ s)).scale hc
    | @mix s g h' α β _ _ hm ih₁ ih₂ =>
      simp_rw [mul_add,mul_left_comm _ α,mul_left_comm _ β]
      exact ih₁.mix ih₂ hm
    | @step s g v hv g0 gs ig =>
      exact two_steps hz hv ha hδ h0 (fun b => ih b (step hv g0 gs))
        ig (fun b => ih b (gs b))

end State

end

end TruthMines.Results.AverageTrace
