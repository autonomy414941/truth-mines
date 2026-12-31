module

public import TruthMines.Results.SyncTrace.Drive

/-!
# Output statistics with triangular recurrences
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

/-- The budget K bounds the initial value and is passed unchanged
to every forcing term. Rank counts strict drops along a recurrence. -/
inductive Shape (ε : ℝ) : ℕ → ℝ → Signal → Prop
  | scalar {r : ℕ} {K : ℝ} {c : ℂ} (hc : ‖c‖ ≤ K) : Shape ε r K (fun _ => c)
  | mix {r : ℕ} {A B K : ℝ} {f g : Signal} {α β : ℂ}
      (hf : Shape ε r A f) (hg : Shape ε r B g) (hm : ‖α‖*A+‖β‖*B ≤ K) :
      Shape ε r K (fun x => α*f x+β*g x)
  | step {r : ℕ} {K : ℝ} {f : Signal} {z : ℂ} (hz : Near ε z) (h0 : ‖f []‖ ≤ K)
      (hs : ∀ b : Sym, Shape ε r K (fun x => f (x++[b])-z*f x)) : Shape ε (r+1) K f

namespace Shape

lemma nonneg (hf : Shape ε r K f) : 0 ≤ K := by
  induction hf with
  | scalar hc => exact (norm_nonneg _).trans hc
  | mix _ _ hm ih₁ ih₂ => exact le_trans (by positivity) hm
  | step _ h0 => exact (norm_nonneg _).trans h0

lemma scale (hf : Shape ε r A f) (h : ‖α‖*A ≤ B) : Shape ε r B (fun x => α*f x) := by
  simpa using hf.mix (Shape.scalar (c := 0) (K := 0) (by simp))
    (α := α) (β := 0) (K := B) (by simpa)

lemma increase (hf : Shape ε r A f) (h : A ≤ B) : Shape ε r B f := by
  simpa using hf.scale (α := 1) (B := B) (by simpa)

lemma add (hf : Shape ε r A f) (hg : Shape ε r B g) (h : A+B ≤ K) :
    Shape ε r K (fun x => f x+g x) := by
  simpa using hf.mix hg (α := 1) (β := 1) (K := K) (by simpa)

lemma weaken (hf : Shape ε r K f) (hr : r ≤ R) : Shape ε R K f := by
  induction hf generalizing R with
  | scalar hc => exact .scalar hc
  | mix _ _ hm ih₁ ih₂ => exact .mix (ih₁ hr) (ih₂ hr) hm
  | step hz h0 _ ih =>
    cases R with
    | zero => omega
    | succ R => exact .step hz h0 (fun b => ih b (by omega))

lemma sum {ι : Type} (s : Finset ι) {U : ι → Signal} {K : ι → ℝ}
    (hu : ∀ i ∈ s, Shape ε r (K i) (U i)) :
    Shape ε r (∑ i ∈ s, K i) (fun x => ∑ i ∈ s, U i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .scalar (by simp)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hu i (by simp)).add (ih fun j hj => hu j (by simp [hj])) le_rfl

lemma bound (hf : Shape ε r K f) (hx : x.length ≤ N) : ‖f x‖ ≤ K*(↑N+1)^r := by
  induction hf generalizing x with
  | @scalar r K c hc =>
    exact hc.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hc)
      (one_le_pow₀ (by simp)))
  | @mix r A B K f g α β _ _ hm ih₁ ih₂ =>
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih₁ hx) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (ih₂ hx) (norm_nonneg _))).trans ?_
    rw [← mul_assoc,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  | @step r K f z hz h0 hs ih =>
    have hK := (norm_nonneg _).trans h0
    rw [pow_succ,← mul_assoc]
    refine le_trans (b := K*(↑N+1)^r*(↑x.length+1)) ?_ (by gcongr)
    induction x using List.reverseRecOn with
    | nil =>
      simp only [List.length_nil,Nat.cast_zero,zero_add,mul_one]
      exact h0.trans (le_mul_of_one_le_right hK (one_le_pow₀ (by simp)))
    | append_singleton x b ht =>
      simp only [List.length_append,List.length_singleton] at hx ⊢
      have hh := norm_le_norm_sub_add (f (x++[b])) (z*f x)
      rw [norm_mul] at hh
      push_cast
      linarith only [hh,ih b (by omega : x.length ≤ N),
        (mul_le_of_le_one_left (norm_nonneg _) hz.unit).trans (ht (by omega))]

end Shape

end

end TruthMines.Results.SyncTrace
