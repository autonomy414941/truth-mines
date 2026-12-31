module

public import TruthMines.Results.SyncTrace.Shape

/-!
# Translations and averages of triangular statistics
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

namespace Shape

lemma mean {U : Bits → Signal}
    (hu : ∀ w, 0 < P.mass w → Shape ε r K (U w)) :
    Shape ε r K (fun x => cm P (fun w => U w x)) := by
  obtain ⟨s,hs⟩ := P.expand
  have he : ∑ w ∈ s, P.mass w*K = K := by simpa using (hs (fun _ => K)).symm
  simp_rw [expand_cm hs]
  refine (Shape.sum (U := fun w x => (P.mass w:ℂ)*U w x)
    (K := fun w => P.mass w*K) s ?_).increase he.le
  intro w _
  rcases (P.mass_nonneg w).eq_or_lt with h|h
  · simp only [← h,Complex.ofReal_zero,zero_mul]
    exact .scalar (by simp)
  exact (hu w h).scale (by simp [abs_of_pos h])

lemma error
    (hz : Near ε z) (hK : 0 ≤ K)
    (hs : ∀ b : Sym, ∀ u : Bits, u.length ≤ n →
      Shape ε r K (fun x => f ((x++u)++[b])-z*f (x++u))) (hw : w.length ≤ n) :
    Shape ε r (w.length*K) (fun x => f (x++w)-z^w.length*f x) := by
  induction w using List.reverseRecOn with
  | nil => simp only [List.append_nil,List.length_nil,pow_zero,one_mul,sub_self,
      Nat.cast_zero,zero_mul]; exact .scalar (by simp)
  | append_singleton w b ih =>
    simp only [List.length_append,List.length_singleton] at hw ⊢
    convert (ih (by omega)).mix (hs b w (by omega)) (α := z) (β := 1)
      (K := ((↑(w.length+1):ℝ)*K)) (by
        rw [norm_one,Nat.cast_succ]; linarith only [
          mul_le_of_le_one_left (show 0 ≤ (w.length:ℝ)*K by positivity) hz.unit]) using 1
    funext x
    rw [← List.append_assoc,pow_succ]
    ring

lemma translate (hf : Shape ε r K f) (hw : w.length ≤ n) :
    Shape ε r (K*(↑n+1)^r) (fun x => f (x++w)) := by
  induction hf generalizing w with
  | scalar hc =>
    exact .scalar (hc.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hc)
      (one_le_pow₀ (by simp))))
  | mix _ _ hm ih₁ ih₂ =>
    exact .mix (ih₁ hw) (ih₂ hw) (by
      rw [← mul_assoc,← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity))
  | @step r K f z hz h0 hs ih =>
    have hK := (norm_nonneg _).trans h0
    have hh := error (f := f) hz (show 0 ≤ K*(↑n+1)^r by positivity)
      (fun b _ hu => ih b hu) hw
    have ht := (Shape.step hz h0 hs).mix (hh.weaken (Nat.le_succ r))
      (α := z^w.length) (β := 1) (K := K*(↑n+1)^(r+1)) (by
        rw [norm_one,one_mul,pow_succ]
        have hw' : (w.length:ℝ) ≤ n := by exact_mod_cast hw
        linarith only [mul_le_of_le_one_left hK (hz.power_le w.length),
          mul_le_mul_of_nonneg_right hw' (show 0 ≤ K*(↑n+1)^r by positivity),
          le_mul_of_one_le_right hK (one_le_pow₀ (n := r) (show (1:ℝ) ≤ ↑n+1 by simp))])
    simpa using ht

end Shape

end

end TruthMines.Results.SyncTrace
