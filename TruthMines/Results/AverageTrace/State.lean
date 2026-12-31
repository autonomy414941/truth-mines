module

public import TruthMines.Results.AverageTrace.InverseDisk

/-!
# Triangular recurrences on words
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

abbrev Signal := Bits → ℂ

variable {ι : Type} {x y w : List ι} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List ι → ℂ} {α β γ : ℂ}

/-- States of rank r. On appending a letter the new value is a
damped copy of the old one plus a forcing term of smaller rank.
The coefficient budget 4^(r−1) allows products without normalization. -/
inductive State (a δ : ℝ) : ℕ → (List ι → ℂ) → Prop
  | scalar {r : ℕ} {c : ℂ} (hc : ‖c‖ ≤ 1) : State a δ r (fun _ => c)
  | mix {r : ℕ} {f g : List ι → ℂ} {α β : ℂ} (hf : State a δ r f) (hg : State a δ r g)
      (hm : ‖α‖+‖β‖ ≤ 1) : State a δ r (fun x => α*f x+β*g x)
  | step {r : ℕ} {f : List ι → ℂ} {z : ℂ} (hz : Disk a δ (r+1) z) (h0 : f [] = 0)
      (hs : ∀ b : ι, State a δ r (fun x => (f (x++[b])-z*f x)/4^r)) :
      State a δ (r+1) f

namespace State

lemma scale (hf : State a δ r f) (h : ‖α‖ ≤ 1) : State a δ r (fun x => α*f x) := by
  simpa using hf.mix (scalar (ι := ι) (r := r) (c := 0) (by simp))
    (α := α) (β := 0) (by simpa)

lemma add3 (hf : State a δ r f) (hg : State a δ r g) (hh : State a δ r h)
    (hu : ‖α‖ ≤ 1/4) (hv : ‖β‖ ≤ 1/4) (hw : ‖γ‖ ≤ 1/4) :
    State a δ r (fun x => α*f x + β*g x + γ*h x) := by
  have ha : ‖2*α‖+‖2*β‖ ≤ 1 := by rw [norm_mul,norm_mul]; norm_num; linarith
  have hb : ‖(1/2:ℂ)‖+‖γ‖ ≤ 1 := by norm_num; linarith
  convert (hf.mix hg ha).mix hh hb using 1
  funext x
  ring

lemma weaken (hf : State a δ r f) (ha : 0 ≤ b) (hb : b ≤ a) (hδ : 0 ≤ δ) (hr : r ≤ R) :
    State b δ R f := by
  induction hf generalizing R with
  | scalar hc => exact scalar hc
  | mix _ _ hm ih₁ ih₂ => exact mix (ih₁ hr) (ih₂ hr) hm
  | @step r f z hz h0 hs ih =>
    obtain ⟨R,rfl⟩ : ∃ k, R=k+1 := ⟨R-1,by omega⟩
    refine step (hz.weaken ha hb hδ hr) h0 fun c => ?_
    have hh : ‖(4:ℂ)^r/4^R‖ ≤ 1 := by
      rw [norm_div,norm_pow,norm_pow]
      rw [show ‖(4:ℂ)‖=4 by norm_num,div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    convert (ih c (show r ≤ R by omega)).scale hh using 1
    funext x
    field_simp

lemma conjugate (hf : State a δ r f) : State a δ r (fun x => conj (f x)) := by
  induction hf with
  | scalar hc => exact scalar (by simpa)
  | mix _ _ hm ih₁ ih₂ =>
    simp only [map_add,map_mul]
    exact mix ih₁ ih₂ (by simpa)
  | step hz h0 _ ih =>
    refine step hz.conjugate (by simp [h0]) fun c => ?_
    simpa [map_ofNat] using ih c

end State

end

end TruthMines.Results.AverageTrace
