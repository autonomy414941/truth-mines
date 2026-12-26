module

public import TruthMines.Results.FiniteSums.Moment

/-!
# Adding distortion bounds using independent labels
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {A B G : Type}

lemma avg_pos (q : Law A) {f : A → ℝ} (hf : ∀ a ∈ q.s, 0 < f a) :
    0 < q.E f :=
  sum_pos (fun a ha ↦ mul_pos (q.pos ha) (hf a ha)) q.nonempty

lemma avg_sum (q : Law A) (s : Finset B) (f : A → B → ℝ) :
    q.E (fun x ↦ ∑ i ∈ s, f x i) = ∑ i ∈ s, q.E (fun x ↦ f x i) := by
  simp only [Law.E, mul_sum]
  rw [sum_comm]

lemma avg_right (q : Law A) (c : ℝ) (f : A → ℝ) :
    q.E (fun x ↦ f x * c) = q.E f * c := by
  simp only [Law.E, sum_mul, mul_assoc]

lemma avg_neg (q : Law A) (f : A → ℝ) :
    q.E (fun x ↦ -f x) = -q.E f := by simp [Law.E]

lemma exp_mean_pos (q : Law A) (f : A → ℝ) :
    0 < q.E (fun x ↦ exp (f x)) :=
  avg_pos q (fun _ _ ↦ exp_pos _)

variable [AddCommGroup G]

/-- A law on labels together with penalties for each input. A pair's
distortion is bounded by the sum of its penalties at any one label. -/
def Price (p : Law G) (d : G → ℝ) (r : ℝ) : Prop :=
  ∃ (A : Type) (q : Law A) (f : A → G → ℝ),
    (∀ a x y, d (x - y) ≤ f a x + f a y) ∧
      p.E (fun x ↦ -log (q.E fun a ↦ exp (-f a x))) ≤ r

namespace Price

variable {p : Law G} {d e : G → ℝ} {r t : ℝ}

lemma mono (h : Price p d r) (he : ∀ x, e x ≤ d x) (ht : r ≤ t) :
    Price p e t := by
  obtain ⟨A,q,f,hf,hq⟩ := h
  exact ⟨A,q,f,fun a x y ↦ (he _).trans (hf a x y),hq.trans ht⟩

lemma fixed (p : Law G) {c : ℝ} (hc : 0 ≤ c) :
    Price p (fun _ ↦ c) c := by
  refine ⟨G, Law.unit, fun _ _ ↦ c, fun _ _ _ ↦ by linarith, ?_⟩
  simp

lemma add (hd : Price p d r) (he : Price p e t) :
    Price p (fun x ↦ d x + e x) (r + t) := by
  obtain ⟨A,q,f,hf,hq⟩ := hd
  obtain ⟨B,u,g,hg,hu⟩ := he
  refine ⟨A × B, Law.combine q u Prod.mk, fun a x ↦ f a.1 x + g a.2 x,
    fun a x y ↦ by linarith [hf a.1 x y,hg a.2 x y], ?_⟩
  refine le_trans (le_of_eq ?_) (add_le_add hq hu)
  rw [← p.add]
  apply p.congr
  intro x _
  simp only [Law.E_combine, neg_add, exp_add, Law.mul, avg_right]
  rw [log_mul (exp_mean_pos q _).ne' (exp_mean_pos u _).ne', neg_add]

lemma sum {ι : Type} (s : Finset ι) (d : ι → G → ℝ) (r : ι → ℝ)
    (h : ∀ i ∈ s, Price p (d i) (r i)) :
    Price p (fun x ↦ ∑ i ∈ s, d i x) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using fixed p (le_refl (0:ℝ))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

end Price

end TruthMines.Results.BernoulliEndpoint
