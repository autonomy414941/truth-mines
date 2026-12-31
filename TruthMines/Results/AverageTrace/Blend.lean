module

public import TruthMines.Results.AverageTrace.Landing

/-!
# Finite linear combinations of modulated states
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {σ : Type} [Inhabited σ] [Marks σ]
variable {x y w : List σ} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List σ → ℂ} {α β γ : ℂ}
variable {P Q : MarkOn σ}
variable {W : ℕ → ℝ}
variable {S U : List (Tone σ)} {T : Tone σ}
variable {G : List (Gate σ)} {g₀ : Gate σ}
variable {A C D : Curve σ} {ν : ℂ}
variable {M : ℝ}

/-- Each of k factors has introduced at most a million times the new
radial scale in frequency displacement. -/
def Mode (N : ℕ) (b δ : ℝ) (r k : ℕ) (A : Curve σ) :=
  ∃ (z : ℂ) (P : MarkOn σ), ‖z‖ = 1 ∧ ‖1-z‖ ≤ k*(10^6*b) ∧ Live b δ r P ∧
    ∀ x : List σ, x.length = N → ∀ j < N, A x j = z^j*readAt P x j

def Blend (N : ℕ) (b δ : ℝ) (r k : ℕ) (M : ℝ) (A : Curve σ) :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (F : ι → Curve σ),
    (∀ i ∈ s, Mode N b δ r k (F i)) ∧ (∑ i ∈ s, ‖c i‖) ≤ exp (k*M) ∧
    ∀ x : List σ, x.length = N → ∀ j < N, A x j = ∑ i ∈ s, c i * F i x j

lemma Mode.mul (h : Mode N b δ r k A) (h' : Mode N b δ s l C) (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    Mode N b δ (r+s) (k+l) (fun x j => A x j*C x j) := by
  obtain ⟨z,P,hz,hf,hP,hA⟩ := h
  obtain ⟨v,Q,hv,hg,hQ,hC⟩ := h'
  refine ⟨z*v,_,by rw [norm_mul,hz,hv,one_mul],
    (freq_mul hz).trans (by push_cast; linarith),hP.mul hQ hb hδ,?_⟩
  intro x hx j hj
  dsimp only
  rw [hA x hx j hj,hC x hx j hj,mul_pow]
  unfold readAt
  ring

lemma Blend.mul (h : Blend N b δ r k M A) (h' : Blend N b δ s l M C) (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    Blend N b δ (r+s) (k+l) M (fun x j => A x j*C x j) := by
  obtain ⟨ι,U,c,F,hF,hc,hA⟩ := h
  obtain ⟨κ,V,e,G,hG,he,hC⟩ := h'
  refine ⟨ι × κ,U ×ˢ V,fun ij => c ij.1*e ij.2,fun ij x j => F ij.1 x j * G ij.2 x j,?_,?_,?_⟩
  · intro ij hij
    exact (hF _ (mem_product.mp hij).1).mul (hG _ (mem_product.mp hij).2) hb hδ
  · simp only [norm_mul,sum_product,← sum_mul_sum,Nat.cast_add,add_mul,exp_add]
    exact mul_le_mul hc he (by positivity) (exp_pos _).le
  intro x hx j hj
  dsimp only
  rw [hA x hx j hj,hC x hx j hj,sum_mul_sum,sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

lemma Blend.one (N : ℕ) (b δ M : ℝ) :
    Blend (σ := σ) N b δ 0 0 M (fun _ _ => 1) := by
  refine ⟨Unit,{()},fun _ => 1,fun _ _ _ => 1,?_,by simp,by simp⟩
  intro i _
  exact ⟨1,fun _ _ => 1,norm_one,by simp,Marks.one _ _,by simp [readAt]⟩

lemma Blend.survey_bound (h : Blend N b δ r k M A) (hh : Pairing x y N d)
    (hs : ∀ F, Mode N b δ r k F → ‖survey N d b ν x y F‖ ≤ t) (ht : 0 ≤ t) :
    ‖survey N d b ν x y A‖ ≤ exp (k*M)*t := by
  obtain ⟨ι,U,c,F,hF,hc,hA⟩ := h
  have he : survey N d b ν x y A = ∑ i ∈ U, c i * survey N d b ν x y (F i) := by
    unfold AverageTrace.survey
    simp_rw [mul_sum]
    rw [sum_comm (s := U)]
    apply sum_congr rfl
    intro j hj
    have hu : d+j < N := by have := mem_range.mp hj; omega
    rw [hA x hh.left _ hu,hA y hh.right _ hu,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc ht))
  rw [sum_mul]
  exact sum_le_sum fun i hi => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hs _ (hF i hi)) (norm_nonneg _)

end

end TruthMines.Results.AverageTrace
