module

public import TruthMines.Results.AverageTrace.History

/-!
# Narrow Fourier band approximations and their response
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
variable {K : Row} {J : Row → Curve σ}

def trig (U : Finset ℕ) (c z : Row) : Row := fun j => ∑ i ∈ U, c i * z i ^ j

/-- Only indices below N are used, so a finite Fourier series suffices. -/
def Band (N : ℕ) (b M : ℝ) (K : Row) :=
  ∃ (U : Finset ℕ) (c z : Row),
    (∀ i ∈ U, ‖z i‖ = 1 ∧ ‖1-z i‖ ≤ 10^6*b) ∧
    (∑ i ∈ U, ‖c i‖) ≤ exp (M/2) ∧
    ∀ j < N, ‖K j-trig U c z j‖ ≤ exp (-(11*M/2))

/-- The mask enters a latest term or an earlier history linearly. -/
structure Action (N : ℕ) (b δ : ℝ) (r : ℕ) (M : ℝ) (J : Row → Curve σ) : Prop where
  sub : ∀ F G x j, J F x j - J G x j = J (fun i => F i-G i) x j
  bound : ∀ F t, 0 ≤ t → (∀ i < N, ‖F i‖ ≤ t) → ∀ x : List σ, x.length = N →
    ∀ j < N, ‖J F x j‖ ≤ exp (M/4)*t
  expand : ∀ U c z x j, J (trig U c z) x j =
    ∑ i ∈ U, c i * J (fun k => z i ^ k) x j
  wave : ∀ z : ℂ, ‖z‖ = 1 → ‖1-z‖ ≤ 10^6*b →
    ∃ (e : ℂ) (F : Curve σ), ‖e‖ ≤ 2 ∧ Mode N b δ r 1 F ∧
      ∀ x : List σ, x.length = N → ∀ j < N, J (fun k => z^k) x j = e * F x j

lemma trig_bound {U : Finset ℕ} {c z : Row} (h : ∀ i ∈ U, ‖z i‖ = 1)
    (j : ℕ) : ‖trig U c z j‖ ≤ ∑ i ∈ U, ‖c i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul,norm_pow,h i hi,one_pow,mul_one]

lemma Band.cover (h : Band N b M K) (hM : 10 ≤ M) (ha : Action N b δ r M J) :
    Cover N b δ r 1 M (J K) := by
  obtain ⟨U,c,z,hz,hc,he⟩ := h
  refine ⟨J (trig U c z),?_,?_⟩
  · have hh (i : ℕ) (hi : i ∈ U) := ha.wave (z i) (hz i hi).1 (hz i hi).2
    choose! e F hf hF hq using hh
    refine ⟨ℕ,U,fun i => c i * e i,F,hF,?_,?_⟩
    · simp only [Nat.cast_one,one_mul]
      refine le_trans (b := (∑ i ∈ U, ‖c i‖)*2) ?_ ?_
      · rw [sum_mul]
        apply sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans
        (times_exp (by linarith))
    intro x hx j hj
    rw [ha.expand]
    exact sum_congr rfl fun i hi => by rw [hq i hi x hx j hj,mul_assoc]
  intro x hx j hj
  have hh := ha.bound (trig U c z) _ (exp_pos (M/2)).le
    (fun j _ => (trig_bound (fun i hi => (hz i hi).1) j).trans hc) x hx j hj
  have ht := ha.bound _ _ (exp_pos (-(11*M/2))).le he x hx j hj
  rw [← exp_add] at hh
  rw [← ha.sub,← exp_add] at ht
  simp only [Close,Nat.cast_one,one_mul]
  have hl := exp_le_exp.mpr (show M/4+ -(11*M/2) ≤ M/4 + M/2 by linarith)
  refine ⟨?_,hh.trans (exp_le_exp.mpr (by linarith)),ht.trans (exp_le_exp.mpr (by linarith))⟩
  refine (norm_le_norm_sub_add _ (J (trig U c z) x j)).trans ?_
  exact (add_le_add (ht.trans hl) hh).trans (exp_twice (by linarith))

end

end TruthMines.Results.AverageTrace
