module

public import TruthMines.Results.PopulationTrace.Evaluation

/-!
# A nonnegative source test annihilating the sparse side

Square a centered product so the unbounded number of competitors on the other
side cannot cancel the contribution at the selected point.
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

lemma witness (h : Plan p n R M S) {V : Finset Bits} (hv : V ⊆ words 2 n)
    (hc : V.card + V.card ≤ M) (hx : x ∈ words 2 n) (hne : x ∉ V) :
    ∃ g : Bits → ℝ, State 0 (angular S/M) (R*M) (fun u => (g u:ℂ)) ∧
      (∀ y ∈ V, g y = 0) ∧ (∀ y, 0 ≤ g y) ∧ exp (-(6*expense M S)) ≤ g x := by
  classical
  have he (y : Bits) : ∃ f, y ∈ V → State 0 (angular S/M) R f ∧ f y = 0 ∧
      exp (-(3*(M*S^131))) ≤ ‖f x‖ := by
    by_cases hmem : y ∈ V
    · obtain ⟨f,hf⟩ := h.factor le_rfl ((mem_words x n).mp hx) ((mem_words y n).mp (hv hmem))
        (by rintro rfl; contradiction)
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => 0,fun h => (hmem h).elim⟩
  choose F hf using he
  let G (x : Bits) := ∏ y ∈ V, F y x
  have hh : State 0 (angular S/M) (R*V.card) G :=
    state_product h.aperture (fun y hy => (hf y hy).1)
  have hr : R*V.card + R*V.card ≤ R*M := by rw [← Nat.mul_add]; gcongr
  refine ⟨fun u => ‖G u‖^2,?_,fun y hy => ?_,fun y => sq_nonneg _,?_⟩
  · have hs := (hh.mul hh.conjugate le_rfl h.aperture).weaken le_rfl le_rfl h.aperture hr
    simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using hs
  · have hz : G y = 0 := prod_eq_zero hy (hf y hy).2.1
    simp [hz]
  have hg : exp (-(3*expense M S)) ≤ ‖G x‖ := by
    unfold G
    rw [norm_prod]
    refine le_trans ?_ (prod_le_prod₀ (s := V)
      (f := fun _ => exp (-(3*(M*S^131)))) (fun _ _ => (exp_pos _).le)
      (fun y hy => (hf y hy).2.2))
    rw [prod_const,← exp_nat_mul,expense,exp_le_exp]
    have hu : (V.card:ℝ) ≤ M := by exact_mod_cast (show V.card ≤ M by omega)
    linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans h.one_scale)]
  rw [show -(6*expense M S) = -(3*expense M S) + -(3*expense M S) by ring,exp_add,← sq]
  exact pow_le_pow_left₀ (exp_pos _).le hg 2

end

end TruthMines.Results.PopulationTrace
