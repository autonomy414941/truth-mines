module

public import TruthMines.VariableTrace.Budget

/-!
# Generalized trace reconstruction with few nondeterministic coordinates

Rivkin, Valiant and Valiant (arXiv:2412.00674, Section 1.1) ask what happens to
their lower bound for strings of probabilities if at most k sites are random.
This is a sample bound, uniform in k and accuracy for each fixed deletion probability.
-/

@[expose] public section

namespace TruthMines.VariableTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace PopulationTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

open Filter

/-- Uniform recovery when all but k source probabilities are zero or one, with no
information supplied about which sites they are. The same decoder also handles
arbitrary dependencies among the random coordinates. -/
theorem generalized_trace_reconstruction (p : Parameter) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (m : ℕ) (D : List Bits → Population n),
        0 < m ∧ (m:ℝ) ≤ exp (420*((log n)^131 + (k:ℝ)^2*log n))/ε^2 ∧
        (∀ P : Population n, Few P k →
          prob (sample (channel p P) m) (fun u =>
            ε < tv P (D u) ∨ ε < error n (marginal P) (marginal (D u))) ≤ exp (-(n:ℝ))) ∧
        ∀ s : Parameters, (randomSites n (values s)).card ≤ k →
          prob (sample (channel p (independent n s)) m)
            (fun u => ε < error n (values s) (marginal (D u))) ≤ exp (-(n:ℝ)) := by
  filter_upwards [horizon_eventually p] with n hn
  obtain ⟨R,h⟩ := hn
  intro k ε hε hε'
  obtain ⟨m,hm,hm',ht⟩ := Cost.samples h k hε hε'
  obtain ⟨F,hF⟩ := tests_exist h k
  let δ := ε*exp (-(5*cost (log n) k))
  let D := estimate p n k m F δ
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 2 :=
    (mul_le_of_le_one_right hε.le (exp_le_one_iff.mpr (by
      linarith [(Cost.floors h k).1,h.pos]))).trans (by linarith)
  have he (P : Population n) (hp : Few P k) :
      prob (sample (channel p P) m) (fun u =>
        ε < tv P (D u) ∨ ε < error n (marginal P) (marginal (D u))) ≤ exp (-(n:ℝ)) := by
    refine (prob_mono ?_).trans ((estimate_risk hF hm hδ hδ' hp).trans ht)
    intro u _ hu
    by_contra! hsmall
    have hh : 2*n*tv P (D u) ≤ ε :=
      (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans (Cost.accuracy h k hε.le)
    rcases hu with hu|hu
    · have htv : 0 ≤ tv P (D u) := by unfold tv; positivity
      exact hu.not_ge ((le_mul_of_one_le_left htv (by linarith [(good_grid h).one])).trans hh)
    exact hu.not_ge ((error_le _ _).trans hh)
  refine ⟨m,D,hm,hm',he,fun s hs => ?_⟩
  refine (prob_mono ?_).trans (he _ (independent_few s hs))
  intro u _ hu
  right
  have hh : error n (marginal (independent n s)) (marginal (D u)) =
      error n (values s) (marginal (D u)) := by
    apply sum_congr rfl
    intro i hi
    rw [independent_marginal s (mem_range.mp hi)]
  rwa [hh]

end

end TruthMines.VariableTrace
