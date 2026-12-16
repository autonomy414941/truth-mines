module

public import TruthMines.GraphMean.Budget

/-!
# Sharp mean-based complexity for ordered graph reconstruction

McGregor and Sengupta, ICALP 2022, Section 6, ask about mean-based
optimality in the ordered model. For arbitrary ordered graphs, Theorem 19
gives exp(O(√(n log n))) samples at fixed retention.

* The first differing row is evaluated on a cubic curve of fourth-order
  contact with the unit circle. A second arc argument and the inverse
  deletion map give the upper bound without the logarithm.
* Counting approximate Taylor data for a square of edge bits gives
  cancellation near 1. Three empty margins suppress other frequencies,
  including the one tracking the number of surviving vertices.

The lower bound concerns the cost of guaranteed accuracy on approximate
mean data (De, O'Donnell and Servedio, Definition 3.2). It leaves open
the sample complexity using all the information in the traces.
-/

@[expose] public section

namespace TruthMines.GraphMean

noncomputable section

open LargeAlphabetDeletion hiding prob
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

open Filter

/-- At each fixed deletion probability in (0,1), the cost of ordered
graph reconstruction from approximate means is exp(Θ(√n)). The upper
bound also counts samples, with error at most exp(-n) for each graph.
The hard pair is close even for the vector expanded by output size. -/
theorem mean_cost (p : Parameter) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∃ (t m : ℕ) (D : Table → Graph n), 0 < t ∧ t ≤ m ∧
        (m:ℝ) ≤ exp (C*√(n:ℝ)) ∧ Recovers p n t D ∧
        ∀ G, prob (sample (observation p G) m)
          (fun u => D (empirical m u) ≠ G) ≤ exp (-(n:ℝ))) ∧
      (∀ t : ℕ, 0 < t → (t:ℝ) ≤ exp (c*√(n:ℝ)) →
        ∀ D : Table → Graph n, ¬ Recovers p n t D) ∧
      ∃ G F : Graph n, G ≠ F ∧
        jointDistance n (byLength p G) (byLength p F) ≤ exp (-(c*√(n:ℝ))) := by
  have ha := attenuation_pos p
  have hb := exponent_pos p
  refine ⟨attenuation p/16,9+2*(exponent p+4),by positivity,by positivity,?_⟩
  filter_upwards [window_eventually 0,close_pair p] with n hn hc
  obtain ⟨s,h,_⟩ := hn
  refine ⟨upper_cost h p,?_,hc⟩
  obtain ⟨G,F,hne,hu⟩ := hc
  exact fun _ ht hT => impossible h.npos hne hu ht hT

end

end TruthMines.GraphMean
