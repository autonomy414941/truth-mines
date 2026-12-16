module

public import TruthMines.GraphMean.Separation
public import TruthMines.GraphMean.Torus

/-!
# Exact reconstruction from an approximate mean vector

We use the cost convention of De, O'Donnell and Servedio, Definition 3.2,
with the padded upper triangle as the mean vector. The proof of impossibility
uses the exact mean of another graph as the ambiguous input.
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

open scoped Classical

/-- Cost T in the approximate-mean model. A single decoder must work
on every table within ℓ¹ distance 1/T of the true mean. -/
def Recovers (p : Parameter) (n T : ℕ) (D : Table → Graph n) :=
  ∀ (G : Graph n) (A : Table), distance n A (mean p G) ≤ 1/(T:ℝ) → D A = G

lemma distance_triangle (n : ℕ) (A B C : Table) :
    distance n B C ≤ distance n A B + distance n A C := by
  simp only [distance,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [abs_sub_comm (A i j) (B i j)]
  exact abs_sub_le _ _ _

lemma decoder (h : Window n s) (p : Parameter) (ht : 3*exp (exponent p * √(n:ℝ)) ≤ t) :
    ∃ D : Table → Graph n, Recovers p n t D := by
  let fits (A : Table) (G : Graph n) := distance n A (mean p G) ≤ 1/(t:ℝ)
  let D (A : Table) := if he : ∃ G, fits A G then he.choose
    else (⟨fun _ _ => false,fun _ _ _ => rfl⟩ : Graph n)
  refine ⟨D,fun G A hA => ?_⟩
  have he : ∃ F, fits A F := ⟨G,hA⟩
  rw [show D A = he.choose from dite_eq_left he]
  by_contra hn
  have hh := (separation h hn p).trans ((distance_triangle n A _ _).trans
    (add_le_add he.choose_spec hA))
  have hp : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) ht
  rw [exp_neg,← one_div,← add_div,div_le_div_iff₀ (exp_pos _) hp] at hh
  linarith [exp_pos (exponent p * √(n:ℝ))]

lemma impossible (hn : 0 < n) (hne : G ≠ F)
    (hu : jointDistance n (byLength p G) (byLength p F) ≤ exp (-E))
    (ht : 0 < t) (hb : (t:ℝ) ≤ exp E) (D : Table → Graph n) : ¬ Recovers p n t D := by
  intro hd
  have he : D (mean p G) = G := hd G _ (by simp [distance])
  have hh : D (mean p G) = F := by
    apply hd
    refine (distance_le_joint hn p G F).trans (hu.trans ?_)
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) hb
  exact hne (he.symm.trans hh)

end

end TruthMines.GraphMean
