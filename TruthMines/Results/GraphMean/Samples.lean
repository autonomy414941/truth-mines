module

public import TruthMines.Results.GraphMean.Statement
public import TruthMines.Results.GraphMean.Cost

/-!
# Sampling the padded adjacency table
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

open scoped Classical

lemma read_bounded (a : ℕ × ℕ) : bounded (read a) := by
  intro u
  unfold read
  rw [abs_of_nonneg (bit_bounds _).1]
  exact (bit_bounds _).2

lemma read_mean (p : Parameter) (G : Graph n) (i j : ℕ) :
    (observation p G).E (read (i,j)) = mean p G i j := by
  rw [observation,eval_push,mean]
  apply econgr
  intro x _
  have hh : entry G x i j = 0 ∨ entry G x i j = 1 := by
    unfold entry
    split
    · simp [bit,adjacency]
    exact Or.inl rfl
  rcases hh with hh|hh <;> simp [read,hh,bit]

lemma empirical_le (p : Parameter) (G : Graph n) {u : List Observation} (hm : 0 < m)
    (hu : ∀ a ∈ range n ×ˢ range n,
      |total (read a) u - m * (observation p G).E (read a)| < δ*m) :
    distance n (empirical m u) (mean p G) ≤ (n:ℝ)^2*δ := by
  trans ∑ _ ∈ range n, ∑ _ ∈ range n, δ
  · refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have he := hu (i,j) (mem_product.mpr ⟨hi,hj⟩)
    rw [read_mean] at he
    rw [empirical,div_sub' (by positivity : (m:ℝ) ≠ 0),abs_div,
      abs_of_pos (by positivity : 0 < (m:ℝ)),div_le_iff₀ (by positivity)]
    simpa [mul_comm] using he.le
  simp only [sum_const,nsmul_eq_mul,card_range,sq,mul_assoc,le_refl]

lemma sample_error {D : Table → Graph n} (hd : Recovers p n t D) (G : Graph n)
    (hm : 0 < m) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2) (hb : (n:ℝ)^2*δ ≤ 1/(t:ℝ)) :
    prob (sample (observation p G) m) (fun u => D (empirical m u) ≠ G) ≤
      (n:ℝ)^2*(2*exp (-(δ^2)*m/8)) := by
  have hh := prob_union (sample (observation p G) m) (range n ×ˢ range n)
    (fun a u => δ*m ≤ |total (read a) u - m * (observation p G).E (read a)|)
    (fun a _ => sample_tail _ (read_bounded a) hδ hδ' m)
  rw [card_product,card_range,Nat.cast_mul,← sq] at hh
  refine (prob_mono ?_).trans hh
  intro u _ hn
  by_contra! hu
  exact hn (hd G _ ((empirical_le p G hm hu).trans hb))

end

end TruthMines.Results.GraphMean
