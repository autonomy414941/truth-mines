module

public import TruthMines.PopulationTrace.Samples

/-!
# Sparse population recovery from deletion traces

This is a sample bound for the model of Narayanan, arXiv:2004.06828, Section 1.2.
Each independent trace uses a new draw from the unknown distribution of words.
The length threshold may depend on the deletion probability. No running time is claimed.
-/

@[expose] public section

namespace TruthMines.PopulationTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

open Filter

/-- Uniform recovery of sparse populations using joint probabilities involving only
the output length and O(ℓ log³ n) bits. Even a dense distribution consistent with
the same approximate measurements must be close in total variation. -/
theorem population_recovery (p : Parameter) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 0 < l → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (m k : ℕ) (δ : ℝ) (D : Table n k → Population n),
        0 < m ∧ (m:ℝ) ≤ exp (244*(l:ℝ)^2*(log n)^131)/ε^2 ∧
        (k:ℝ) ≤ 128002*l*(log n)^3 ∧ δ = ε*exp (-(80*(l:ℝ)^2*(log n)^131)) ∧
        Consistent p δ D ∧
        ∀ P : Population n, Sparse P l →
          (∀ (A : Table n k) (Q : Population n), Fits p P k δ A → Fits p Q k δ A →
            tv P Q ≤ ε) ∧
          prob (sample (channel p P) m) (fun u => ε < tv P (D (empirical n k m u))) ≤
            exp (-(n:ℝ)) := by
  filter_upwards [horizon_eventually p] with n hn
  obtain ⟨R,hr⟩ := hn
  intro l hl ε hε hε'
  have h : Plan p n R (l+l) (log n) := ⟨hr,by omega⟩
  let k := R*(l+l)
  let δ := ε*exp (-(20*expense (l+l) (log n)))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 2 := by
    have hh := Budget.scale_le h
    exact (mul_le_of_le_one_right hε.le (exp_le_one_iff.mpr (by linarith [h.pos]))).trans
      (by linarith)
  obtain ⟨m,hm,hm',ht⟩ := sample_budget h hε hε'
  obtain ⟨D,hd⟩ := consistent_exists p δ n k
  refine ⟨m,k,δ,D,hm,?_,?_,?_,hd,fun P hp => ?_⟩
  · convert hm' using 1
    unfold expense
    push_cast
    ring_nf
  · convert Budget.degree h using 1
    push_cast
    ring_nf
  · unfold δ expense
    push_cast
    ring_nf
  have hh (A : Table n k) (Q : Population n) (hf : Fits p P k δ A) (hg : Fits p Q k δ A) :
      tv P Q ≤ ε := (fits_close h hp le_rfl hδ hf hg).trans (Budget.accuracy h hε.le)
  refine ⟨hh,(prob_mono ?_).trans ((table_tail p P k hm hδ hδ').trans ht)⟩
  intro u _ hu hf
  exact hu.not_ge (hh _ _ hf (hd _ ⟨P,hf⟩))

end

end TruthMines.PopulationTrace
