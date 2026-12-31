module

public import TruthMines.Results.VariableTrace.Comparison

/-!
# A common estimator from independent traces
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

variable {P Q : Population n} {F : Index → Test} {v : List Bits}

/-- Membership in the model and agreement with every empirical test. -/
def Accepts (p : Parameter) (k m : ℕ) (F : Index → Test) (δ : ℝ)
    (v : List Bits) (P : Population n) :=
  Few P k ∧ ∀ a ∈ indices n k,
    |total (F a) v - m * (channel p P).E (F a)| < δ*m

open scoped Classical in
def estimate (p : Parameter) (n k m : ℕ) (F : Index → Test) (δ : ℝ) (v : List Bits) :
    Population n :=
  if h : ∃ P : Population n, Accepts p k m F δ v P then h.choose else default

lemma estimate_accepts (hp : Accepts p k m F δ v P) :
    Accepts p k m F δ v (estimate p n k m F δ v) := by
  have he : ∃ Q : Population n, Accepts p k m F δ v Q := ⟨P,hp⟩
  rw [estimate,dite_eq_left he]
  exact he.choose_spec

lemma accepted_close (h : Tests p n k S F) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hp : Accepts p k m F δ v P) (hq : Accepts p k m F δ v Q) :
    tv P Q ≤ (2:ℝ)^k * (exp (cost S k)*(2*δ)) := by
  refine total_comparison h hp.1 hq.1 (by positivity) fun a ha => ?_
  have h₁ := (abs_lt.mp (hp.2 a ha)).1
  have h₂ := (abs_lt.mp (hq.2 a ha)).2
  exact le_of_mul_le_mul_left (by linarith only [h₁,h₂]) (by positivity : 0 < (m:ℝ))

lemma estimate_risk (h : Tests p n k S F) (hm : 0 < m) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2)
    (hp : Few P k) :
    prob (sample (channel p P) m) (fun u =>
      (2:ℝ)^k * (exp (cost S k)*(2*δ)) < tv P (estimate p n k m F δ u)) ≤
        (8:ℝ)^n * (2*exp (-(δ^2)*m/8)) := by
  have hh := prob_union (sample (channel p P) m) (indices n k)
    (fun a u => δ*m ≤ |total (F a) u - m * (channel p P).E (F a)|)
    (fun a ha => sample_tail _ (h.bound a ha) hδ hδ' m)
  refine (prob_mono ?_).trans (hh.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast indices_card n k) (by positivity)))
  intro u _ hu
  by_contra! hgood
  have he : Accepts p k m F δ u P := ⟨hp,hgood⟩
  exact hu.not_ge (accepted_close h hm hδ he (estimate_accepts he))

end

end TruthMines.Results.VariableTrace
