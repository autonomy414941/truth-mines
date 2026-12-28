module

public import TruthMines.Results.SquarefulTriples.FiberError

/-!
# Product heights of labels

The three unconstrained coordinates already have a convergent
Dirichlet series in the half-plane of real part greater than one.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

variable {ε : ℝ}

lemma label_series (hε : 0 < ε) :
    Summable fun f : Form => 1 / (f.weight : ℝ)^(1+ε) := by
  let g (n : ℕ) := 1/(n:ℝ)^(1+ε)
  have hg : Summable g := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hn : 0 ≤ g := by intro n; change 0 ≤ g n; unfold g; positivity
  have hh := hg.mul_of_nonneg (hg.mul_of_nonneg hg hn hn) hn (fun _ => mul_nonneg (hn _) (hn _))
  have hi : Function.Injective (fun f : Form => (f.a,f.b,f.c)) := by
    intro f m he
    simp only [Prod.mk.injEq] at he
    exact Form.ext he.1 he.2.1 he.2.2
  refine (hh.comp_injective hi).congr fun f => ?_
  simp only [Function.comp_apply, TruthMines.Core.NumberTheory.Campana.Form.weight, g, Nat.cast_mul]
  rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity)]
  simp [mul_comm,mul_assoc]

lemma label_count (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D → ∀ S : Finset Form, (∀ f ∈ S, (f.weight:ℝ) ≤ D) →
      (#S : ℝ) ≤ C * D^(1+ε) := by
  let g (f : Form) := 1 / (f.weight : ℝ)^(1+ε)
  have hs : Summable g := label_series hε
  have hn (f : Form) : 0 ≤ g f := by unfold g; positivity
  have ht : 0 ≤ ∑' f, g f := tsum_nonneg hn
  refine ⟨(∑' f, g f)+1,by positivity,?_⟩
  intro D hD S hh
  have hd := zero_lt_one.trans_le hD
  calc
    _ = ∑ _f ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ f ∈ S, g f * D^(1+ε) := by
      refine sum_le_sum fun f hf => ?_
      unfold g
      have := f.weight_pos
      rw [one_div,le_inv_mul_iff₀ (by positivity),mul_one]
      exact rpow_le_rpow (by positivity) (hh f hf) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((hs.sum_le_tsum _ (fun f _ => hn f)).trans
        (le_add_of_nonneg_right zero_le_one)) (by positivity)

end SquarefulTriples
