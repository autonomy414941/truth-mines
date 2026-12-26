module

public import TruthMines.Results.CliqueFreeFractional.Sampling

/-!
# Recovering explicit fractional coloring weights from the marginals
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type*}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}

namespace Law

variable {α : Type*} {P : α → Prop} (L : Law P)

def weight (i : α) : ℝ := L.E (fun x => if x = i then 1 else 0)

theorem weight_nn (i : α) : 0 ≤ L.weight i := by
  apply L.nn
  intro _ _
  split <;> norm_num

theorem weight_zero {i : α} (h : ¬P i) : L.weight i = 0 := by
  refine Eq.trans (L.congr (g := fun _ => 0) ?_) (L.const _)
  intro x hx
  exact ite_eq_right (fun (e : x = i) => h (e ▸ hx))

variable [Fintype α]

theorem expand (f : α → ℝ) : ∑ i, f i * L.weight i = L.E f := by
  simp only [weight, ← L.mul, ← L.sum]
  apply L.congr
  intro x _
  simp [mul_ite]

theorem total : ∑ i, L.weight i = 1 := by
  simpa only [one_mul, L.const] using L.expand (fun _ => 1)

end Law

/-- Convert inclusion probability at least 1/M to ordinary fractional
coloring weights of total mass M. -/
theorem Achieves.weights [Fintype V] {M : ℝ} (h : Achieves G univ (fun _ => p))
    (hm : 0 ≤ M) (hp : 1 ≤ M*p) :
    ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧ (∀ I : Finset V, ¬ G.IsIndepSet I → w I = 0) ∧
      (∀ y : V, 1 ≤ ∑ I : Finset V with y ∈ I, w I) ∧ ∑ I, w I ≤ M := by
  obtain ⟨L,ok⟩ := h
  refine ⟨fun I => M * L.weight I, fun _ => mul_nonneg hm (L.weight_nn _),?_,?_,?_⟩
  · intro I bad
    change M * L.weight I = 0
    rw [L.weight_zero (fun e => bad e.2),mul_zero]
  · intro y
    have eq : ∑ I : Finset V with y ∈ I, L.weight I = L.E (hit y) := by
      simpa only [hit,ite_mul,one_mul,zero_mul,sum_filter]
        using L.expand (hit y)
    rw [← mul_sum,eq]
    exact hp.trans (mul_le_mul_of_nonneg_left (ok y (mem_univ _)) hm)
  rw [← mul_sum,L.total,mul_one]

end TruthMines.Results.CliqueFreeFractional
