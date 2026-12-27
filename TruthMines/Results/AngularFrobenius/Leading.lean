module

public import TruthMines.Results.AngularFrobenius.Reduction

/-! # Leading polynomials including identically singular fibers -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open Finset Module Polynomial

namespace Elim

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {d b : ℕ} {x u z : A} {y : Fin b → A} {q m : ℕ}

def HasLead (x z : A) (m q : ℕ) (P : ℂ[X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ m ∧ ∀ n ≤ q+1, aeval x P * z^n ∈ lower x z m q

theorem leading (w : Fin d → ℕ × ℕ) (hw : Function.Injective w)
    (hm : ∀ i, (w i).1 ≤ m) (hq : ∀ i, (w i).2 ≤ q)
    (c : Fin d → ℂ) (hc : c ≠ 0)
    (h : ∑ i, c i • (x^(w i).1 * z^(w i).2) = 0) :
    ∃ P, HasLead x z m q P := by
  classical
  let S := univ.filter (fun i => c i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hs
    apply hc
    funext i
    exact by_contra fun e => hs ⟨i, mem_filter.mpr ⟨mem_univ _, e⟩⟩
  obtain ⟨l, hl, hmax⟩ := S.exists_max_image (fun i => (w i).2) hS
  let T := univ.filter (fun i => (w i).2 = (w l).2)
  let P := ∑ i ∈ T, C (c i) * X ^ (w i).1
  refine ⟨P, ?_, natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_C_mul_X_pow_le ..).trans (hm i)), ?_⟩
  · have e : P.coeff (w l).1 = c l := by
      unfold P
      rw [finsetSum_coeff, sum_eq_single_of_mem l
        (show l ∈ T from mem_filter.mpr ⟨mem_univ _, rfl⟩)]
      · simp
      · intro i hi hil
        rw [coeff_C_mul_X_pow, ite_eq_right]
        exact fun he => hil (hw (Prod.ext he.symm (mem_filter.mp hi).2))
    intro hp
    exact (mem_filter.mp hl).2 (by rw [← e, hp, coeff_zero])
  intro n hn
  have hP : aeval x P = ∑ i ∈ T, c i • (x^(w i).1) := by
    simp only [P, map_sum, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def]
  rw [hP, Finset.sum_mul]
  by_cases hn' : n ≤ q
  · apply Submodule.sum_mem
    intro i _
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (lower_mem (hm i) hn')
  have ht := hq l
  let r := n - (w l).2
  rw [← sub_zero (∑ i ∈ T, _), ← zero_mul (z^r), ← h, Finset.sum_mul,
    sum_filter, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  split_ifs with hi
  · rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, ← pow_add, hi,
      show (w l).2 + r = n by unfold r; omega, sub_self]
    exact Submodule.zero_mem _
  by_cases hci : c i = 0
  · simp [hci]
  have hle : (w i).2 ≤ (w l).2 := hmax i (mem_filter.mpr ⟨mem_univ _, hci⟩)
  rw [zero_sub, smul_mul_assoc, mul_assoc, ← pow_add]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _
    (lower_mem (hm i) (by unfold r; omega)))

theorem HasLead.steps {l : Fin b} {P : ℂ[X]} (h : HasLead x (y l) m q P) (u : A) :
    Step x u y q m (aeval x P) ∧ Step x u y q m (aeval x P * y l) := by
  refine ⟨multiplier l _ (fun n hn => h.2.2 n (by omega)), multiplier l _ ?_⟩
  intro n hn
  rw [mul_assoc, ← pow_succ']
  exact h.2.2 _ (by omega)

end Elim

end TruthMines.Results.AngularFrobenius
