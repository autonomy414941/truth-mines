module

public import TruthMines.Results.PartitionSubrank.Patterns
public import Mathlib.Algebra.Ring.GeomSum
public import TruthMines.Core.NumberTheory.Transcendence.Shared.LinearNormalization

/-!
Normalize the pivot coefficient to 1 through order n by a finite
geometric series. This keeps the pivot column out of every partition sum.
-/

@[expose] public section

open Finset MvPolynomial
open TruthMines.Core.Algebra.PartitionRank
open TruthMines.Core.NumberTheory.Transcendence.Shared.LinearNormalization (exists_base_nonzero)

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {J A K V ι ο : Type} [Field K] {n : ℕ}

private theorem high (b : V → K) (Q : MvPolynomial V K) (hb : eval b Q = 0)
    (x : Fin n → V) (l : List (Fin n)) (k : ℕ) (hk : l.length < k) :
    eval b (diff x l (Q ^ k)) = 0 := by
  suffices hh : ∀ H, eval b (diff x l (Q ^ k * H)) = 0 by simpa using hh 1
  induction l generalizing k with
  | nil => simp [diff,hb,show k ≠ 0 by omega]
  | cons i l ih =>
    cases k with
    | zero => omega
    | succ k =>
      intro H
      have he : pderiv (x i) (Q ^ (k+1) * H) =
          Q ^ k * (((k+1 : ℕ) : MvPolynomial V K) * pderiv (x i) Q * H +
            Q * pderiv (x i) H) := by
        rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel,pow_succ]
        ring
      rw [diff,he]
      exact ih k (by simpa using hk) _

/-- Subtract the coefficient functions from their values at b. The
resulting functions vanish at b, and all their mixed derivatives through
order n vanish on the pivot column. -/
theorem center_relation [Infinite K] (c : J → MvPolynomial V K) (u : J) (hu : c u ≠ 0)
    (n : ℕ) : ∃ (b : V → K) (D : MvPolynomial V K),
      eval b (D * c u) = 1 ∧ ∀ (x : Fin n → V) (l : List (Fin n)), l.length ≤ n →
        eval b (diff x l (C (eval b (D * c u)) - D * c u)) = 0 := by
  obtain ⟨b,hb0⟩ := exists_base_nonzero K (E := K) hu
  have hb : eval b (c u) ≠ 0 := by simpa using hb0
  let a : MvPolynomial V K := C (eval b (c u))⁻¹
  let Q := 1 - a * c u
  have hQ : eval b Q = 0 := by simp [Q,a,inv_mul_cancel₀ hb]
  let D := (∑ i ∈ range (n+1), Q ^ i) * a
  have he : D * c u = 1 - Q ^ (n+1) := by
    unfold D
    rw [mul_assoc,show a * c u = 1 - Q by unfold Q; ring,geom_sum_mul_neg]
  have hD : eval b (D * c u) = 1 := by simp [he,hQ]
  refine ⟨b,D,hD,fun x l hl => ?_⟩
  rw [hD,map_one,he,sub_sub_cancel]
  exact high b Q hQ _ _ _ (by omega)

namespace Pattern

variable (L : Pattern n J A) [Fintype J] [Fintype ι]

theorem center_sum (T : Tensor n ι ο K) (c : J → MvPolynomial (A × ι) K)
    (hc : ∀ o, ∑ j, c j * L.column T j o = 0)
    (b : A × ι → K) (D : MvPolynomial (A × ι) K) (u : J) (hu : eval b (D * c u) = 1)
    (x : Fin n → ι) (o : ο) :
    T x o = ∑ j, eval b (diff (L.dirs u x) univ.toList
      ((C (eval b (D * c j)) - D * c j) * L.column T j o)) := by
  have he : ∑ j, (C (eval b (D * c j)) - D * c j) * L.column T j o =
      ∑ j, C (eval b (D * c j)) * L.column T j o := by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hc,mul_zero,sub_zero]
  rw [← map_sum,← diff_sum,he,diff_sum,sum_eq_single u]
  · rw [diff_factor _ _ _ _ (by simp),L.diagonal,hu,map_one,one_mul,eval_C]
  · intro j _ hj
    rw [diff_factor _ _ _ _ (by simp),L.off T u j x o (Ne.symm hj), mul_zero]
  · simp

end Pattern
end
end TruthMines.Results.PartitionSubrank
