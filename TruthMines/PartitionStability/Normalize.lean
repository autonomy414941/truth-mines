import TruthMines.PartitionStability.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
Normalize the localized identity by a p-th power. Every first derivative of
the multiplier vanishes, so all input derivatives land on the tensor.
-/

open Finset MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {V K ι ο A : Type} [Field K] [Fintype ι] [Fintype A] {n p : ℕ}

theorem normalize [CharP K p] (hp : 0 < p) (e : Fin n × ι → V) (he : Function.Injective e)
    (T : Tensor n ι ο K) (a : Fin n → ι → K) (R : A → MvPolynomial V K)
    (Q : MvPolynomial V K) (b : V → K) (hb : eval b Q ≠ 0)
    (h : ∀ o, Q * polynomial T (shift e a) o ∈ Ideal.span (Set.range R)) :
    ∃ H : ο → A → MvPolynomial V K, ∀ x o, T x o = ∑ k,
      eval b (diff (fun i => e (i,x i)) univ.toList (R k * H o k)) := by
  let D := C ((eval b Q ^ p)⁻¹) * Q ^ p
  have hd : eval b D = 1 := by simp [D, inv_mul_cancel₀ (pow_ne_zero p hb)]
  have hD (j : V) : pderiv j D = 0 := by
    simp [D]
  let J := Ideal.span (Set.range R)
  have hh (o) : D * polynomial T (shift e a) o ∈ J := by
    unfold D
    rw [show Q ^ p = Q ^ (p-1) * Q by rw [← pow_succ, Nat.sub_add_cancel hp],
      mul_assoc, mul_assoc]
    exact J.mul_mem_left _ (J.mul_mem_left _ (h o))
  choose H hH using fun o => (Submodule.mem_span_range_iff_exists_fun _).mp (hh o)
  refine ⟨H,fun x o => ?_⟩
  have heq : ∑ k, R k * H o k = D * polynomial T (shift e a) o := by
    rw [← hH o]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [← map_sum, ← diff_sum, heq, diff_factor _ _ _ _ (fun _ => hD _), recover he,
    map_mul,hd,one_mul,eval_C]

end
end TruthMines.PartitionStability
