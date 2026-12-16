import TruthMines.SharpBias.Moments

/-! From all binomial moments to the sharp count of zero contractions. -/

namespace TruthMines.SharpBias
open Finset Module
noncomputable section

variable {F I J O : Type} [Field F] [Fintype I] [Fintype J]

/-- Number of rational points on the zero variety of a trilinear tensor. -/
def zeroCount (T : O → I → J → F) : ℕ :=
  Nat.card {p : (I → F) × (J → F) // ∀ o, pair (T o) p.1 p.2 = 0}

private def kernelEquiv (T : O → I → J → F) :
    {p : (I → F) × (J → F) // ∀ o, pair (T o) p.1 p.2 = 0} ≃
      Σ x : I → F, ↥(LinearMap.ker (contraction T x).mulVecLin) where
  toFun p := ⟨p.val.1,p.val.2, by
    apply LinearMap.mem_ker.mpr
    funext o
    rw [Matrix.mulVecLin_apply, contraction_apply]
    exact p.property o⟩
  invFun v := ⟨(v.1,v.2.val), fun o => by
    dsimp
    rw [← contraction_apply]
    exact congrFun (LinearMap.mem_ker.mp v.2.property) o⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype F] [DecidableEq I] [Fintype O]

omit [Fintype O] in
theorem count_sum (T : O → I → J → F) :
    zeroCount T = ∑ x : I → F, Fintype.card F ^
      (Fintype.card J - (contraction T x).rank) := by
  classical
  unfold zeroCount
  rw [Nat.card_congr (kernelEquiv T), Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply sum_congr rfl
  intro x _
  rw [Module.card_eq_pow_finrank (K := F)]
  have he := (contraction T x).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at he
  rw [← he, Matrix.rank, Nat.add_sub_cancel_left]

private theorem binomial (q d r : ℕ) (hq : 0 < q) (hd : d ≤ r) :
    q ^ d = ∑ k ∈ range (r+1), (q-1)^k * d.choose k := by
  have he := add_pow (q-1) 1 d
  rw [Nat.sub_add_cancel hq] at he
  simp only [one_pow, Nat.cast_id, mul_one] at he
  rw [he]
  refine sum_subset (range_mono (Nat.succ_le_succ hd)) ?_
  intro k _ hk
  rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), mul_zero]

private theorem evaluate (q n r : ℕ) (hn : r ≤ n) :
    ∑ k ∈ range (r+1), (q-1)^k * (q^(n-k) * r.choose k) =
      q^(n-r) * (2*q-1)^r := by
  rw [show 2*q-1 = (q-1)+q by omega, add_pow, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [show n-k = (n-r)+(r-k) by omega, pow_add, Nat.cast_id]
  ring

/-- Sharp form of the bias bound, with no division or rounding. -/
theorem count_le {T : O → I → J → F} {r : ℕ} (h : GeomAtLeast T r) :
    zeroCount T ≤ Fintype.card F ^ (Fintype.card I - r + (Fintype.card J - r)) *
      (2 * Fintype.card F - 1)^r := by
  let q := Fintype.card F
  let d := fun x => r - (contraction T x).rank
  have hq : 0 < q := Fintype.card_pos
  obtain ⟨hi,hj⟩ := h.sides
  have he : ∑ x, q ^ d x ≤ q ^ (Fintype.card I - r) * (2*q-1)^r := by
    simp_rw [fun x => binomial q (d x) r hq (Nat.sub_le ..)]
    rw [sum_comm, ← evaluate _ _ _ hi]
    apply sum_le_sum
    intro k hk
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (moment h (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [count_sum]
  calc
    _ ≤ ∑ x, q ^ d x * q ^ (Fintype.card J - r) := by
      apply sum_le_sum
      intro x _
      rw [← pow_add]
      apply Nat.pow_le_pow_right hq
      unfold d
      omega
    _ ≤ _ := by
      rw [← Finset.sum_mul, pow_add, mul_right_comm (Fintype.card F ^ (Fintype.card I - r))]
      exact Nat.mul_le_mul_right _ he

end
end TruthMines.SharpBias
