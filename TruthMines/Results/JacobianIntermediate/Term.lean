module

public import TruthMines.Results.JacobianIntermediate.Weight

/-!
# A single dominating term in a binary form
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {R : Type*} [CommRing R] [IsDomain R] {d i k : ℕ}

def binary (c : ℕ → R) (d : ℕ) (x y : R) : R :=
  ∑ i ∈ Finset.range (d+1), c i*x^i*y^(d-i)

def score (d i : ℕ) (u v : ℤ) : ℤ := ↑i*u+↑(d-i:ℕ)*v

theorem score_eq (hi : i≤d) (u v : ℤ) : score d i u v = ↑d*v+↑i*(u-v) := by
  rw [score,Nat.cast_sub hi]
  ring

theorem score_diff (hi : i≤d) (hk : k≤d) (u v : ℤ) :
    score d k u v - score d i u v = (↑k-↑i)*(u-v) := by
  rw [score_eq hi,score_eq hk]
  ring

theorem score_up {u v : ℤ} (h : v<u) (hi : i<k) (hk : k≤d) :
    score d i u v < score d k u v := by
  rw [← sub_pos,score_diff (hi.le.trans hk) hk]
  exact mul_pos (sub_pos.mpr (by exact_mod_cast hi)) (sub_pos.mpr h)

theorem score_down {u v : ℤ} (h : u<v) (hi : i<k) (hk : k≤d) :
    score d k u v < score d i u v := by
  rw [← sub_neg,score_diff (hi.le.trans hk) hk]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (by exact_mod_cast hi)) (sub_neg.mpr h)

theorem WeightFn.dominant (W : WeightFn R) {x y : R} {c : ℕ → R}
    (hx : x≠0) (hy : y≠0) (hk : k≤d) (hn : c k≠0)
    (hc : ∀ i ≤ d, c i≠0 → W.val (c i)=0)
    (hh : ∀ i ≤ d, c i≠0 → i≠k →
      score d i (W.val x) (W.val y)<score d k (W.val x) (W.val y)) :
    binary c d x y≠0 ∧ W.val (binary c d x y)=score d k (W.val x) (W.val y) := by
  have ht (i : ℕ) (hi : i≤d) (he : c i≠0) :
      W.val (c i*x^i*y^(d-i))=score d i (W.val x) (W.val y) := by
    rw [W.mul (mul_ne_zero he (pow_ne_zero _ hx)) (pow_ne_zero _ hy),
      W.mul he (pow_ne_zero _ hx),hc i hi he,zero_add,W.pow hx,W.pow hy,score]
  rw [← ht k hk hn,binary]
  refine W.sum_eq (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    (mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hx)) (pow_ne_zero _ hy)) ?_
  intro i hi he ht'
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hne := left_ne_zero_of_mul (left_ne_zero_of_mul ht')
  rw [ht i hi' hne,ht k hk hn]
  exact hh i hi' hne he

theorem extremes {S : Type*} [Zero S] {A : ℕ → S} (hn : ∃ i ≤ d, A i≠0) :
    ∃ j k, j≤d ∧ k≤d ∧ A j≠0 ∧ A k≠0 ∧ (∀ i ≤ d, A i≠0 → j ≤ i ∧ i≤k) := by
  classical
  let s := (Finset.range (d+1)).filter fun i => A i≠0
  have hs (i : ℕ) : i∈s ↔ i≤d ∧ A i≠0 := by
    simp only [s,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  obtain ⟨i,hi,he⟩ := hn
  have hne : s.Nonempty := ⟨i,(hs i).mpr ⟨hi,he⟩⟩
  obtain ⟨hj,ha⟩ := (hs _).mp (s.min'_mem hne)
  obtain ⟨hk,hb⟩ := (hs _).mp (s.max'_mem hne)
  exact ⟨_,_,hj,hk,ha,hb,fun i hi he =>
    ⟨s.min'_le i ((hs i).mpr ⟨hi,he⟩),s.le_max' i ((hs i).mpr ⟨hi,he⟩)⟩⟩

end
end TruthMines.JacobianIntermediate
