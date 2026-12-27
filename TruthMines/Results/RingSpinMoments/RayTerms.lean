module

public import TruthMines.Results.RingSpinMoments.Rays
public import TruthMines.Results.RingSpinMoments.NullSeries

/-! Removing commutators from the radial tests, one coefficient at a time. -/
@[expose] public noncomputable section
open Matrix PowerSeries
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def term (n : Vec) (k : ℕ) : MatFn →ₗ[ℂ] Mat :=
  ((coeff k).comp (jet n).toLinearMap).mapMatrix

lemma term_apply (n : Vec) (k : ℕ) (M : MatFn) (i j : Axis) :
    term n k M i j = coeff k (jet n (M i j)) := rfl

lemma term_zero (n : Vec) (M : MatFn) : term n 0 M = atPoint 0 M := by
  apply Matrix.ext
  intro i j
  rw [term_apply, coeff_zero_eq_constantCoeff, constant_jet]
  rfl

lemma term_mul (n : Vec) (k : ℕ) (M N : MatFn) :
    term n k (M * N) = ∑ p ∈ Finset.antidiagonal k, term n p.1 M * term n p.2 N := by
  apply Matrix.ext
  intro i j
  simp only [term_apply, Matrix.sum_apply, Matrix.mul_apply, map_sum, map_mul, coeff_mul]
  rw [Finset.sum_comm]

lemma term_mul_mem {n v : Vec} {k : ℕ} {M N : MatFn}
    (h : ∀ j ≤ k, term n j M ∈ stab v) (h' : ∀ j ≤ k, term n j N ∈ stab v) :
    term n k (M*N) ∈ stab v := by
  rw [term_mul]
  refine (stab v).sum_mem fun p hp => ?_
  have e := Finset.mem_antidiagonal.mp hp
  exact (stab v).mul_mem (h _ (e ▸ Nat.le_add_right _ _)) (h' _ (e ▸ Nat.le_add_left _ _))

lemma term_dir (n : Vec) (k : ℕ) (M : MatFn) :
    term n k ((dir n).toLinearMap.mapMatrix M) = ((k : ℂ)+1) • term n (k+1) M := by
  apply Matrix.ext
  intro i j
  change coeff k (jet n (dir n (M i j))) = ((k : ℂ)+1) * coeff (k+1) (jet n (M i j))
  rw [jet_dir, coeff_derivative, mul_comm]

lemma term_ray (A : Potential) (n : Vec) (k : ℕ) (M : MatFn) :
    term n k (ray A n M) = ((k : ℂ)+1) • term n (k+1) M +
      term n k (M * along A n) - term n k (along A n * M) := by
  change term n k ((dir n).toLinearMap.mapMatrix M + M * along A n - along A n * M) = _
  rw [map_sub, map_add, term_dir]

lemma RayTest.ordinary {A : Potential} {n v : Vec} {M : MatFn}
    (h : RayTest A n v M) (k : ℕ)
    (hA : ∀ j < k, term n j (along A n) ∈ stab v) : term n k M ∈ stab v := by
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    cases k with
    | zero => rw [term_zero]; exact h 0
    | succ k =>
      have hM (j : ℕ) (hj : j ≤ k) := ih j (Nat.lt_succ_of_le hj) h
        (fun i hi => hA i (by omega))
      have hB (j : ℕ) (hj : j ≤ k) := hA j (Nat.lt_succ_of_le hj)
      have ht := ih k k.lt_succ_self h.next (fun i hi => hA i (by omega))
      rw [term_ray] at ht
      have hc := (stab v).sub_mem
        ((stab v).add_mem ht (term_mul_mem hB hM)) (term_mul_mem hM hB)
      rw [sub_add_cancel, add_sub_cancel_right] at hc
      exact stab_of_smul (by exact_mod_cast Nat.succ_ne_zero k) hc

/-- When the undifferentiated field vanishes, the last unknown
connection coefficient always has zero multiplier. -/
lemma RayTest.one_more {A : Potential} {n v : Vec} {M : MatFn}
    (h : RayTest A n v M) (h₀ : atPoint 0 M = 0) {k : ℕ}
    (hA : ∀ j < k, term n j (along A n) ∈ stab v) : term n (k+1) M ∈ stab v := by
  have ht := h.next.ordinary k hA
  rw [term_ray] at ht
  have hM (j : ℕ) (hj : j ≤ k) := h.ordinary j (fun i hi => hA i (by omega))
  have hL : term n k (M * along A n) ∈ stab v := by
    rw [term_mul]
    refine (stab v).sum_mem fun p hp => ?_
    have e := Finset.mem_antidiagonal.mp hp
    by_cases he : p.1 = 0
    · simp [he,term_zero,h₀]
    · exact (stab v).mul_mem (hM _ (by omega)) (hA _ (by omega))
  have hR : term n k (along A n * M) ∈ stab v := by
    rw [term_mul]
    refine (stab v).sum_mem fun p hp => ?_
    have e := Finset.mem_antidiagonal.mp hp
    by_cases he : p.2 = 0
    · simp [he,term_zero,h₀]
    · exact (stab v).mul_mem (hA _ (by omega)) (hM _ (by omega))
  have hc := (stab v).sub_mem ((stab v).add_mem ht hR) hL
  rw [sub_add_cancel, add_sub_cancel_right] at hc
  exact stab_of_smul (by exact_mod_cast Nat.succ_ne_zero k) hc

end Kelvin

end TruthMines.Results.RingSpinMoments
