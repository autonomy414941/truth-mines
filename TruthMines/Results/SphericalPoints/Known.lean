module

public import TruthMines.Results.SphericalPoints.Change

/-!
# Coefficients through a specified order in a subring
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R]

def Known (T : Subring R) (n : ℕ) (f : R[X]) : Prop :=
  ∀ i ≤ n, f.coeff i ∈ T

namespace Known

variable {T : Subring R} {n k : ℕ} {f g : R[X]}

lemma mono (h : Known T n f) (hk : k ≤ n) : Known T k f :=
  fun i hi => h i (hi.trans hk)

lemma const {c : R} (hc : c ∈ T) : Known T n (C c) := by
  intro i _
  rw [coeff_C]
  split <;> simp [hc]

lemma nat (c : ℕ) : Known T n (c : R[X]) := by
  rw [← map_natCast (C : R →+* R[X])]
  exact const (by simp)

lemma sub (hf : Known T n f) (hg : Known T n g) : Known T n (f-g) := by
  intro i hi
  rw [coeff_sub]
  exact T.sub_mem (hf i hi) (hg i hi)

lemma mul (hf : Known T n f) (hg : Known T n g) : Known T n (f*g) := by
  intro i hi
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b)]
  refine T.sum_mem fun j hj => ?_
  have := mem_range.mp hj
  exact T.mul_mem (hf _ (by omega)) (hg _ (by omega))

lemma pow (hf : Known T n f) (d : ℕ) : Known T n (f^d) := by
  induction d with
  | zero =>
    rw [pow_zero]
    simpa using (nat (T := T) (n := n) 1)
  | succ d ih =>
    rw [pow_succ]
    exact ih.mul hf

lemma diff (hf : Known T (n+1) f) : Known T n (derivative f) := by
  intro i hi
  rw [coeff_derivative]
  exact T.mul_mem (hf _ (by omega)) (T.add_mem (by simp) T.one_mem)

lemma remainder (hf : Known T n f) (hg : ∀ i < n, g.coeff i ∈ T) :
    (f*g).coeff n - f.coeff 0 * g.coeff n ∈ T := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b), sum_range_succ',
    Nat.sub_zero, add_sub_cancel_right]
  refine T.sum_mem fun j hj => ?_
  have := mem_range.mp hj
  exact T.mul_mem (hf _ (by omega)) (hg _ (by omega))

lemma leading (hf : Known T n f) (hg : ∀ i < n, g.coeff i ∈ T)
    (h : (f*g).coeff n ∈ T) : f.coeff 0 * g.coeff n ∈ T := by
  simpa only [sub_sub_cancel] using T.sub_mem h (hf.remainder hg)

end Known

/-- The subring allows division by every positive integer. -/
def DividesNat (T : Subring R) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ {a : R}, (n : R)*a ∈ T → a ∈ T

end SphericalPoints
