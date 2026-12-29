module

public import TruthMines.Results.SignedTensorDegree.Statement

/-! Signed counts, cancelling pairs and the least common number of slots. -/

public section

namespace TruthMines.Results.SignedTensorDegree

open Finset

variable {ι σ H : Type*} [Fintype ι]

theorem fits_iff (n : ℕ) (c : ι → ℤ) (k : ℕ) :
    Fits n c k ↔ n + mass c ≤ k ∧ k % 2 = (n + mass c) % 2 := by
  constructor
  · rintro ⟨p, q, r, hc, rfl⟩
    have ht : ∑ i, (p i + q i) = mass c + 2 * ∑ i, min (p i) (q i) := by
      rw [mass, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← hc i]
      omega
    rw [ht]
    omega
  · rintro ⟨hk, he⟩
    refine ⟨fun i => (c i).toNat, fun i => (-c i).toNat, (k - (n + mass c))/2,
      fun i => ?_, ?_⟩
    · change ((c i).toNat : ℤ) - ((-c i).toNat : ℤ) = c i
      omega
    · have ht : (∑ i, ((c i).toNat + (-c i).toNat)) = mass c := by
        refine sum_congr rfl fun i _ => ?_
        omega
      rw [ht]
      omega

theorem optimal [Fintype σ] [Nonempty σ] (n : σ → ℕ) (c : σ → ι → ℤ)
    (hp : ∀ s t, (n s + mass (c s)) % 2 = (n t + mass (c t)) % 2) :
    IsLeast {k | ∀ s, Fits (n s) (c s) k}
      (univ.sup' univ_nonempty fun s => n s + mass (c s)) := by
  obtain ⟨t, _, ht⟩ := exists_mem_eq_sup' univ_nonempty (fun s => n s + mass (c s))
  constructor
  · intro s
    rw [fits_iff]
    exact ⟨le_sup' (fun u => n u + mass (c u)) (mem_univ s), by rw [ht, hp t s]⟩
  · intro k hk
    rw [ht]
    exact ((fits_iff _ _ _).mp (hk t)).1

end TruthMines.Results.SignedTensorDegree
