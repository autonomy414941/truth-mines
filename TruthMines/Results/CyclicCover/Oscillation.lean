module

public import TruthMines.Results.CyclicCover.Family

/-! No ordinary limit along all extension degrees. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Module Filter
open scoped Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {s n L : ℕ}

/-- The degree at index m is m+1, independently of the models chosen for
the extension fields. -/
theorem Bounds.no_limit {T : Output s n L → (Fin s → Input L) → F} (h : Bounds T)
    (hL : 0 < L) (hg : low n L < high s L)
    (E : ℕ → Type) [∀ m, Field (E m)] [∀ m, Fintype (E m)] [∀ m, Algebra F (E m)]
    (hm : ∀ m, finrank F (E m) = m+1) (a : ℝ) :
    ¬ Tendsto (fun m => analyticRank (extend (E m) T)) atTop (𝓝 a) := by
  intro hc
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hc ((high s L - low n L)/2) (by linarith)
  let m := L*(N+1)
  have hl : N+1 ≤ m := Nat.le_mul_of_pos_left _ hL
  have hh := h.nonsplit (E m) (by
    rw [hm,add_comm]
    exact (Nat.coprime_add_mul_left_right L 1 (N+1)).mpr (Nat.coprime_one_right L))
  have hs := h.split (E (m-1)) (by
    rw [hm,Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact dvd_mul_right _ _)
  have h₁ := hN m (by omega)
  have h₂ := hN (m-1) (by omega)
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  linarith only [hh,hs,h₁.2,h₂.1]

/-- Every tensor order at least four over every finite field admits a
counterexample to the ordinary-limit assertion of Chen and Ye, Theorem 4.3. -/
theorem oscillation_proof (F : Type) [Field F] [Fintype F] (hs : 3 ≤ s) (hn : 5 ≤ n) :
    ∃ T : Output s n (s*n) → (Fin s → Input (s*n)) → F, Bounds T ∧
      ∀ (E : ℕ → Type) [∀ m, Field (E m)] [∀ m, Fintype (E m)] [∀ m, Algebra F (E m)],
        (∀ m, finrank F (E m) = m+1) → ∀ a : ℝ,
          ¬ Tendsto (fun m => analyticRank (extend (E m) T)) atTop (𝓝 a) := by
  obtain ⟨T,h⟩ := family_proof F (rfl : s*n = s*n) (by omega) (by omega)
  exact ⟨T,h,fun E _ _ _ => h.no_limit (by positivity) (gap rfl hs hn) E⟩

end
end TruthMines.Results.CyclicCover
