module

public import TruthMines.Results.SignedTensorDegree.Statement
import TruthMines.Results.SignedTensorDegree.Schedule
import TruthMines.Results.SignedTensorDegree.Defect

/-! Compare a minimum slot degree with all observed levels. -/

public section

namespace TruthMines.Results.SignedTensorDegree

open Finset

variable {ι σ H : Type*} [Fintype ι]

theorem best_test (n : σ → ℕ) (c : σ → ι → ℤ) (A : σ → H → ι → ZMod 2) (k : ℕ)
    (hk : ∀ s, Fits (n s) (c s) k) :
    IsGreatest {r | ∃ s h, n s + weight (c s) (A s h) = r} k ↔
      ∃ s h, ∃ e : ZMod 2, n s + mass (c s) = k ∧
        ∀ i, 0 ≤ signed (c s i) (A s h i + e) := by
  have hb (s : σ) := ((fits_iff _ _ _).mp (hk s)).1
  constructor
  · rintro ⟨⟨s, h, he⟩, _⟩
    have hd := defect_eq (c s) (A s h)
    have hs := hb s
    have hm : weight (c s) (A s h) = mass (c s) := by omega
    obtain ⟨e, he'⟩ := (reaches _ _).mp hm
    exact ⟨s, h, e, hm ▸ he, he'⟩
  · rintro ⟨s, h, e, hs, he⟩
    refine ⟨⟨s, h, ?_⟩, ?_⟩
    · rw [(reaches _ _).mpr ⟨e, he⟩, hs]
    · rintro _ ⟨t, u, rfl⟩
      have hd := defect_eq (c t) (A t u)
      have ht := hb t
      omega

end TruthMines.Results.SignedTensorDegree
