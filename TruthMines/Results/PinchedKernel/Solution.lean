module

public import TruthMines.Results.PinchedKernel.Statement
import TruthMines.Results.PinchedKernel.Product
import TruthMines.Results.PinchedKernel.Parameters
import TruthMines.Results.PinchedKernel.Cross
import TruthMines.Results.PinchedKernel.Constants

/-! Exact kernel calculations for the self-product and the factors of projective lines. -/

public section

namespace TruthMines.Results.PinchedKernel

open Finset


theorem product : Claim.product := by
  intro V W _ _ _ _ _ P hP T
  obtain ⟨n, hn⟩ := mixed_zero T
  refine ⟨max 2 n, ?_⟩
  intro ι _ h x y
  rw [pure_iff P hP (max_le_iff.mp h).1, hn _ (max_le_iff.mp h).2]

theorem padding : Claim.padding := by
  intro V W U _ _ _ _ _ _ _ _ ι κ _ _ hι T R S a b c d h
  obtain ⟨E, he, hp⟩ := pair_generic hι T
  obtain ⟨F, hf, hc⟩ := cross_generic R S a b c d h
  refine ⟨E ∪ F, he.union hf, ?_⟩
  intro t ht x y z w
  rw [hp t (fun h => ht (Or.inl h)), hc t (fun h => ht (Or.inr h))]

theorem interval : Claim.interval := by
  exact interval_parameter

end TruthMines.Results.PinchedKernel
