module

public import TruthMines.BiquadraticDicksonK3.CharacterComparison
public import TruthMines.BiquadraticDicksonK3.Centralizer
import Mathlib.Tactic.NormNum

/-!
# Dimension and scalar tests from the character sums

One common eigenvalue with the first quartic forces dimension at
least four. In dimension four its characteristic polynomial must
be the whole quartic. The joint centralizer assertion is independent
of the choices of positive powers at the two primes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open Module Polynomial LinearMap

abbrev comparisonMap := algebraMap ℚ_[449] LocalClosure

private theorem common_root {F P : Polynomial ℚ_[449]} {r : LocalClosure}
    (hF : Irreducible F) (hm : F.Monic)
    (hr : (F.map comparisonMap).IsRoot r) (hs : (P.map comparisonMap).IsRoot r) : F ∣ P := by
  unfold comparisonMap at hr hs
  rw [Polynomial.IsRoot.def, eval_map_algebraMap] at hr hs
  rw [minpoly.eq_of_irreducible_of_monic hF hr hm]
  exact minpoly.dvd _ _ hs

private theorem descent_monic {F : Polynomial ℚ_[449]} {z : LocalClosure} {n : ℕ}
    (he : F.map comparisonMap = fromSums 41 6 n z) : F.Monic := by
  apply (monic_map_iff (f := comparisonMap)).mp
  rw [he, fromSums]
  exact tensor_monic _ _

universe v

/-- Polynomial test for the two specified character pairs. The input
to the rank inequality is just one common eigenvalue over the closure. -/
theorem rank_and_scalar :
    ∃ z : LocalClosure, IsPrimitiveRoot z 40 ∧
    TraceData 41 6 4 first41 second41 z ∧ TraceData 281 3 32 first281 second281 z ∧
    ∀ n : ℕ, 0 < n →
      ¬ (fromSums 41 6 n z).IsRoot 1 ∧
      ∀ (V : Type v) [AddCommGroup V] [Module ℚ_[449] V] [Module.Finite ℚ_[449] V]
        (f : End ℚ_[449] V) (r : LocalClosure),
        (fromSums 41 6 n z).IsRoot r → (f.charpoly.map comparisonMap).IsRoot r →
        4 ≤ finrank ℚ_[449] V ∧
        (finrank ℚ_[449] V = 4 → ∀ m : ℕ, 0 < m → ∀ g u : End ℚ_[449] V,
          g.charpoly.map comparisonMap = fromSums 281 3 m z →
          Commute u f → Commute u g → ∃ a : ℚ_[449], u = a • (1 : End ℚ_[449] V)) := by
  obtain ⟨z,hz,h₁,h₂,h⟩ := character_comparison
  refine ⟨z,hz,h₁,h₂,?_⟩
  intro n hn
  obtain ⟨F,_,hd,-,hi,-,-,he,-⟩ := h n hn
  have hm := descent_monic he
  constructor
  · intro hr
    apply hi.not_isRoot_of_natDegree_ne_one (by rw [hd]; decide) (x := 1)
    rw [← he, Polynomial.IsRoot.def, ← map_one (algebraMap ℚ_[449] LocalClosure),
      eval_map_apply, map_eq_zero_iff _ (algebraMap ℚ_[449] LocalClosure).injective] at hr
    exact hr
  · intro V _ _ _ f r hr hs
    rw [← he] at hr
    have hdiv := common_root hi hm hr hs
    have hdeg := Polynomial.natDegree_le_of_dvd hdiv (charpoly_monic _).ne_zero
    rw [charpoly_natDegree, hd] at hdeg
    refine ⟨hdeg, ?_⟩
    intro hv m hm' g u hg hc he'
    have hf : f.charpoly = F := eq_of_monic_of_dvd_of_natDegree_le hm
      (charpoly_monic f) hdiv (by rw [charpoly_natDegree, hv, hd])
    obtain ⟨_,G,-,hG,-,hs',ht,-,hmap⟩ := h m hm'
    have heq : g.charpoly = G := Polynomial.map_injective comparisonMap comparisonMap.injective
      (hg.trans hmap.symm)
    apply common_scalar (f := f) (g := g) _ _ _ _ hc he'
    · rwa [hf]
    · rwa [heq]
    · rwa [heq]
    · rw [heq, hG]
      decide

end Sample


end TruthMines.BiquadraticDicksonK3
