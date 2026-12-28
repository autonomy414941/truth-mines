module

public import TruthMines.Results.FiveBody.TwoSided

/-!
# Almost-everywhere global motion for five Newtonian bodies

For every choice of positive masses, for Lebesgue almost every initial
position and velocity in three dimensions, a collision-free classical
solution exists for all real times. The gravitational constant is one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology


/-- The five-body case of almost-sure global Newtonian motion (AIM 131).
The initial state is in the full 30-dimensional phase space. -/
theorem almost_everywhere_global (m : Fin 5 → ℝ) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : (Fin 5 → EuclideanSpace ℝ (Fin 3)) × (Fin 5 → EuclideanSpace ℝ (Fin 3)),
      ∃ q u : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3), (q 0, u 0) = z ∧
        ∀ t : ℝ, Function.Injective (q t) ∧ ∀ i,
          HasDerivAt (fun s => q s i) (u t i) t ∧
          HasDerivAt (fun s => u s i)
            (∑ j ∈ Finset.univ.erase i, (m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i)) t := by
  filter_upwards [two_sided (Equiv.refl (Fin 5)) hm] with z hz
  obtain ⟨q,u,h₀,h⟩ := hz
  refine ⟨q,u,h₀,fun t => ⟨h.free t (mem_univ t),fun i =>
    ⟨hasDerivAt_pi.mp (h.position t (mem_univ t)) i,?_⟩⟩⟩
  have he : force m (q t) i =
      ∑ j ∈ Finset.univ.erase i, (m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i) := by
    rw [force,field,Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp [grav,smul_smul,div_eq_mul_inv]
  rw [← he]
  exact hasDerivAt_pi.mp (h.velocity t (mem_univ t)) i

end TruthMines.FiveBody
