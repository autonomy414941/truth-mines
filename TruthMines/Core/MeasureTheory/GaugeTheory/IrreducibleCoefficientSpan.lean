module

public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryMatrixCoordinates

/-!
# The span of the chosen irreducible matrix coefficients

The coefficient of a finite-dimensional continuous unitary action is in the
linear span of the normalized coefficients of the chosen irreducible matrix
models. The proof uses dimensional descent through invariant complements
and an explicit scalar expansion after passing to matrix coordinates.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

open RepCoeff

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]

def irrepCoefficientSpan : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ (Set.range fun p : Σ a : IrrepClass G, Fin a.dimension × Fin a.dimension =>
    normalizedCoefficient p.1 p.2.1 p.2.2)

def rawIrrepCoefficient (a : IrrepClass G) (i j : Fin a.dimension) : C(G, ℂ) :=
  (irrepCoefficientScale a)⁻¹ • normalizedCoefficient a i j

theorem rawIrrepCoefficient_apply (a : IrrepClass G) (i j : Fin a.dimension) (g : G) :
    rawIrrepCoefficient a i j g = (a.representative.matrices g).1 i j := by
  simp only [rawIrrepCoefficient, ContinuousMap.smul_apply, smul_eq_mul, normalizedCoefficient_apply,
    ← mul_assoc, inv_mul_cancel₀ (irrepCoefficientScale_ne_zero a), one_mul]

theorem rawIrrepCoefficient_mem_span (a : IrrepClass G) (i j : Fin a.dimension) :
    rawIrrepCoefficient a i j ∈ (irrepCoefficientSpan (G := G)) :=
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, i, j⟩, rfl⟩)

private theorem sum_single_coordinates {I : Type*} [Fintype I] [DecidableEq I] (q : I → ℂ) :
    (∑ i, q i • Pi.single i (1 : ℂ)) = q := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · simp

private theorem linear_coordinate_sum {I : Type*} [Fintype I] [DecidableEq I]
    (L : (I → ℂ) →ₗ[ℂ] ℂ) (q : I → ℂ) :
    L q = ∑ i, q i * L (Pi.single i (1 : ℂ)) := by
  calc
    _ = L (∑ i, q i • Pi.single i (1 : ℂ)) := congrArg L (sum_single_coordinates q).symm
    _ = _ := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]

section
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem coefficient_mem_of_equiv_to_irrep (ρ : Representation ℂ G H)
    (hc : ContinuousOrbits ρ) (x y : H) (a : IrrepClass G)
    (e : Representation.Equiv ρ (asRepresentation a.representative.matrices)) :
    coefficient ρ hc x y ∈ irrepCoefficientSpan := by
  let σ := asRepresentation a.representative.matrices
  let z : Fin a.dimension → ℂ := e y
  let L : (Fin a.dimension → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun q => ⟪x, e.symm q⟫_ℂ
      map_add' := by simp [inner_add_right]
      map_smul' := by simp [inner_smul_right] }
  have hEval (g : G) : e (ρ g y) = σ g z := by
    exact DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) y
  have hTerm : coefficient ρ hc x y =
      ∑ i : Fin a.dimension, ∑ j : Fin a.dimension,
        (L (Pi.single i (1 : ℂ)) * z j) • rawIrrepCoefficient a i j := by
    ext g
    calc
      _ = L (σ g z) := by
        change ⟪x, ρ g y⟫_ℂ = ⟪x, e.symm (σ g z)⟫_ℂ
        rw [← hEval]
        simp
      _ = ∑ i, (σ g z) i * L (Pi.single i (1 : ℂ)) := linear_coordinate_sum _ _
      _ = _ := by
        simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
          rawIrrepCoefficient_apply]
        apply Finset.sum_congr rfl fun i _ => ?_
        change ((a.representative.matrices g).1.mulVec z) i * L (Pi.single i (1 : ℂ)) = _
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        apply Finset.sum_congr rfl fun j _ => ?_
        ring
  rw [hTerm]
  apply Submodule.sum_mem _ fun i _ => ?_
  apply Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.smul_mem _ _ (rawIrrepCoefficient_mem_span a i j)

theorem unitaryCoefficient_mem_irrepSpan [FiniteDimensional ℂ H]
    (ρ : Representation ℂ G H) (hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ) (x y : H) :
    coefficient ρ hc x y ∈ irrepCoefficientSpan := by
  refine coefficient_mem_of_irreducibles irrepCoefficientSpan ?_ H ρ hρ hc x y
  intro K _ _ _ σ hσ hs hI x' y'
  by_cases hK : Nontrivial K
  · have := hK
    obtain ⟨a, ⟨e⟩⟩ := exists_irrepClass_equiv σ hσ hs hI
    exact coefficient_mem_of_equiv_to_irrep σ hs x' y' a e
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    have hx : x' = 0 := Subsingleton.elim _ _
    rw [hx]
    convert (irrepCoefficientSpan (G := G)).zero_mem using 1
    ext g
    simp [coefficient]

end
end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
