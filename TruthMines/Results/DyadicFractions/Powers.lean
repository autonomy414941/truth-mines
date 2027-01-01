module

public import TruthMines.Results.DyadicFractions.Statement
public import TruthMines.Results.DyadicFractions.Main
public import TruthMines.Results.GeometricFractions.Powers

/-!
# Classification by subsets of the exponents

Write b at position 2^n for n in the chosen set, and 1 everywhere
else. These values are algebraically independent if and only if all
the sets are infinite and pairwise distinct modulo finite sets.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.GeometricFractions TruthMines.SparseFractions TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.Transcendence TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open scoped symmDiff

variable {b : ℤ} {I : Type}

private theorem sparse (hb : 1 < b) (S : Set ℕ) : Sparse dyadic 1 (digits b S) := by
  refine ⟨⟨b.toNat,fun k => ?_⟩,fun k hk => ?_⟩
  · unfold digits
    split <;> omega
  · exact ite_eq_right (fun h => hk (Set.image_subset_range _ _ h))

private theorem doubling : Doubling dyadic :=
  ⟨dyadic_geometric.strict,fun n => by rw [dyadic_gap,dyadic_gap,pow_succ]⟩

private theorem choices (S : I → Set ℕ) : Binary dyadic 1 b (fun i => digits b (S i)) := by
  intro n i
  simp only [digits]
  split <;> simp

private theorem distinguish (hb : 1 < b) (S : I → Set ℕ) :
    DistinctTails 1 (fun i => digits b (S i)) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite) := by
  have ha (s : Set ℕ) : {k | digits b s k ≠ 1} = dyadic '' s := by
    ext k
    simp [digits,hb.ne']
  have he (s t : Set ℕ) :
      {k | digits b s k ≠ digits b t k} = dyadic '' (s ∆ t) := by
    rw [Set.image_symmDiff doubling.strict.injective]
    ext k
    by_cases h : k ∈ dyadic '' s <;> by_cases ht : k ∈ dyadic '' t <;>
      simp [-Set.mem_image,Set.mem_symmDiff,digits,h,ht,hb.ne,hb.ne']
  simp only [DistinctTails,Nat.frequently_atTop_iff_infinite,ha,he,
    Set.infinite_image_iff doubling.strict.injective.injOn]

theorem rational_iff (hb : 1 < b) (S : I → Set ℕ) :
    AlgebraicIndependent ℚ (fun i => value (digits b (S i))) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite) :=
  (independent_iff le_rfl hb (by norm_num; omega) doubling
    (fun i => sparse hb (S i)) (choices S)).trans (distinguish hb S)

theorem powers_iff {K : IntermediateField qbar ℂ} (hK : ProductField K)
    (hb : 1 < b) (S : I → Set ℕ) :
    AlgebraicIndependent K.acl (fun i => (value (digits b (S i)) : ℂ)) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite) :=
  (over_of_linear hK (fun i => (sparse hb (S i)).bounded)
    (fun i => dyadic_geometric.spaced.linear (sparse hb (S i)))).trans (rational_iff hb S)

theorem curve_iff (hb : 1 < b) (S : I → Set ℕ) :
    AlgebraicIndependent Curves.periodField.acl (fun i => (value (digits b (S i)) : ℂ)) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite) :=
  powers_iff curve_product hb S

theorem e_iff (hb : 1 < b) (S : I → Set ℕ) :
    AlgebraicIndependent EFunctions.eExtension.acl (fun i => (value (digits b (S i)) : ℂ)) ↔
      (∀ i, (S i).Infinite) ∧ (∀ i j, i ≠ j → (S i ∆ S j).Infinite) :=
  powers_iff EFunctions.product_field hb S

end TruthMines.DyadicFractions
