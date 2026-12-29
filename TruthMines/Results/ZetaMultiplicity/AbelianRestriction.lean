module

public import TruthMines.Results.ZetaMultiplicity.TranslationDegree

/-!
# Multiplicity estimates for restrictions to abelian subgroups

Each multiplicity r contributes r² to the self-pairing. The two
bounds r² ≥ r and r² + 2 ≥ 3r will force multiplicity one on one of
the two tori. In the equality case the invariants of every subgroup
are bounded by its index.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity

section
variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsMulCommutative G] (A : Artin ℂ G)

theorem abelian_pair :
    A.dim ≤ A.pair A ∧ 3 * A.dim ≤ A.pair A + 2 * Nat.card G := by
  let := Fintype.ofFinite (Irr ℂ G)
  have hc : Nat.card G = Fintype.card (Irr ℂ G) := by
    have e := dim_decomp (cosetRep (⊥ : Subgroup G)) univ (subset_univ _)
    simp_rw [regular_mult, fun i : Irr ℂ G => i.irred.dim_of_comm] at e
    simpa [cosetRep, dim_perm] using e
  rw [hc, dim_decomp A univ (subset_univ _), pair_decomp A A univ (subset_univ _)]
  simp_rw [fun i : Irr ℂ G => i.irred.dim_of_comm, mul_one]
  constructor
  · exact sum_le_sum fun i _ => Nat.le_mul_self _
  · rw [mul_sum, ← card_univ, mul_comm 2, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : A.mult i ≤ 1
    · interval_cases A.mult i <;> decide
    nlinarith

theorem pair_le_dimension (h : A.pair A ≤ A.dim) (B : Artin ℂ G) :
    B.pair A ≤ B.dim := by
  let := Fintype.ofFinite (Irr ℂ G)
  rw [pair_decomp A A univ (subset_univ _), dim_decomp A univ (subset_univ _)] at h
  simp_rw [fun i : Irr ℂ G => i.irred.dim_of_comm, mul_one] at h
  rw [pair_decomp B A univ (subset_univ _), dim_decomp B univ (subset_univ _)]
  apply sum_le_sum
  intro i hi
  rw [i.irred.dim_of_comm]
  apply Nat.mul_le_mul_left
  by_contra! hne
  exact h.not_gt (sum_lt_sum (fun j _ => Nat.le_mul_self _) ⟨i,hi,by nlinarith⟩)

end

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    {C N : Subgroup G} [IsMulCommutative N]

theorem restriction_bound (hle : C ≤ N) (i : Irr ℂ G)
    (h : (i.rep.restrict N).pair (i.rep.restrict N) ≤ i.rep.dim) :
    Nat.card C * (cosetRep C).mult i ≤ Nat.card N := by
  let K := C.subgroupOf N
  have he := pair_le_dimension (i.rep.restrict N) h (cosetRep K)
  rw [cosetRep, dim_perm, pair_perm] at he
  have hs : (i.rep.restrict C).ρ.invariants =
      ((i.rep.restrict N).restrict K).ρ.invariants := by
    ext x
    constructor
    · intro hx g
      exact hx ⟨g.val.val, g.prop⟩
    · intro hx g
      exact hx ⟨⟨g.val,hle g.prop⟩,g.prop⟩
  have hc : Nat.card K = Nat.card C := by
    rw [← Subgroup.card_map_of_injective (K := K) N.subtype_injective]
    exact congrArg (fun S : Subgroup G => Nat.card S) (Subgroup.map_subgroupOf_eq_of_le hle)
  rw [mult, Artin.pair_comm, cosetRep, pair_perm, hs, ← hc]
  exact (Nat.mul_le_mul_left _ he).trans_eq K.card_mul_index

end TruthMines.ZetaMultiplicity
