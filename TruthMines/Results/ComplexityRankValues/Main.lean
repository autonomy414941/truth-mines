module

public import TruthMines.Results.ComplexityRankValues.RoeGhost
public import TruthMines.Results.ComplexityRankValues.RoeLocal
public import TruthMines.Results.ComplexityRankValues.Vanishing

/-!
# Every natural number is the complexity rank of a C⋆-algebra

This answers Question 6.4 of Jaime and Willett, *Complexity rank for C⋆-algebras*, for the finite
ordinals. The examples come from uniform Roe algebras of `ℕ^m`: their complexity ranks are finite
and unbounded.
-/

@[expose] public section

namespace TruthMines.Results.ComplexityRankValues

/-- The uniform Roe algebra of `ℕ^m` has complexity rank at most `m`. -/
theorem rankLE_roeN (ι : Type) [Fintype ι] : RankLE (Fintype.card ι) (RoeN ι) := rankLE_roe_top

/-- The complexity ranks of the uniform Roe algebras of `ℕ^ι`, for finite `ι`, are unbounded. -/
theorem not_rankLE_roeN (n : ℕ) : ¬ RankLE n (RoeN (Idx n)) :=
  fun h => not_ghost_roe (h.ghost n _)

theorem locallyFD_complex : LocallyFD ℂ := fun _ _ hε =>
  ⟨⊤, inferInstanceAs (FiniteDimensional ℂ (⊤ : Submodule ℂ ℂ)), fun x _ =>
    ⟨x, trivial, by simpa using hε⟩⟩

/-- **Every natural number is the complexity rank of a unital C⋆-algebra.** -/
theorem exists_hasComplexityRank_proof (n : ℕ) :
    ∃ (A : Type) (_ : CStarAlgebra A), HasComplexityRank A n := by
  cases n with
  | zero =>
    exact ⟨ℂ, _, (complexityRankLE_natCast 0 ℂ).2 locallyFD_complex, fun β hβ =>
      absurd hβ (by simp)⟩
  | succ n =>
    have := Fintype.ofFinite (Idx n)
    obtain ⟨B, _, h1, h2⟩ := exists_rank_succ (rankLE_roeN (Idx n)) (not_rankLE_roeN n)
    refine ⟨B, _, (complexityRankLE_natCast (n + 1) B).2 h1, fun β hβ hB => h2 ?_⟩
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 _))
    have hm : m < n + 1 := by exact_mod_cast hβ
    exact ((complexityRankLE_natCast m B).1 hB).mono (Nat.lt_succ_iff.1 hm)

end TruthMines.Results.ComplexityRankValues
