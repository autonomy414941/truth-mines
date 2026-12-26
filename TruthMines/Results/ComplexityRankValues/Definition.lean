module

public import TruthMines.Results.ComplexityRankValues.Statement

/-!
# Complexity rank

The complexity rank of a unital C⋆-algebra, after Jaime and Willett (*Complexity rank for
C⋆-algebras*, Definitions 2.1–2.3) and Willett and Yu (*The UCT for C⋆-algebras with finite
complexity*).

A C⋆-subalgebra of `A` that is unital with a unit of its own is given as a unital C⋆-algebra `C`
with an injective, not necessarily unital, `⋆`-homomorphism `C → A`.
-/

@[expose] public section

namespace TruthMines.Results.ComplexityRankValues

universe u

theorem DecomposesOver.mono {𝒞 𝒞' : AlgClass.{u}} (h : ∀ (B : Type u) [CStarAlgebra B], 𝒞 B → 𝒞' B)
    {A : Type u} [CStarAlgebra A] (hA : DecomposesOver 𝒞 A) : DecomposesOver 𝒞' A := by
  intro X ε hε
  obtain ⟨C, D, E, _, _, _, i, j, k, b, ⟨hC, hD, hE⟩, hrest⟩ := hA X ε hε
  exact ⟨C, D, E, _, _, _, i, j, k, b, ⟨h C hC, h D hD, h E hE⟩, hrest⟩

/-- An algebra decomposes over every class that contains it. -/
theorem DecomposesOver.of_mem {𝒞 : AlgClass.{u}} {A : Type u} [CStarAlgebra A] (hA : 𝒞 A) :
    DecomposesOver 𝒞 A := by
  intro X ε hε
  refine ⟨A, A, A, _, _, _, .id ℂ A, .id ℂ A, .id ℂ A, 0, ⟨hA, hA, hA⟩,
    ⟨Function.injective_id, Function.injective_id, Function.injective_id⟩, ⟨0, by simp⟩, by simp,
    fun x _ => ⟨by simpa, ⟨0, by simpa⟩, ⟨x, by simpa⟩, ⟨0, by simpa⟩⟩,
    fun e he => ⟨⟨e, he, by simpa⟩, e, he, by simpa⟩, fun e _ => ⟨0, by simpa⟩⟩

/-- The classes `𝒟_n` for natural `n`, by recursion on `n`. -/
def RankLE : ℕ → AlgClass.{u}
  | 0 => LocallyFD
  | n + 1 => DecomposesOver (RankLE n)

theorem RankLE.succ {n : ℕ} {A : Type u} [CStarAlgebra A] (h : RankLE n A) : RankLE (n + 1) A :=
  DecomposesOver.of_mem h

theorem RankLE.mono {m n : ℕ} (hmn : m ≤ n) {A : Type u} [CStarAlgebra A] (h : RankLE m A) :
    RankLE n A := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

/-- For natural `n` the two descriptions of `𝒟_n` agree. -/
theorem complexityRankLE_natCast (n : ℕ) (A : Type u) [CStarAlgebra A] :
    ComplexityRankLE (n : Ordinal.{0}) A ↔ RankLE n A := by
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    cases n with
    | zero => rw [ComplexityRankLE]; simp [RankLE]
    | succ n =>
      have h0 : ((n + 1 : ℕ) : Ordinal.{0}) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [ComplexityRankLE, ite_eq_right h0]
      refine ⟨fun h => h.mono ?_, fun h => DecomposesOver.mono ?_ h⟩
      · rintro B _ ⟨β, hβ, hB⟩
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 _))
        have hm : m < n + 1 := by exact_mod_cast hβ
        exact ((ih m hm B).1 hB).mono (Nat.lt_succ_iff.1 hm)
      · intro B _ hB
        exact ⟨n, by exact_mod_cast Nat.lt_succ_self n, (ih n (Nat.lt_succ_self n) B).2 hB⟩

/-- There are no gaps: if some algebra has rank at most `N` but not at most `n`, then some algebra
has rank exactly `n + 1`. -/
theorem exists_rank_succ {n N : ℕ} {A : Type u} [CStarAlgebra A] (hN : RankLE N A)
    (hn : ¬ RankLE n A) :
    ∃ (B : Type u) (_ : CStarAlgebra B), RankLE (n + 1) B ∧ ¬ RankLE n B := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m, n ≤ m → ∀ (B : Type u) [CStarAlgebra B], RankLE m B → RankLE n B := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun B _ h => h
    | succ m _ ih => exact fun B _ h => hcon B _ (DecomposesOver.mono ih h)
  exact hn (key _ (le_max_left n N) A (hN.mono (le_max_right n N)))

end TruthMines.Results.ComplexityRankValues
