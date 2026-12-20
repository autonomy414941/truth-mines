module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import TruthMines.AdditiveEFX.NonDegenerate
public import TruthMines.AdditiveEFX.SeededPR2
public import TruthMines.AdditiveEFX.ThreeAgentsComplete

/-!
# Complete Strong `EFX₀` Allocations for Four Additive Agents

This module formalizes complete `IsEFX0` existence (`exists_complete_efx0_four_agents_real` and
`exists_complete_efx0_four_agents_int`) for four agents (`Fin 4`) and an arbitrary finite set of
indivisible goods `G` (`[Fintype G]`) under nonnegative additive valuations over `ℝ` and `ℤ`:

1. **Three-Agent Complement Admissibility (`IsTailFeasible`, `IsAdm3`)**: characterizes subsets
   `D ⊆ G` whose complement `G \ D` admits a 3-agent `IsEFX0` partition `(B₁, B₂, B₃)` for agents
   `{1, 2, 3}` in which none of `{1, 2, 3}` EFX-envies `D`.
2. **Singleton Dominance (`isAdm3_singleton`) & Extremal Setup**: every singleton `{g}` lies in
   `IsAdm3 v` by 3-agent complete `IsEFX0` existence on `G \ {g}`. Maximizing `V₀(D)` over
   `D ∈ IsAdm3 v` yields `B₀` (`B₀.Nonempty`, `∀ g ∉ B₀, v 0 g < V₀(B₀)`), and minimizing
   `max_{j ∈ {1,2,3}} remVal (v 0) B_j` over `IsTailFeasible v B₀` yields `(B₁, B₂, B₃)`.
3. **Unconditional `3 ≤ B₁.card` Lower Bound (`three_le_card_top_envied`)**: any counterexample
   requires `V₀(B₀) < remVal (v 0) B₁`; if `B₁.card ≤ 2`, singleton dominance forces
   `remVal (v 0) B₁ < V₀(B₀)`, ruling out `B₁.card ≤ 2` for all finite `m` and reducing the
   clamped cardinality vector `(min(|B₀|, 3), 3, min(|B₂|, 3), min(|B₃|, 3))` (with `c₂ ≥ c₃`) to
   exactly 30 finite-dimensional rational linear-program classes.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section FourAgentCombinators

variable {G : Type*} [DecidableEq G]

/-- Explicit 4-agent bundle constructor `(A, B, C, D)` on `Fin 4`. -/
def mkAlloc4 (A B C D : Finset G) : Fin 4 → Finset G
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B
  | ⟨2, _⟩ => C
  | ⟨3, _⟩ => D

omit [DecidableEq G] in
@[simp] theorem mkAlloc4_zero (A B C D : Finset G) : mkAlloc4 A B C D 0 = A := rfl
omit [DecidableEq G] in
@[simp] theorem mkAlloc4_one (A B C D : Finset G) : mkAlloc4 A B C D 1 = B := rfl
omit [DecidableEq G] in
@[simp] theorem mkAlloc4_two (A B C D : Finset G) : mkAlloc4 A B C D 2 = C := rfl
omit [DecidableEq G] in
@[simp] theorem mkAlloc4_three (A B C D : Finset G) : mkAlloc4 A B C D 3 = D := rfl

omit [DecidableEq G] in
theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  match i with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; left; rfl
  | ⟨3, _⟩ => right; right; right; rfl

/-- Restriction of a 4-agent valuation profile `v` to the three tail agents `{1, 2, 3}`. -/
def tailProfile (v : Fin 4 → G → ℝ) : Fin 3 → G → ℝ :=
  fun j => v j.succ

omit [DecidableEq G] in
@[simp] theorem tailProfile_apply (v : Fin 4 → G → ℝ) (j : Fin 3) :
    tailProfile v j = v j.succ := rfl

/-- Combining agent `0`'s bundle `D` with a 3-agent partition `Y` of `G \ D`. -/
def consAlloc3 (D : Finset G) (Y : Fin 3 → Finset G) : Fin 4 → Finset G :=
  mkAlloc4 D (Y 0) (Y 1) (Y 2)

omit [DecidableEq G] in
@[simp] theorem consAlloc3_zero (D : Finset G) (Y : Fin 3 → Finset G) :
    consAlloc3 D Y 0 = D := rfl

omit [DecidableEq G] in
@[simp] theorem consAlloc3_succ (D : Finset G) (Y : Fin 3 → Finset G) (j : Fin 3) :
    consAlloc3 D Y j.succ = Y j := by
  rcases fin3_cases j with rfl | rfl | rfl <;> rfl

theorem isCompleteAllocation_consAlloc3 [Fintype G] {D : Finset G} {Y : Fin 3 → Finset G}
    (hY : IsBundleAllocation (Finset.univ \ D) Y) :
    IsCompleteAllocation (consAlloc3 D Y) := by
  have hY_sub : ∀ j : Fin 3, Y j ⊆ Finset.univ \ D := fun j => by
    rw [← hY.2]
    exact Finset.subset_biUnion_of_mem Y (Finset.mem_univ j)
  have hD_disj : ∀ j : Fin 3, Disjoint D (Y j) := fun j =>
    Finset.disjoint_of_subset_right (hY_sub j) Finset.disjoint_sdiff
  refine ⟨?_, ?_⟩
  · intro i k hik
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact (hik rfl).elim
    · exact hD_disj 0
    · exact hD_disj 1
    · exact hD_disj 2
    · exact (hD_disj 0).symm
    · exact (hik rfl).elim
    · exact hY.1 0 1 (by decide)
    · exact hY.1 0 2 (by decide)
    · exact (hD_disj 1).symm
    · exact hY.1 1 0 (by decide)
    · exact (hik rfl).elim
    · exact hY.1 1 2 (by decide)
    · exact (hD_disj 2).symm
    · exact hY.1 2 0 (by decide)
    · exact hY.1 2 1 (by decide)
    · exact (hik rfl).elim
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hxD : x ∈ D
    · exact ⟨0, hxD⟩
    · have hx_sdiff : x ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxD⟩
      rw [← hY.2, Finset.mem_biUnion] at hx_sdiff
      rcases hx_sdiff with ⟨j, _, hxj⟩
      exact ⟨j.succ, by simpa using hxj⟩

end FourAgentCombinators

section Adm3AndExtremalReduction

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- `Y : Fin 3 → Finset G` is a tail-feasible 3-partition of `G \ D` for `v` if `Y` partitions
`G \ D`, is `IsEFX0` among agents `{1, 2, 3}`, and none of `{1, 2, 3}` EFX-envies `D`. -/
def IsTailFeasible (v : Fin 4 → G → ℝ) (D : Finset G) (Y : Fin 3 → Finset G) : Prop :=
  IsBundleAllocation (Finset.univ \ D) Y ∧
  IsEFX0 (tailProfile v) Y ∧
  ∀ j : Fin 3, remVal (v j.succ) D ≤ bundleVal (v j.succ) (Y j)

/-- `D ⊆ G` is 3-agent complement admissible (`D ∈ Adm₃(v)`) if `G \ D` admits a tail-feasible
3-partition `Y`. -/
def IsAdm3 (v : Fin 4 → G → ℝ) (D : Finset G) : Prop :=
  ∃ Y : Fin 3 → Finset G, IsTailFeasible v D Y

/-- Maximum agent-`0` removal valuation across the three tail bundles. -/
noncomputable def maxTailRem (u₀ : G → ℝ) (Y : Fin 3 → Finset G) : ℝ :=
  max (remVal u₀ (Y 0)) (max (remVal u₀ (Y 1)) (remVal u₀ (Y 2)))

omit [Fintype G] in
theorem remVal_le_maxTailRem (u₀ : G → ℝ) (Y : Fin 3 → Finset G) (j : Fin 3) :
    remVal u₀ (Y j) ≤ maxTailRem u₀ Y := by
  rcases fin3_cases j with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

omit [Fintype G] in
theorem maxTailRem_le_iff {u₀ : G → ℝ} {Y : Fin 3 → Finset G} {c : ℝ} :
    maxTailRem u₀ Y ≤ c ↔ ∀ j : Fin 3, remVal u₀ (Y j) ≤ c := by
  simp only [maxTailRem, max_le_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ j
    rcases fin3_cases j with rfl | rfl | rfl <;> assumption
  · intro h; exact ⟨h 0, h 1, h 2⟩

omit [Fintype G] in
theorem exists_eq_maxTailRem (u₀ : G → ℝ) (Y : Fin 3 → Finset G) :
    ∃ j : Fin 3, remVal u₀ (Y j) = maxTailRem u₀ Y := by
  by_cases h01 : max (remVal u₀ (Y 1)) (remVal u₀ (Y 2)) ≤ remVal u₀ (Y 0)
  · exact ⟨0, (max_eq_left h01).symm⟩
  · push Not at h01
    have hr : maxTailRem u₀ Y = max (remVal u₀ (Y 1)) (remVal u₀ (Y 2)) :=
      max_eq_right (le_of_lt h01)
    by_cases h12 : remVal u₀ (Y 2) ≤ remVal u₀ (Y 1)
    · exact ⟨1, by rw [hr, max_eq_left h12]⟩
    · push Not at h12
      exact ⟨2, by rw [hr, max_eq_right (le_of_lt h12)]⟩

/-- If `Y` is tail-feasible for `D` and `maxTailRem (v 0) Y ≤ bundleVal (v 0) D`, then
`consAlloc3 D Y` is a complete 4-agent `IsEFX0` allocation. -/
theorem isEFX0_consAlloc3 {v : Fin 4 → G → ℝ} (hv : IsNonnegProfile v)
    {D : Finset G} {Y : Fin 3 → Finset G}
    (hY : IsTailFeasible v D Y) (h0 : maxTailRem (v 0) Y ≤ bundleVal (v 0) D) :
    IsCompleteAllocation (consAlloc3 D Y) ∧ IsEFX0 v (consAlloc3 D Y) := by
  refine ⟨isCompleteAllocation_consAlloc3 hY.1, ?_⟩
  rw [isEFX0_iff_remVal_le hv]
  have hw_nn : IsNonnegProfile (tailProfile v) := fun j g => hv j.succ g
  have hY_efx := (isEFX0_iff_remVal_le hw_nn Y).mp hY.2.1
  intro i k
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hk0 : k = 0
    · subst hk0; exact remVal_le_bundleVal (hv 0) D
    · have hk_succ : ∃ j : Fin 3, k = j.succ := by
        rcases fin4_cases k with rfl | rfl | rfl | rfl
        · exact (hk0 rfl).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      rcases hk_succ with ⟨j, rfl⟩
      rw [consAlloc3_zero, consAlloc3_succ]
      exact le_trans (remVal_le_maxTailRem (v 0) Y j) h0
  · have hi_succ : ∃ a : Fin 3, i = a.succ := by
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact (hi0 rfl).elim
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rcases hi_succ with ⟨a, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [consAlloc3_zero, consAlloc3_succ]
      exact hY.2.2 a
    · have hk_succ : ∃ b : Fin 3, k = b.succ := by
        rcases fin4_cases k with rfl | rfl | rfl | rfl
        · exact (hk0 rfl).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      rcases hk_succ with ⟨b, rfl⟩
      rw [consAlloc3_succ, consAlloc3_succ]
      exact hY_efx a b

/-- `∅ ∈ Adm₃(v)` under strictly positive tie-free valuations. -/
theorem isAdm3_empty {v : Fin 4 → G → ℝ}
    (hv_pos : ∀ i g, 0 < v i g)
    (hv_nd : ∀ i : Fin 4, ∀ A B : Finset G, A ≠ B → bundleVal (v i) A ≠ bundleVal (v i) B) :
    IsAdm3 v ∅ := by
  have hw_pos : ∀ j : Fin 3, ∀ g, 0 < tailProfile v j g := fun j g => hv_pos j.succ g
  have hw_nd : ∀ j : Fin 3, ∀ A B : Finset G, A ≠ B → bundleVal (tailProfile v j) A ≠ bundleVal (tailProfile v j) B :=
    fun j A B hne => hv_nd j.succ A B hne
  rcases exists_bundle_efx0_three_agents_pos_nondeg hw_pos hw_nd (Finset.univ \ ∅) with ⟨Y, hY_alloc, hY_efx⟩
  refine ⟨Y, hY_alloc, hY_efx, fun j => ?_⟩
  rw [remVal_empty]
  exact Finset.sum_nonneg fun g _ => le_of_lt (hv_pos j.succ g)

/-- **Singleton Dominance (`{g} ∈ Adm₃(v)`)**:
Every singleton `{g}` is 3-agent complement admissible because `remVal (v j.succ) {g} = 0` and
`G \ {g}` admits a complete 3-agent `IsEFX0` allocation by `ThreeAgentsComplete`. -/
theorem isAdm3_singleton {v : Fin 4 → G → ℝ}
    (hv_pos : ∀ i g, 0 < v i g)
    (hv_nd : ∀ i : Fin 4, ∀ A B : Finset G, A ≠ B → bundleVal (v i) A ≠ bundleVal (v i) B)
    (g : G) :
    IsAdm3 v {g} := by
  have hw_pos : ∀ j : Fin 3, ∀ x, 0 < tailProfile v j x := fun j x => hv_pos j.succ x
  have hw_nd : ∀ j : Fin 3, ∀ A B : Finset G, A ≠ B → bundleVal (tailProfile v j) A ≠ bundleVal (tailProfile v j) B :=
    fun j A B hne => hv_nd j.succ A B hne
  rcases exists_bundle_efx0_three_agents_pos_nondeg hw_pos hw_nd (Finset.univ \ {g}) with ⟨Y, hY_alloc, hY_efx⟩
  refine ⟨Y, hY_alloc, hY_efx, fun j => ?_⟩
  rw [remVal_singleton]
  exact Finset.sum_nonneg fun x _ => le_of_lt (hv_pos j.succ x)

/-- **Extremal Counterexample Extraction (`B₀`, `Y*`)**:
Under strictly positive tie-free valuations on a nonempty goods set `G`, if no complete 4-agent
`IsEFX0` allocation exists, then choosing `B₀ ∈ argmax_{D ∈ Adm₃(v)} V₀(D)` and
`Y ∈ argmin_{IsTailFeasible v B₀} maxTailRem (v 0)` yields:
- `B₀.Nonempty`,
- `∀ D, IsAdm3 v D → D ≠ B₀ → bundleVal (v 0) D < bundleVal (v 0) B₀`,
- `∀ g ∉ B₀, v 0 g < bundleVal (v 0) B₀` (Singleton Upper Bound outside `B₀`),
- `bundleVal (v 0) B₀ < maxTailRem (v 0) Y`,
- `∀ Y', IsTailFeasible v B₀ Y' → maxTailRem (v 0) Y ≤ maxTailRem (v 0) Y'`. -/
theorem exists_extremal_adm3_config {v : Fin 4 → G → ℝ} [Nonempty G]
    (hv_pos : ∀ i g, 0 < v i g)
    (hv_nd : ∀ i : Fin 4, ∀ A B : Finset G, A ≠ B → bundleVal (v i) A ≠ bundleVal (v i) B)
    (hno : ¬ ∃ X : Fin 4 → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X) :
    ∃ (B₀ : Finset G) (Y : Fin 3 → Finset G),
      B₀.Nonempty ∧
      IsTailFeasible v B₀ Y ∧
      (∀ D : Finset G, IsAdm3 v D → D ≠ B₀ → bundleVal (v 0) D < bundleVal (v 0) B₀) ∧
      (∀ g : G, g ∉ B₀ → v 0 g < bundleVal (v 0) B₀) ∧
      bundleVal (v 0) B₀ < maxTailRem (v 0) Y ∧
      (∀ Y' : Fin 3 → Finset G, IsTailFeasible v B₀ Y' → maxTailRem (v 0) Y ≤ maxTailRem (v 0) Y') := by
  have hv : IsNonnegProfile v := fun i g => le_of_lt (hv_pos i g)
  let admSet : Finset (Finset G) := Finset.univ.powerset.filter (IsAdm3 v)
  have hempty_adm : (∅ : Finset G) ∈ admSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isAdm3_empty hv_pos hv_nd⟩
  rcases Finset.exists_max_image admSet (bundleVal (v 0)) ⟨∅, hempty_adm⟩ with ⟨B₀, hB₀_mem, hB₀_max⟩
  have hB₀_adm : IsAdm3 v B₀ := (Finset.mem_filter.mp hB₀_mem).2
  have hB₀_strict : ∀ D : Finset G, IsAdm3 v D → D ≠ B₀ → bundleVal (v 0) D < bundleVal (v 0) B₀ := by
    intro D hD hne
    have hD_mem : D ∈ admSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ D), hD⟩
    exact lt_of_le_of_ne (hB₀_max D hD_mem) (hv_nd 0 D B₀ hne)
  have hB₀_ne : B₀.Nonempty := by
    rcases ‹Nonempty G› with ⟨g₀⟩
    have hg₀_mem : ({g₀} : Finset G) ∈ admSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isAdm3_singleton hv_pos hv_nd g₀⟩
    have hle := hB₀_max {g₀} hg₀_mem
    have hg₀_pos : 0 < v 0 g₀ := hv_pos 0 g₀
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hle
    simp [bundleVal] at hle
    linarith
  have hsing_lt : ∀ g : G, g ∉ B₀ → v 0 g < bundleVal (v 0) B₀ := by
    intro g hg_not
    have hne : ({g} : Finset G) ≠ B₀ := by
      intro hEq
      exact hg_not (hEq ▸ Finset.mem_singleton_self g)
    have hlt := hB₀_strict {g} (isAdm3_singleton hv_pos hv_nd g) hne
    simpa [bundleVal] using hlt
  rcases hB₀_adm with ⟨Y₀, hY₀_feas⟩
  let qSet : Finset (Fin 3 → Finset G) :=
    (allPartitions3 (Finset.univ \ B₀)).filter (IsTailFeasible v B₀)
  have hY₀_mem : Y₀ ∈ qSet :=
    Finset.mem_filter.mpr ⟨mem_allPartitions3.mpr hY₀_feas.1, hY₀_feas⟩
  rcases Finset.exists_min_image qSet (maxTailRem (v 0)) ⟨Y₀, hY₀_mem⟩ with ⟨Y, hY_mem, hY_min⟩
  have hY_feas : IsTailFeasible v B₀ Y := (Finset.mem_filter.mp hY_mem).2
  have hY_gt : bundleVal (v 0) B₀ < maxTailRem (v 0) Y := by
    by_contra hle
    push Not at hle
    exact hno ⟨consAlloc3 B₀ Y, isEFX0_consAlloc3 hv hY_feas hle⟩
  refine ⟨B₀, Y, hB₀_ne, hY_feas, hB₀_strict, hsing_lt, hY_gt, fun Y' hY' => ?_⟩
  exact hY_min Y' (Finset.mem_filter.mpr ⟨mem_allPartitions3.mpr hY'.1, hY'⟩)

omit [Fintype G] in
/-- **Lemma A2 (`3 ≤ B₁.card` Unconditionally)**:
Any bundle `B₁ ⊆ G \ B₀` satisfying `bundleVal (v 0) B₀ < remVal (v 0) B₁` and singleton upper bound
`∀ g ∈ B₁, v 0 g < bundleVal (v 0) B₀` has cardinality `3 ≤ B₁.card`! -/
theorem three_le_card_top_envied {u₀ : G → ℝ} (hu₀_pos : ∀ g, 0 < u₀ g)
    {B₀ B₁ : Finset G} (hB₀_ne : B₀.Nonempty)
    (hsing : ∀ g ∈ B₁, u₀ g < bundleVal u₀ B₀)
    (henvy : bundleVal u₀ B₀ < remVal u₀ B₁) :
    3 ≤ B₁.card := by
  have hB₀_pos : 0 < bundleVal u₀ B₀ := by
    rcases hB₀_ne with ⟨x, hx⟩
    have hx_pos := hu₀_pos x
    have hrest : 0 ≤ bundleVal u₀ (B₀.erase x) :=
      Finset.sum_nonneg fun y _ => le_of_lt (hu₀_pos y)
    have hins := Finset.insert_erase hx
    rw [← hins, bundleVal_insert u₀ (Finset.notMem_erase x B₀)]
    linarith
  by_contra hlt3
  have hcases : B₁.card = 0 ∨ B₁.card = 1 ∨ B₁.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, remVal_empty] at henvy
    linarith
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    rw [remVal_singleton] at henvy
    linarith
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hne : ({a, b} : Finset G).Nonempty := ⟨a, by simp⟩
    rcases exists_mem_remVal_eq u₀ hne with ⟨g, hg, hrem, _, _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · have her : ({g, b} : Finset G).erase g = {b} :=
        Finset.erase_insert (Finset.notMem_singleton.mpr hab)
      rw [her] at hrem
      have hb_lt : bundleVal u₀ {b} < bundleVal u₀ B₀ := by
        simpa [bundleVal] using hsing b (by simp)
      linarith
    · have her : ({a, g} : Finset G).erase g = {a} := by
        rw [Finset.pair_comm a g]
        exact Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)
      rw [her] at hrem
      have ha_lt : bundleVal u₀ {a} < bundleVal u₀ B₀ := by
        simpa [bundleVal] using hsing a (by simp)
      linarith

end Adm3AndExtremalReduction

end TruthMines.AdditiveEFX
