import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Solution Consistent-Path Measure, Lemma 5.2 Lower Bound, and Rank-Defect Obstruction (`arXiv:2609.35927`)

In *Pseudo-solutions of polynomial systems and the lower bound problem for `AC⁰[p]`-Frege systems*
(`arXiv:2609.35927`, 28 September 2026, §§5–6), Jan Krajíček computes the exact consistent-path
probability `p^{-dim_ρ(P)}` in §5, uses `dim_ρ(P) ≤ e'` in Lemma 5.2 to obtain a **lower bound**
on pseudo-solution error from uniform paths in trees padded to depth `e'`, and states Equation (3)
(`Pr_{ρ, P}[χ(P, ρ) = 1] ≥ k^{-O(1)}`) as the lower-bound hypothesis of Theorem 6.1. Because Lemma
5.2 drops the factor `p^{Δ(P)} = p^{e' - dim_ρ(P)}`, uniform-path acceptance can fall below exact
pseudo-solution acceptance by `p^{Δ(P)}`, and conversely any attempt to bound pseudo-solution
acceptance **above** from uniform path counts (as explored for `p = 2` in `TomzxCode/p-np`,
October 2026) incurs the rank-defect inflation factor `p^{Δ(P)}`.

This module formalizes the **all-finite-field (`𝔽_q`, covering `p = 2`, every odd prime `p ≥ 3`,
and every prime power `q`) kernel-verified theory** in both directions:

1. **Krajíček §5 Exact Dual-Fiber Identity (`card_queryFiber_mul_pow_eq_of_mem_range`,
   `card_queryFiber_eq_zero_of_not_mem_range`)**:
   For any finite field `Fq`, any finite `Fq`-linear space of pseudo-solutions `DualSpace`, and any
   `t`-step query evaluation map `L : DualSpace →ₗ[Fq] (Fin t → Fq)` with effective rank
   `r = finrank Fq (range L) ≤ t` and rank defect `Δ(L) = t - r`:
   - every inconsistent answer vector `c ∉ range L` has `0` matching pseudo-solutions, while
   - every consistent answer vector `c ∈ range L` satisfies
     `card {χ : DualSpace // L χ = c} * (card Fq) ^ t = card DualSpace * (card Fq) ^ Δ(L)`
     (equivalently `card {χ // L χ = c} / card DualSpace = (card Fq) ^ (-r)`).

2. **Krajíček Lemma 5.2 Lower Bound & Rank-Defect-Capped Upper Bound
   (`card_consistentAcceptPaths_mul_le_acceptingFunctionals_mul_pow`,
   `card_acceptingFunctionals_mul_pow_eq_sum_consistent`,
   `card_acceptingFunctionals_mul_pow_le_of_rankDefect_le`)**:
   For every depth-`d` adaptive polynomial query tree `T : CompleteQueryTree Fq P d`,
   - **Lemma 5.2 lower-bound direction**: `card ConsistentAcceptPaths(T) * card DualSpace ≤
     card {χ // evalCompleteTree pair T χ = true} * (card Fq) ^ d`;
   - **Rank-defect upper-bound direction**: `card {χ // evalCompleteTree pair T χ = true} *
     (card Fq) ^ d ≤ card AcceptPaths(T) * card DualSpace * (card Fq) ^ δ` whenever every
     consistent accepting path has rank defect `≤ δ`.

3. **All-Prime Obstruction to Uncorrected Uniform-Path Upper Bounds (`repeatedQueryTree_violates_uncorrected_bound`)**:
   For **every** finite field `Fq` (`p ≥ 2`), every depth `d + 1 ≥ 2`, and every nonempty
   `DualSpace`, `repeatedQueryTree q₀ d` has only `card Fq` accepting paths out of
   `(card Fq) ^ (d + 1)` (uniform path fraction `(card Fq) ^ (-d)`), yet **every** pseudo-solution
   `χ ∈ DualSpace` (`100%`) accepts it—exhibiting the exact `(card Fq) ^ d` rank-defect gap that
   obstructs naive (`δ = 0`) uniform-path upper bounds while conforming to Krajíček's Lemma 5.2
   lower bound.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPBarriers

/-! ## Section 1: Exact Linear-Fiber and Rank-Defect Identity over Any Finite Field -/

/-- Evaluation linear map sending a pseudo-solution `χ : DualSpace` to its `t`-tuple of query
answers `j ↦ pair χ (queries j)`. -/
def queryEvalLinearMap {Fq DualSpace P : Type*} [Field Fq] [AddCommGroup DualSpace]
    [Module Fq DualSpace] (pair : DualSpace →ₗ[Fq] (P → Fq))
    {t : ℕ} (queries : Fin t → P) : DualSpace →ₗ[Fq] (Fin t → Fq) where
  toFun χ j := pair χ (queries j)
  map_add' χ₁ χ₂ := by
    funext j
    simp
  map_smul' a χ := by
    funext j
    simp

/-- Effective `Fq`-rank `dim (range L) ≤ t` of a `t`-query evaluation map `L`. -/
noncomputable def pathEffectiveRank {Fq DualSpace : Type*} [Field Fq]
    [AddCommGroup DualSpace] [Module Fq DualSpace]
    {t : ℕ} (L : DualSpace →ₗ[Fq] (Fin t → Fq)) : ℕ :=
  Module.finrank Fq (LinearMap.range L)

/-- Determined-query rank defect `Δ(L) = t - dim (range L)` of a `t`-query evaluation map `L`. -/
noncomputable def pathRankDefect {Fq DualSpace : Type*} [Field Fq]
    [AddCommGroup DualSpace] [Module Fq DualSpace]
    {t : ℕ} (L : DualSpace →ₗ[Fq] (Fin t → Fq)) : ℕ :=
  t - pathEffectiveRank L

/-- The effective rank of a `t`-query evaluation map never exceeds `t`. -/
theorem pathEffectiveRank_le {Fq DualSpace : Type*} [Field Fq]
    [AddCommGroup DualSpace] [Module Fq DualSpace]
    {t : ℕ} (L : DualSpace →ₗ[Fq] (Fin t → Fq)) :
    pathEffectiveRank L ≤ t := by
  unfold pathEffectiveRank
  have hSub : Module.finrank Fq (LinearMap.range L) ≤ Module.finrank Fq (Fin t → Fq) :=
    Submodule.finrank_le (LinearMap.range L)
  simpa [Module.finrank_fin_fun] using hSub

/-- Inconsistent query answers (`answers ∉ range L`) match zero pseudo-solutions. -/
theorem card_queryFiber_eq_zero_of_not_mem_range {Fq DualSpace : Type*} [Field Fq]
    [DecidableEq Fq] [AddCommGroup DualSpace] [Module Fq DualSpace] [Fintype DualSpace]
    {t : ℕ} (L : DualSpace →ₗ[Fq] (Fin t → Fq)) {answers : Fin t → Fq}
    (hNotMem : answers ∉ LinearMap.range L) :
    Fintype.card {χ : DualSpace // L χ = answers} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨χ, hEq⟩ => hNotMem ⟨χ, hEq⟩⟩

/-- Every nonempty fiber `{χ : DualSpace // L χ = answers}` (`answers ∈ range L`) has cardinality
equal to the zero-fiber cardinality `card {ξ : DualSpace // L ξ = 0}`. -/
theorem card_queryFiber_eq_card_zeroFiber_of_mem_range {Fq DualSpace : Type*} [Field Fq]
    [DecidableEq Fq] [AddCommGroup DualSpace] [Module Fq DualSpace] [Fintype DualSpace]
    {t : ℕ} (L : DualSpace →ₗ[Fq] (Fin t → Fq)) {answers : Fin t → Fq}
    (hMem : answers ∈ LinearMap.range L) :
    Fintype.card {χ : DualSpace // L χ = answers} =
      Fintype.card {ξ : DualSpace // L ξ = 0} := by
  rcases hMem with ⟨χ₀, hχ₀⟩
  refine Fintype.card_congr
    { toFun := fun χ => ⟨χ.1 - χ₀, by rw [map_sub, χ.2, hχ₀, sub_self]⟩
      invFun := fun ξ => ⟨ξ.1 + χ₀, by rw [map_add, ξ.2, zero_add, hχ₀]⟩
      left_inv := fun ⟨χ, _⟩ => Subtype.ext (sub_add_cancel χ χ₀)
      right_inv := fun ⟨ξ, _⟩ => Subtype.ext (add_sub_cancel_right ξ χ₀) }

/-- Domain cardinality factors as `card (range L) * card {ξ // L ξ = 0}`. -/
theorem card_domain_eq_card_range_mul_card_zeroFiber {Fq DualSpace : Type*} [Field Fq]
    [DecidableEq Fq] [AddCommGroup DualSpace] [Module Fq DualSpace] [Fintype DualSpace]
    {t : ℕ} (L : DualSpace →ₗ[Fq] (Fin t → Fq)) [Fintype (LinearMap.range L)] :
    Fintype.card DualSpace =
      Fintype.card (LinearMap.range L) * Fintype.card {ξ : DualSpace // L ξ = 0} := by
  have hPart : Fintype.card DualSpace =
      Fintype.card (Σ y : LinearMap.range L, {χ : DualSpace // L χ = y.1}) := by
    refine Fintype.card_congr
      { toFun := fun χ => ⟨⟨L χ, LinearMap.mem_range_self L χ⟩, ⟨χ, rfl⟩⟩
        invFun := fun s => s.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, hEq⟩⟩ => by
          dsimp only at hEq
          subst hEq
          rfl }
  rw [hPart, Fintype.card_sigma]
  have hEach : ∀ y : LinearMap.range L,
      Fintype.card {χ : DualSpace // L χ = y.1} = Fintype.card {ξ : DualSpace // L ξ = 0} :=
    fun y => card_queryFiber_eq_card_zeroFiber_of_mem_range L y.2
  simp [hEach]

/-- Every submodule `W : Submodule Fq (Fin t → Fq)` has cardinality `(card Fq) ^ (finrank Fq W)`. -/
theorem card_submodule_eq_pow_finrank {Fq : Type*} [Field Fq] [Fintype Fq]
    {t : ℕ} (W : Submodule Fq (Fin t → Fq)) [Fintype W] :
    Fintype.card W = (Fintype.card Fq) ^ (Module.finrank Fq W) := by
  let b := Module.finBasis Fq W
  rw [Fintype.card_congr b.equivFun.toEquiv]
  simp

/-- **Exact All-Prime Rank-Defect Fiber Identity**:
for every consistent path outcome `answers ∈ range L`, multiplying the matching pseudo-solution
count `card {χ // L χ = answers}` by `(card Fq) ^ t` yields `card DualSpace * (card Fq) ^ Δ(L)`. -/
theorem card_queryFiber_mul_pow_eq_of_mem_range {Fq DualSpace : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [AddCommGroup DualSpace] [Module Fq DualSpace]
    [Fintype DualSpace] {t : ℕ} (L : DualSpace →ₗ[Fq] (Fin t → Fq)) {answers : Fin t → Fq}
    (hMem : answers ∈ LinearMap.range L) :
    Fintype.card {χ : DualSpace // L χ = answers} * (Fintype.card Fq) ^ t =
      Fintype.card DualSpace * (Fintype.card Fq) ^ (pathRankDefect L) := by
  classical
  have hFiber := card_queryFiber_eq_card_zeroFiber_of_mem_range L hMem
  have hDom := card_domain_eq_card_range_mul_card_zeroFiber L
  have hRange := card_submodule_eq_pow_finrank (LinearMap.range L)
  have hLe := pathEffectiveRank_le L
  have hSplit : t = pathEffectiveRank L + pathRankDefect L := by
    unfold pathRankDefect
    omega
  have hPowSplit : (Fintype.card Fq) ^ t =
      (Fintype.card Fq) ^ (pathEffectiveRank L) * (Fintype.card Fq) ^ (pathRankDefect L) := by
    rw [← pow_add, ← hSplit]
  calc
    Fintype.card {χ : DualSpace // L χ = answers} * (Fintype.card Fq) ^ t
      = Fintype.card {ξ : DualSpace // L ξ = 0} *
          ((Fintype.card Fq) ^ (pathEffectiveRank L) *
            (Fintype.card Fq) ^ (pathRankDefect L)) := by
          rw [hFiber, hPowSplit]
    _ = ((Fintype.card Fq) ^ (pathEffectiveRank L) *
          Fintype.card {ξ : DualSpace // L ξ = 0}) *
          (Fintype.card Fq) ^ (pathRankDefect L) := by
          ring
    _ = Fintype.card DualSpace * (Fintype.card Fq) ^ (pathRankDefect L) := by
          unfold pathEffectiveRank
          rw [← hRange, ← hDom]

/-! ## Section 2: Adaptive Depth-`d` Polynomial Query Trees, Repaired Bounds, and Counterexample -/

/-- Complete depth-`d` adaptive `Fq`-ary query tree over query pool `P`. -/
inductive CompleteQueryTree (Fq P : Type*) : ℕ → Type _
  | leaf : Bool → CompleteQueryTree Fq P 0
  | query {d : ℕ} : P → (Fq → CompleteQueryTree Fq P d) → CompleteQueryTree Fq P (d + 1)

/-- Tail of a `Fin (d + 1)` path vector. -/
def tailPath {α : Type*} {d : ℕ} (c : Fin (d + 1) → α) : Fin d → α :=
  fun i => c i.succ

/-- Leaf decision reached along a choice vector `c : Fin d → Fq`. -/
def treeLeafAt {Fq P : Type*} : ∀ {d : ℕ}, CompleteQueryTree Fq P d → (Fin d → Fq) → Bool
  | 0, .leaf b, _ => b
  | _ + 1, .query _ next, c => treeLeafAt (next (c 0)) (tailPath c)

/-- Sequence of `d` adaptive queries encountered along choice vector `c : Fin d → Fq`. -/
def pathQueries {Fq P : Type*} :
    ∀ {d : ℕ}, CompleteQueryTree Fq P d → (Fin d → Fq) → (Fin d → P)
  | 0, .leaf _, _ => Fin.elim0
  | _ + 1, .query q next, c =>
      Fin.cons q (pathQueries (next (c 0)) (tailPath c))

/-- Evaluation of an adaptive query tree `T` on a pseudo-solution `χ : DualSpace`. -/
def evalCompleteTree {Fq P DualSpace : Type*} (pair : DualSpace → P → Fq) :
    ∀ {d : ℕ}, CompleteQueryTree Fq P d → DualSpace → Bool
  | 0, .leaf b, _ => b
  | _ + 1, .query q next, χ => evalCompleteTree pair (next (pair χ q)) χ

/-- Unique root-to-leaf answer path followed by a pseudo-solution `χ : DualSpace`. -/
def functionalPath {Fq P DualSpace : Type*} (pair : DualSpace → P → Fq) :
    ∀ {d : ℕ}, CompleteQueryTree Fq P d → DualSpace → (Fin d → Fq)
  | 0, .leaf _, _ => Fin.elim0
  | _ + 1, .query q next, χ =>
      Fin.cons (pair χ q) (functionalPath pair (next (pair χ q)) χ)

theorem evalCompleteTree_eq_treeLeafAt_functionalPath {Fq P DualSpace : Type*}
    (pair : DualSpace → P → Fq) :
    ∀ {d : ℕ} (T : CompleteQueryTree Fq P d) (χ : DualSpace),
      evalCompleteTree pair T χ = treeLeafAt T (functionalPath pair T χ)
  | 0, .leaf _, _ => rfl
  | _ + 1, .query q next, χ => by
      simp only [evalCompleteTree, functionalPath, treeLeafAt, Fin.cons_zero]
      have hTail : tailPath (Fin.cons (pair χ q) (functionalPath pair (next (pair χ q)) χ)) =
          functionalPath pair (next (pair χ q)) χ := by
        funext i
        simp [tailPath]
      rw [hTail]
      exact evalCompleteTree_eq_treeLeafAt_functionalPath pair (next (pair χ q)) χ

/-- `χ` follows choice path `c` iff `c = functionalPath pair T χ`. -/
theorem pathQueries_eval_eq_iff_functionalPath {Fq P DualSpace : Type*}
    (pair : DualSpace → P → Fq) :
    ∀ {d : ℕ} (T : CompleteQueryTree Fq P d) (χ : DualSpace) (c : Fin d → Fq),
      (∀ j : Fin d, pair χ (pathQueries T c j) = c j) ↔ c = functionalPath pair T χ
  | 0, .leaf _, _, c => by
      constructor
      · intro _
        funext j
        exact Fin.elim0 j
      · intro _ j
        exact Fin.elim0 j
  | d + 1, .query q next, χ, c => by
      constructor
      · intro hAll
        have h0 : pair χ q = c 0 := by
          simpa [pathQueries] using hAll 0
        have hSucc : ∀ i : Fin d,
            pair χ (pathQueries (next (c 0)) (tailPath c) i) = tailPath c i := by
          intro i
          simpa [pathQueries, tailPath] using hAll i.succ
        have hIH :=
          (pathQueries_eval_eq_iff_functionalPath pair (next (c 0)) χ (tailPath c)).mp hSucc
        funext j
        refine Fin.cases ?_ ?_ j
        · simpa [functionalPath] using h0.symm
        · intro i
          change tailPath c i = (functionalPath pair (.query q next) χ) i.succ
          simp only [functionalPath, h0, Fin.cons_succ]
          exact congrFun hIH i
      · intro hEq j
        subst hEq
        refine Fin.cases ?_ ?_ j
        · simp [pathQueries, functionalPath]
        · intro i
          have hTail : tailPath (Fin.cons (pair χ q) (functionalPath pair (next (pair χ q)) χ)) =
              functionalPath pair (next (pair χ q)) χ := by
            funext k
            simp [tailPath]
          have hIH := (pathQueries_eval_eq_iff_functionalPath pair (next (pair χ q)) χ
            (functionalPath pair (next (pair χ q)) χ)).mpr rfl i
          simpa [pathQueries, functionalPath, hTail] using hIH

/-- Evaluation map along a fixed choice vector `c : Fin d → Fq` of an adaptive tree `T`. -/
def treePathEvalMap {Fq DualSpace P : Type*} [Field Fq] [AddCommGroup DualSpace]
    [Module Fq DualSpace] (pair : DualSpace →ₗ[Fq] (P → Fq))
    {d : ℕ} (T : CompleteQueryTree Fq P d) (c : Fin d → Fq) :
    DualSpace →ₗ[Fq] (Fin d → Fq) :=
  queryEvalLinearMap pair (pathQueries T c)

/-- **Exact Repaired All-Prime Adaptive Query-Tree Acceptance Theorem**:
for any depth-`d` adaptive polynomial query tree `T`, multiplying the accepting pseudo-solution
count by `(card Fq) ^ d` equals the exact sum over accepting paths `c` of
`if c ∈ range (treePathEvalMap pair T c) then card DualSpace * (card Fq) ^ Δ(T, c) else 0`. -/
theorem card_acceptingFunctionals_mul_pow_eq_sum_consistent {Fq DualSpace P : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [AddCommGroup DualSpace] [Module Fq DualSpace]
    [Fintype DualSpace] (pair : DualSpace →ₗ[Fq] (P → Fq))
    {d : ℕ} (T : CompleteQueryTree Fq P d) :
    Fintype.card {χ : DualSpace // evalCompleteTree (fun χ q => pair χ q) T χ = true} *
        (Fintype.card Fq) ^ d =
      ∑ c ∈ (Finset.univ : Finset (Fin d → Fq)).filter (fun c => treeLeafAt T c = true),
        (by
          classical
          exact if c ∈ LinearMap.range (treePathEvalMap pair T c) then
            Fintype.card DualSpace *
              (Fintype.card Fq) ^ (pathRankDefect (treePathEvalMap pair T c))
          else 0) := by
  classical
  let acceptPaths := (Finset.univ : Finset (Fin d → Fq)).filter (fun c => treeLeafAt T c = true)
  have hPart :
      Fintype.card {χ : DualSpace // evalCompleteTree (fun χ q => pair χ q) T χ = true} =
        Fintype.card (Σ c : {c // c ∈ acceptPaths},
          {χ : DualSpace // treePathEvalMap pair T c.1 χ = c.1}) := by
    refine Fintype.card_congr
      { toFun := fun ⟨χ, hAcc⟩ =>
          let c := functionalPath (fun χ q => pair χ q) T χ
          have hLeaf : treeLeafAt T c = true := by
            rw [← evalCompleteTree_eq_treeLeafAt_functionalPath (fun χ q => pair χ q) T χ]
            exact hAcc
          have hFollow : treePathEvalMap pair T c χ = c := by
            funext j
            exact (pathQueries_eval_eq_iff_functionalPath (fun χ q => pair χ q) T χ c).mpr rfl j
          ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hLeaf⟩⟩, ⟨χ, hFollow⟩⟩
        invFun := fun ⟨⟨c, hc⟩, ⟨χ, hFollow⟩⟩ =>
          have hPath : c = functionalPath (fun χ q => pair χ q) T χ :=
            (pathQueries_eval_eq_iff_functionalPath (fun χ q => pair χ q) T χ c).mp
              (fun j => congrFun hFollow j)
          have hAcc : evalCompleteTree (fun χ q => pair χ q) T χ = true := by
            rw [evalCompleteTree_eq_treeLeafAt_functionalPath (fun χ q => pair χ q) T χ, ← hPath]
            exact (Finset.mem_filter.mp hc).2
          ⟨χ, hAcc⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨c, hc⟩, ⟨χ, hFollow⟩⟩ => by
          have hPath : c = functionalPath (fun χ q => pair χ q) T χ :=
            (pathQueries_eval_eq_iff_functionalPath (fun χ q => pair χ q) T χ c).mp
              (fun j => congrFun hFollow j)
          subst hPath
          rfl }
  rw [hPart, Fintype.card_sigma]
  have hSumSort :
      (∑ c : {c // c ∈ acceptPaths},
        Fintype.card {χ : DualSpace // treePathEvalMap pair T c.1 χ = c.1}) =
      ∑ c ∈ acceptPaths,
        Fintype.card {χ : DualSpace // treePathEvalMap pair T c χ = c} :=
    Finset.sum_coe_sort acceptPaths
      (fun c => Fintype.card {χ : DualSpace // treePathEvalMap pair T c χ = c})
  rw [hSumSort, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hMem : c ∈ LinearMap.range (treePathEvalMap pair T c)
  · simp only [hMem, ↓reduceIte]
    exact card_queryFiber_mul_pow_eq_of_mem_range (treePathEvalMap pair T c) hMem
  · simp only [hMem, ↓reduceIte]
    rw [card_queryFiber_eq_zero_of_not_mem_range (treePathEvalMap pair T c) hMem, zero_mul]

/-- **Repaired Uniform-to-`χ` Transfer Bound with Rank-Defect Cap `δ`**:
if every consistent accepting path of `T` has rank defect `≤ δ`, then
`card {χ // T(χ) = true} * (card Fq) ^ d ≤ card AcceptPaths(T) * card DualSpace * (card Fq) ^ δ`. -/
theorem card_acceptingFunctionals_mul_pow_le_of_rankDefect_le {Fq DualSpace P : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [AddCommGroup DualSpace] [Module Fq DualSpace]
    [Fintype DualSpace] (pair : DualSpace →ₗ[Fq] (P → Fq))
    {d δ : ℕ} (T : CompleteQueryTree Fq P d)
    (hDefect : ∀ c : Fin d → Fq, treeLeafAt T c = true →
      c ∈ LinearMap.range (treePathEvalMap pair T c) →
      pathRankDefect (treePathEvalMap pair T c) ≤ δ) :
    Fintype.card {χ : DualSpace // evalCompleteTree (fun χ q => pair χ q) T χ = true} *
        (Fintype.card Fq) ^ d ≤
      ((Finset.univ : Finset (Fin d → Fq)).filter (fun c => treeLeafAt T c = true)).card *
        Fintype.card DualSpace * (Fintype.card Fq) ^ δ := by
  classical
  rw [card_acceptingFunctionals_mul_pow_eq_sum_consistent pair T]
  let acceptPaths := (Finset.univ : Finset (Fin d → Fq)).filter (fun c => treeLeafAt T c = true)
  have hFqPos : 1 ≤ Fintype.card Fq := Fintype.card_pos
  calc
    (∑ c ∈ acceptPaths,
        if c ∈ LinearMap.range (treePathEvalMap pair T c) then
          Fintype.card DualSpace *
            (Fintype.card Fq) ^ (pathRankDefect (treePathEvalMap pair T c))
        else 0)
      ≤ ∑ _c ∈ acceptPaths, (Fintype.card DualSpace * (Fintype.card Fq) ^ δ) := by
          refine Finset.sum_le_sum fun c hc => ?_
          by_cases hMem : c ∈ LinearMap.range (treePathEvalMap pair T c)
          · simp only [hMem, ↓reduceIte]
            exact Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hFqPos (hDefect c (Finset.mem_filter.mp hc).2 hMem))
          · simp only [hMem, ↓reduceIte]
            exact Nat.zero_le _
    _ = acceptPaths.card * Fintype.card DualSpace * (Fintype.card Fq) ^ δ := by
          simp [Nat.mul_assoc]

/-- **Krajíček Lemma 5.2 Lower-Bound Direction (`arXiv:2609.35927`, §5)**:
since every consistent path satisfies `(card Fq) ^ Δ(T, c) ≥ 1`, the uniform path count over
consistent accepting paths gives an unconditional **lower bound** on `χ`-acceptance:
`card ConsistentAcceptPaths(T) * card DualSpace ≤ card {χ // T(χ) = true} * (card Fq) ^ d`. -/
theorem card_consistentAcceptPaths_mul_le_acceptingFunctionals_mul_pow {Fq DualSpace P : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [AddCommGroup DualSpace] [Module Fq DualSpace]
    [Fintype DualSpace] (pair : DualSpace →ₗ[Fq] (P → Fq))
    {d : ℕ} (T : CompleteQueryTree Fq P d)
    [DecidablePred (fun c : Fin d → Fq => c ∈ LinearMap.range (treePathEvalMap pair T c))] :
    ((Finset.univ : Finset (Fin d → Fq)).filter
        (fun c => treeLeafAt T c = true ∧
          c ∈ LinearMap.range (treePathEvalMap pair T c))).card *
        Fintype.card DualSpace ≤
      Fintype.card {χ : DualSpace // evalCompleteTree (fun χ q => pair χ q) T χ = true} *
        (Fintype.card Fq) ^ d := by
  classical
  rw [card_acceptingFunctionals_mul_pow_eq_sum_consistent pair T]
  let acceptPaths := (Finset.univ : Finset (Fin d → Fq)).filter (fun c => treeLeafAt T c = true)
  let consAccept := (Finset.univ : Finset (Fin d → Fq)).filter
    (fun c => treeLeafAt T c = true ∧ c ∈ LinearMap.range (treePathEvalMap pair T c))
  have hSub : consAccept ⊆ acceptPaths := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2.1⟩
  have hPowPos : ∀ c : Fin d → Fq,
      1 ≤ (Fintype.card Fq) ^ (pathRankDefect (treePathEvalMap pair T c)) :=
    fun _ => Nat.one_le_pow _ _ Fintype.card_pos
  calc
    consAccept.card * Fintype.card DualSpace
      = ∑ _c ∈ consAccept, Fintype.card DualSpace := by simp
    _ ≤ ∑ c ∈ consAccept,
          (if c ∈ LinearMap.range (treePathEvalMap pair T c) then
            Fintype.card DualSpace *
              (Fintype.card Fq) ^ (pathRankDefect (treePathEvalMap pair T c))
          else 0) := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hMem : c ∈ LinearMap.range (treePathEvalMap pair T c) :=
          (Finset.mem_filter.mp hc).2.2
        simp only [hMem, ↓reduceIte]
        simpa using Nat.mul_le_mul_left (Fintype.card DualSpace) (hPowPos c)
    _ ≤ ∑ c ∈ acceptPaths,
          (if c ∈ LinearMap.range (treePathEvalMap pair T c) then
            Fintype.card DualSpace *
              (Fintype.card Fq) ^ (pathRankDefect (treePathEvalMap pair T c))
          else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hMem : c ∈ LinearMap.range (treePathEvalMap pair T c) <;> simp [hMem]

/-! ### Explicit All-Prime Obstruction to Naive (`δ = 0`) Uniform-Path Upper Bounds -/

/-- Complete depth-`d` rejecting tree querying `q₀` at every level. -/
def constRejectTree {Fq P : Type*} (q₀ : P) : ∀ (d : ℕ), CompleteQueryTree Fq P d
  | 0 => .leaf false
  | d + 1 => .query q₀ (fun _ => constRejectTree q₀ d)

theorem treeLeafAt_constRejectTree {Fq P : Type*} (q₀ : P) :
    ∀ (d : ℕ) (c : Fin d → Fq), treeLeafAt (constRejectTree (Fq := Fq) q₀ d) c = false
  | 0, _ => rfl
  | d + 1, c => treeLeafAt_constRejectTree q₀ d (tailPath c)

/-- Complete depth-`d` tree repeatedly querying `q₀` and accepting iff every answer equals `target`. -/
def repeatCheckTree {Fq P : Type*} [DecidableEq Fq] (q₀ : P) (target : Fq) :
    ∀ (d : ℕ), CompleteQueryTree Fq P d
  | 0 => .leaf true
  | d + 1 => .query q₀ (fun ans =>
      if ans = target then repeatCheckTree q₀ target d else constRejectTree q₀ d)

theorem treeLeafAt_repeatCheckTree_eq_true_iff {Fq P : Type*} [DecidableEq Fq]
    (q₀ : P) (target : Fq) :
    ∀ (d : ℕ) (c : Fin d → Fq),
      treeLeafAt (repeatCheckTree q₀ target d) c = true ↔ ∀ i : Fin d, c i = target
  | 0, _ => by
      simp [repeatCheckTree, treeLeafAt]
  | d + 1, c => by
      simp only [repeatCheckTree, treeLeafAt]
      by_cases h0 : c 0 = target
      · simp only [h0, ↓reduceIte, treeLeafAt_repeatCheckTree_eq_true_iff q₀ target d (tailPath c)]
        constructor
        · intro hTail i
          refine Fin.cases h0 (fun j => hTail j) i
        · intro hAll j
          exact hAll j.succ
      · simp only [h0, ↓reduceIte, treeLeafAt_constRejectTree, Bool.false_eq_true, false_iff]
        intro hAll
        exact h0 (hAll 0)

theorem evalCompleteTree_repeatCheckTree {Fq DualSpace P : Type*} [DecidableEq Fq]
    (pair : DualSpace → P → Fq) (q₀ : P) (χ : DualSpace) :
    ∀ (d : ℕ), evalCompleteTree pair (repeatCheckTree q₀ (pair χ q₀) d) χ = true
  | 0 => rfl
  | d + 1 => by
      simp [repeatCheckTree, evalCompleteTree, evalCompleteTree_repeatCheckTree pair q₀ χ d]

/-- Depth-`(d + 1)` adaptive tree querying `q₀` at the root and then checking `d` repeated queries
of `q₀` against the root answer. -/
def repeatedQueryTree {Fq P : Type*} [DecidableEq Fq] (q₀ : P) (d : ℕ) :
    CompleteQueryTree Fq P (d + 1) :=
  .query q₀ (fun rootAns => repeatCheckTree q₀ rootAns d)

/-- **100% Pseudo-Solution Acceptance**: every functional `χ : DualSpace` accepts `repeatedQueryTree`. -/
theorem evalCompleteTree_repeatedQueryTree_eq_true {Fq DualSpace P : Type*} [DecidableEq Fq]
    (pair : DualSpace → P → Fq) (q₀ : P) (d : ℕ) (χ : DualSpace) :
    evalCompleteTree pair (repeatedQueryTree (Fq := Fq) q₀ d) χ = true :=
  evalCompleteTree_repeatCheckTree pair q₀ χ d

/-- A path `c : Fin (d + 1) → Fq` is accepted by `repeatedQueryTree q₀ d` iff `c` is constant
(`∀ i : Fin d, c i.succ = c 0`). -/
theorem treeLeafAt_repeatedQueryTree_eq_true_iff {Fq P : Type*} [DecidableEq Fq]
    (q₀ : P) (d : ℕ) (c : Fin (d + 1) → Fq) :
    treeLeafAt (repeatedQueryTree q₀ d) c = true ↔ ∀ i : Fin d, c i.succ = c 0 := by
  simpa [repeatedQueryTree, treeLeafAt, tailPath] using
    treeLeafAt_repeatCheckTree_eq_true_iff q₀ (c 0) d (tailPath c)

/-- Out of `(card Fq) ^ (d + 1)` choice paths, `repeatedQueryTree q₀ d` has **exactly `card Fq`**
accepting paths (the constant paths `i ↦ a` for `a : Fq`). -/
theorem card_acceptPaths_repeatedQueryTree {Fq P : Type*} [Fintype Fq] [DecidableEq Fq]
    (q₀ : P) (d : ℕ) :
    ((Finset.univ : Finset (Fin (d + 1) → Fq)).filter
      (fun c => treeLeafAt (repeatedQueryTree q₀ d) c = true)).card = Fintype.card Fq := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun c => c.1 0
      invFun := fun a => ⟨fun _ => a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (treeLeafAt_repeatedQueryTree_eq_true_iff q₀ d (fun _ => a)).mpr (fun _ => rfl)⟩⟩
      left_inv := fun ⟨c, hc⟩ => by
        apply Subtype.ext
        funext j
        have hConst :=
          (treeLeafAt_repeatedQueryTree_eq_true_iff q₀ d c).mp (Finset.mem_filter.mp hc).2
        refine Fin.cases rfl (fun i => (hConst i).symm) j
      right_inv := fun _ => rfl }

/-- **All-Prime Obstruction to Naive (`δ = 0`) Uniform-Path Upper Bounds**:
for **every** finite field `Fq` (hence `p = 2` and every odd prime `p ≥ 3`), every `d ≥ 1`, and
every nonempty `DualSpace` (`0 < card DualSpace`), `repeatedQueryTree q₀ d` strictly violates any
uncorrected (`δ = 0`) uniform-path **upper** bound on `χ`-acceptance (while satisfying Krajíček's
Lemma 5.2 lower bound):
`card AcceptPaths(T) * card DualSpace < card {χ // T(χ) = true} * (card Fq) ^ (d + 1)`. -/
theorem repeatedQueryTree_violates_uncorrected_bound {Fq DualSpace P : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Fintype DualSpace]
    (pair : DualSpace → P → Fq) (q₀ : P) {d : ℕ} (hd : 1 ≤ d)
    (hNonempty : 0 < Fintype.card DualSpace) :
    ((Finset.univ : Finset (Fin (d + 1) → Fq)).filter
      (fun c => treeLeafAt (repeatedQueryTree q₀ d) c = true)).card *
        Fintype.card DualSpace <
      Fintype.card {χ : DualSpace // evalCompleteTree pair (repeatedQueryTree q₀ d) χ = true} *
        (Fintype.card Fq) ^ (d + 1) := by
  rw [card_acceptPaths_repeatedQueryTree q₀ d]
  have hAllAcc : Fintype.card
      {χ : DualSpace // evalCompleteTree pair (repeatedQueryTree q₀ d) χ = true} =
      Fintype.card DualSpace := by
    refine Fintype.card_congr
      { toFun := fun χ => χ.1
        invFun := fun χ => ⟨χ, evalCompleteTree_repeatedQueryTree_eq_true pair q₀ d χ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  rw [hAllAcc]
  have hCardGeTwo : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hPowGt : Fintype.card Fq < (Fintype.card Fq) ^ (d + 1) := by
    have hPowGe : (Fintype.card Fq) ^ 2 ≤ (Fintype.card Fq) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hSqGt : Fintype.card Fq < (Fintype.card Fq) ^ 2 := by
      nlinarith
    exact lt_of_lt_of_le hSqGt hPowGe
  nlinarith

end TruthMines.PvsNPBarriers
